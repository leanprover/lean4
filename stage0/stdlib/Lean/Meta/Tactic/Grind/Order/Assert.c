// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Order.Assert
// Imports: public import Lean.Meta.Tactic.Grind.Order.OrderM import Init.Grind.Propagator import Init.Grind.Order import Lean.Meta.Tactic.Grind.PropagatorAttr import Lean.Meta.Tactic.Grind.Order.Util import Lean.Meta.Tactic.Grind.Order.Proof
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Meta_Grind_Order_Weight_add(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Order_Weight_compare(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_modifyStruct___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_getProof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_getStruct___redArg(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
struct lean_results_1 l_Lean_Meta_Grind_Order_get_x27___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(lean_object*);
uint8_t l_Lean_Meta_Grind_Order_Weight_isNeg(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_getExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_isPartialOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Order_Weight_isZero(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_getDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Order_instDecidableLEWeight(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_isPathViaZero___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkPropagateEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkPropagateEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
struct lean_results_1 l_Lean_Meta_Grind_Order_mkUnsatProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkSelfUnsatProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_isInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_isLinearPreorder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
struct lean_results_1 l_Lean_Meta_Grind_Order_mkLinearOrdRingPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_isRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_hasLt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkLeLinearPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_getNodeId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkLePreorderPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkOrdRingPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_UInt64_ofNat___boxed(lean_object*);
lean_object* l_instHashableProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instBEqProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_forM___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkPropagateSelfEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_mkPropagateSelfEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Tactic.Grind.Order.Assert"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.mkProofForPath"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "internal `grind` error, order module failed to find path from"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\nto"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "order"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "propagate"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 118, 119, 155, 86, 132, 17, 202)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__3_value),LEAN_SCALAR_PTR_LITERAL(142, 44, 102, 149, 148, 89, 41, 13)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Order"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "eq_trans_true"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(124, 15, 222, 194, 99, 23, 253, 188)}};
static const lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Lean.Meta.Grind.Order.propagateSelfEqTrue"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "assertion violation: c.u == c.v\n  "};
static const lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateSelfEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_propagateEqFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "eq_trans_false"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 213, 247, 44, 34, 57, 174, 253)}};
static const lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Meta.Grind.Order.propagateSelfEqFalse"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateSelfEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___lam__0(lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "nat_eq"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 240, 39, 1, 35, 212, 161, 83)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "check_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 118, 119, 155, 86, 132, 17, 202)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 223, 60, 213, 11, 195, 227, 109)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 2, .m_data = "-ε"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "check_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 118, 119, 155, 86, 132, 17, 202)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 206, 15, 111, 12, 66, 29, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_ofNat___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instHashableProd___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__6_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__6_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_Order_addEdge___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "add_edge"};
static const lean_object* l_Lean_Meta_Grind_Order_addEdge___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_addEdge___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Order_addEdge___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_addEdge___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_addEdge___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_addEdge___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_addEdge___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 118, 119, 155, 86, 132, 17, 202)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_addEdge___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_addEdge___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Order_addEdge___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 172, 169, 19, 106, 199, 68, 136)}};
static const lean_object* l_Lean_Meta_Grind_Order_addEdge___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Order_addEdge___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_addEdge___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_addEdge___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_addEdge(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "eq_mp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 160, 125, 46, 156, 174, 144, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 139, 28, 5, 248, 187, 127, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(118, 196, 12, 238, 101, 107, 106, 246)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "int_lt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(159, 110, 8, 88, 103, 54, 255, 233)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__4_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__5_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__10_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__10_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__13_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "le_of_not_lt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__16_value),LEAN_SCALAR_PTR_LITERAL(68, 55, 231, 12, 192, 19, 143, 220)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "le_of_not_le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__18_value),LEAN_SCALAR_PTR_LITERAL(22, 234, 13, 233, 13, 1, 104, 14)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "lt_of_not_le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__20_value),LEAN_SCALAR_PTR_LITERAL(12, 166, 193, 80, 9, 231, 149, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "le_of_not_lt_k"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__22_value),LEAN_SCALAR_PTR_LITERAL(106, 102, 104, 31, 59, 68, 161, 180)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "lt_of_not_le_k"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__24_value),LEAN_SCALAR_PTR_LITERAL(103, 116, 151, 104, 206, 219, 96, 226)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eq_mp_not"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__26_value),LEAN_SCALAR_PTR_LITERAL(251, 101, 191, 216, 104, 179, 193, 169)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 2, .m_data = "¬ "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__29_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "eq_trans_false'"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(202, 158, 115, 194, 144, 122, 19, 107)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "eq_trans_true'"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(38, 24, 59, 247, 190, 28, 198, 137)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "le_of_eq_1"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 70, 170, 29, 105, 211, 134, 38)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "le_of_eq_2"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(99, 146, 15, 83, 168, 123, 84, 91)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "le_of_eq_1_k"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(202, 93, 209, 5, 159, 56, 200, 98)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "le_of_eq_2_k"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(82, 95, 72, 171, 241, 190, 67, 40)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " = "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_processNewEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l_Lean_Meta_Grind_Order_processNewEq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_object* l_Lean_Meta_Grind_Order_processNewEq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Order_processNewEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "of_natCast_eq"};
static const lean_object* l_Lean_Meta_Grind_Order_processNewEq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__3_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(169, 229, 71, 248, 88, 192, 235, 207)}};
static const lean_object* l_Lean_Meta_Grind_Order_processNewEq___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Order_processNewEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "of_nat_eq"};
static const lean_object* l_Lean_Meta_Grind_Order_processNewEq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 231, 162, 19, 121, 184, 103, 23)}};
static const lean_ctor_object l_Lean_Meta_Grind_Order_processNewEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(190, 179, 250, 96, 74, 22, 134, 180)}};
static const lean_object* l_Lean_Meta_Grind_Order_processNewEq___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Order_processNewEq___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_processNewEq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_processNewEq___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_processNewEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(lean_object* v_u_1_, lean_object* v_v_2_, lean_object* v_p_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_w_16_; uint8_t v___x_17_; 
v_w_16_ = lean_ctor_get(v_p_3_, 0);
v___x_17_ = lean_nat_dec_eq(v_u_1_, v_w_16_);
if (v___x_17_ == 0)
{
lean_object* v___y_18_; uint8_t v___y_19_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof___redArg(v_u_1_, v_w_16_, v_a_4_, v_a_5_, v_a_11_, v_a_12_, v_a_13_, v_a_14_);
v___y_18_ = _res.v0;
v___y_19_ = _res.v1;
}
if (v___y_19_ == 0)
{
lean_object* v___y_20_; uint8_t v___y_21_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkTrans(v___y_18_, v_p_3_, v_v_2_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_);
v___y_20_ = _res.v0;
v___y_21_ = _res.v1;
}
if (v___y_21_ == 0)
{
v_p_3_ = v___y_20_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_20_, v___y_21_};
return _res;
}
}
else
{
lean_dec_ref(v_p_3_);
struct lean_results_1 _res = {v___y_18_, v___y_19_};
return _res;
}
}
else
{
uint8_t v_tag_24_; 
v_tag_24_ = 0;
struct lean_results_1 _res = {v_p_3_, v_tag_24_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go___boxed(lean_object* v_u_25_, lean_object* v_v_26_, lean_object* v_p_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v_res_40_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_25_, v_v_26_, v_p_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_);
v_res_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_40_, 0, _res.v0);
}
lean_dec(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec(v_a_36_);
lean_dec_ref(v_a_35_);
lean_dec(v_a_34_);
lean_dec_ref(v_a_33_);
lean_dec(v_a_32_);
lean_dec_ref(v_a_31_);
lean_dec(v_a_30_);
lean_dec(v_a_29_);
lean_dec(v_a_28_);
lean_dec(v_v_26_);
lean_dec(v_u_25_);
return v_res_40_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0(void){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(lean_object* v_msg_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
lean_object* v___x_55_; lean_object* v___f_56_; lean_object* v___x_9371__overap_57_; lean_object* v___x_58_; 
v___x_55_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0);
v___f_56_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_56_, 0, v___x_55_);
v___x_9371__overap_57_ = lean_panic_fn_borrowed(v___f_56_, v_msg_42_);
lean_dec_ref(v___f_56_);
lean_inc(v___y_53_);
lean_inc_ref(v___y_52_);
lean_inc(v___y_51_);
lean_inc_ref(v___y_50_);
lean_inc(v___y_49_);
lean_inc_ref(v___y_48_);
lean_inc(v___y_47_);
lean_inc_ref(v___y_46_);
lean_inc(v___y_45_);
lean_inc(v___y_44_);
lean_inc(v___y_43_);
v___x_58_ = lean_apply_12(v___x_9371__overap_57_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_58_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_58_);
lean_dec_ref(v___x_58_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___boxed(lean_object* v_msg_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(v_msg_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
lean_dec(v___y_62_);
lean_dec(v___y_61_);
lean_dec(v___y_60_);
return v_res_72_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3(void){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_76_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2));
v___x_77_ = lean_unsigned_to_nat(40u);
v___x_78_ = lean_unsigned_to_nat(21u);
v___x_79_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1));
v___x_80_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_81_ = l_mkPanicMessageWithDecl(v___x_80_, v___x_79_, v___x_78_, v___x_77_, v___x_76_);
return v___x_81_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(lean_object* v_u_82_, lean_object* v_v_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v___y_96_; uint8_t v___y_97_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isPathViaZero___redArg(v_u_82_, v_v_83_, v_a_84_, v_a_85_, v_a_93_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
uint8_t v___x_98_; 
v___x_98_ = lean_unbox(v___y_96_);
lean_dec(v___y_96_);
if (v___x_98_ == 0)
{
lean_object* v___y_99_; uint8_t v___y_100_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof___redArg(v_u_82_, v_v_83_, v_a_84_, v_a_85_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v___y_99_ = _res.v0;
v___y_100_ = _res.v1;
}
if (v___y_100_ == 0)
{
lean_object* v___y_101_; uint8_t v___y_102_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_82_, v_v_83_, v___y_99_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v___y_101_ = _res.v0;
v___y_102_ = _res.v1;
}
if (v___y_102_ == 0)
{
lean_object* v_proof_103_; uint8_t v_tag_104_; 
v_proof_103_ = lean_ctor_get(v___y_101_, 2);
lean_inc_ref(v_proof_103_);
lean_dec(v___y_101_);
v_tag_104_ = 0;
struct lean_results_1 _res = {v_proof_103_, v_tag_104_};
return _res;
}
else
{
uint8_t v_tag_105_; 
v_tag_105_ = 1;
struct lean_results_1 _res = {v___y_101_, v_tag_105_};
return _res;
}
}
else
{
uint8_t v_tag_106_; 
v_tag_106_ = 1;
struct lean_results_1 _res = {v___y_99_, v_tag_106_};
return _res;
}
}
else
{
lean_object* v___y_107_; uint8_t v___y_108_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_84_, v_a_85_, v_a_93_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
lean_object* v_zero_x3f_109_; 
v_zero_x3f_109_ = lean_ctor_get(v___y_107_, 6);
lean_inc(v_zero_x3f_109_);
lean_dec(v___y_107_);
if (lean_obj_tag(v_zero_x3f_109_) == 1)
{
lean_object* v_val_110_; lean_object* v___y_111_; uint8_t v___y_112_; 
v_val_110_ = lean_ctor_get(v_zero_x3f_109_, 0);
lean_inc(v_val_110_);
lean_dec_ref_known(v_zero_x3f_109_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof___redArg(v_u_82_, v_val_110_, v_a_84_, v_a_85_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
lean_object* v___y_113_; uint8_t v___y_114_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_82_, v_val_110_, v___y_111_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v___y_113_ = _res.v0;
v___y_114_ = _res.v1;
}
if (v___y_114_ == 0)
{
lean_object* v___y_115_; uint8_t v___y_116_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof___redArg(v_val_110_, v_v_83_, v_a_84_, v_a_85_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v___y_115_ = _res.v0;
v___y_116_ = _res.v1;
}
if (v___y_116_ == 0)
{
lean_object* v___y_117_; uint8_t v___y_118_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_val_110_, v_v_83_, v___y_115_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
lean_dec(v_val_110_);
if (v___y_118_ == 0)
{
lean_object* v___y_119_; uint8_t v___y_120_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkTrans(v___y_113_, v___y_117_, v_v_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
if (v___y_120_ == 0)
{
lean_object* v_proof_121_; uint8_t v_tag_122_; 
v_proof_121_ = lean_ctor_get(v___y_119_, 2);
lean_inc_ref(v_proof_121_);
lean_dec(v___y_119_);
v_tag_122_ = 0;
struct lean_results_1 _res = {v_proof_121_, v_tag_122_};
return _res;
}
else
{
uint8_t v_tag_123_; 
v_tag_123_ = 1;
struct lean_results_1 _res = {v___y_119_, v_tag_123_};
return _res;
}
}
else
{
uint8_t v_tag_124_; 
lean_dec(v___y_113_);
v_tag_124_ = 1;
struct lean_results_1 _res = {v___y_117_, v_tag_124_};
return _res;
}
}
else
{
uint8_t v_tag_125_; 
lean_dec(v___y_113_);
lean_dec(v_val_110_);
v_tag_125_ = 1;
struct lean_results_1 _res = {v___y_115_, v_tag_125_};
return _res;
}
}
else
{
uint8_t v_tag_126_; 
lean_dec(v_val_110_);
v_tag_126_ = 1;
struct lean_results_1 _res = {v___y_113_, v_tag_126_};
return _res;
}
}
else
{
uint8_t v_tag_127_; 
lean_dec(v_val_110_);
v_tag_127_ = 1;
struct lean_results_1 _res = {v___y_111_, v_tag_127_};
return _res;
}
}
else
{
lean_object* v___x_128_; 
lean_dec(v_zero_x3f_109_);
v___x_128_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(v___x_128_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
}
}
else
{
uint8_t v_tag_131_; 
v_tag_131_ = 1;
struct lean_results_1 _res = {v___y_107_, v_tag_131_};
return _res;
}
}
}
else
{
uint8_t v_tag_132_; 
v_tag_132_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___boxed(lean_object* v_u_133_, lean_object* v_v_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_){
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_133_, v_v_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_);
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec(v_a_137_);
lean_dec(v_a_136_);
lean_dec(v_a_135_);
lean_dec(v_v_134_);
lean_dec(v_u_133_);
return v_res_147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(lean_object* v_msgData_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
lean_object* v___x_154_; lean_object* v_env_155_; uint8_t v___x_156_; lean_object* v_env_157_; lean_object* v___x_158_; lean_object* v_toCold_159_; lean_object* v_mctx_160_; lean_object* v_lctx_161_; lean_object* v_options_162_; lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v_tag_165_; 
v___x_154_ = lean_st_ref_get(v___y_152_);
v_env_155_ = lean_ctor_get(v___x_154_, 0);
lean_inc_ref(v_env_155_);
lean_dec(v___x_154_);
v___x_156_ = 0;
v_env_157_ = l_Lean_Environment_setRecordingDeps(v_env_155_, v___x_156_);
v___x_158_ = lean_st_ref_get(v___y_150_);
v_toCold_159_ = lean_ctor_get(v___y_151_, 0);
v_mctx_160_ = lean_ctor_get(v___x_158_, 0);
lean_inc_ref(v_mctx_160_);
lean_dec(v___x_158_);
v_lctx_161_ = lean_ctor_get(v___y_149_, 2);
v_options_162_ = lean_ctor_get(v_toCold_159_, 2);
lean_inc_ref(v_options_162_);
lean_inc_ref(v_lctx_161_);
v___x_163_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_163_, 0, v_env_157_);
lean_ctor_set(v___x_163_, 1, v_mctx_160_);
lean_ctor_set(v___x_163_, 2, v_lctx_161_);
lean_ctor_set(v___x_163_, 3, v_options_162_);
v___x_164_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
lean_ctor_set(v___x_164_, 1, v_msgData_148_);
v_tag_165_ = 0;
struct lean_results_1 _res = {v___x_164_, v_tag_165_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0___boxed(lean_object* v_msgData_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
lean_object* v_res_172_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(v_msgData_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
return v_res_172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(lean_object* v_msg_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v_ref_179_; lean_object* v___y_180_; uint8_t v___y_181_; lean_object* v___x_182_; uint8_t v_tag_183_; 
v_ref_179_ = lean_ctor_get(v___y_176_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(v_msg_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
v___y_180_ = _res.v0;
v___y_181_ = _res.v1;
}
lean_inc(v_ref_179_);
v___x_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_182_, 0, v_ref_179_);
lean_ctor_set(v___x_182_, 1, v___y_180_);
v_tag_183_ = 1;
struct lean_results_1 _res = {v___x_182_, v_tag_183_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg___boxed(lean_object* v_msg_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v_res_190_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(v_msg_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
return v_res_190_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1(void){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0));
v___x_193_ = l_Lean_stringToMessageData(v___x_192_);
return v___x_193_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3(void){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_195_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2));
v___x_196_ = l_Lean_stringToMessageData(v___x_195_);
return v___x_196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(lean_object* v_u_197_, lean_object* v_v_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v___y_211_; uint8_t v___y_212_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_u_197_, v_v_198_, v_a_199_, v_a_200_, v_a_208_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
if (lean_obj_tag(v___y_211_) == 1)
{
lean_object* v_val_213_; uint8_t v_tag_214_; 
v_val_213_ = lean_ctor_get(v___y_211_, 0);
lean_inc(v_val_213_);
lean_dec_ref_known(v___y_211_, 1);
v_tag_214_ = 0;
struct lean_results_1 _res = {v_val_213_, v_tag_214_};
return _res;
}
else
{
lean_object* v___y_215_; uint8_t v___y_216_; 
lean_dec(v___y_211_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_197_, v_a_199_, v_a_200_, v_a_208_);
v___y_215_ = _res.v0;
v___y_216_ = _res.v1;
}
if (v___y_216_ == 0)
{
lean_object* v___y_217_; uint8_t v___y_218_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_198_, v_a_199_, v_a_200_, v_a_208_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_219_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1);
v___x_220_ = l_Lean_indentExpr(v___y_215_);
v___x_221_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_219_);
lean_ctor_set(v___x_221_, 1, v___x_220_);
v___x_222_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3);
v___x_223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_221_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
v___x_224_ = l_Lean_indentExpr(v___y_217_);
v___x_225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_223_);
lean_ctor_set(v___x_225_, 1, v___x_224_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(v___x_225_, v_a_206_, v_a_207_, v_a_208_, v_a_209_);
}
else
{
uint8_t v_tag_228_; 
lean_dec(v___y_215_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_217_, v_tag_228_};
return _res;
}
}
else
{
uint8_t v_tag_229_; 
v_tag_229_ = 1;
struct lean_results_1 _res = {v___y_215_, v_tag_229_};
return _res;
}
}
}
else
{
uint8_t v_tag_230_; 
v_tag_230_ = 1;
struct lean_results_1 _res = {v___y_211_, v_tag_230_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___boxed(lean_object* v_u_231_, lean_object* v_v_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_){
_start:
{
lean_object* v_res_245_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_231_, v_v_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_);
v_res_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_245_, 0, _res.v0);
}
lean_dec(v_a_243_);
lean_dec_ref(v_a_242_);
lean_dec(v_a_241_);
lean_dec_ref(v_a_240_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
lean_dec(v_a_235_);
lean_dec(v_a_234_);
lean_dec(v_a_233_);
lean_dec(v_v_232_);
lean_dec(v_u_231_);
return v_res_245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0(lean_object* v_00_u03b1_246_, lean_object* v_msg_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(v_msg_247_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___boxed(lean_object* v_00_u03b1_262_, lean_object* v_msg_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0(v_00_u03b1_262_, v_msg_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v___y_266_);
lean_dec(v___y_265_);
lean_dec(v___y_264_);
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(lean_object* v_u_277_, lean_object* v_v_278_, lean_object* v_kuv_279_, lean_object* v_huv_280_, lean_object* v_kvu_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
lean_object* v___y_294_; uint8_t v___y_295_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_278_, v_u_277_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_object* v___y_296_; uint8_t v___y_297_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_277_, v_a_282_, v_a_283_, v_a_291_);
v___y_296_ = _res.v0;
v___y_297_ = _res.v1;
}
if (v___y_297_ == 0)
{
lean_object* v___y_298_; uint8_t v___y_299_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_278_, v_a_282_, v_a_283_, v_a_291_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
lean_object* v___y_300_; uint8_t v___y_301_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkUnsatProof(v___y_296_, v___y_298_, v_kuv_279_, v_huv_280_, v_kvu_281_, v___y_294_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
return l_Lean_Meta_Grind_closeGoal(v___y_300_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_);
}
else
{
uint8_t v_tag_304_; 
v_tag_304_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_304_};
return _res;
}
}
else
{
uint8_t v_tag_305_; 
lean_dec(v___y_296_);
lean_dec(v___y_294_);
lean_dec_ref(v_huv_280_);
v_tag_305_ = 1;
struct lean_results_1 _res = {v___y_298_, v_tag_305_};
return _res;
}
}
else
{
uint8_t v_tag_306_; 
lean_dec(v___y_294_);
lean_dec_ref(v_huv_280_);
v_tag_306_ = 1;
struct lean_results_1 _res = {v___y_296_, v_tag_306_};
return _res;
}
}
else
{
uint8_t v_tag_307_; 
lean_dec_ref(v_huv_280_);
v_tag_307_ = 1;
struct lean_results_1 _res = {v___y_294_, v_tag_307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat___boxed(lean_object** _args){
lean_object* v_u_308_ = _args[0];
lean_object* v_v_309_ = _args[1];
lean_object* v_kuv_310_ = _args[2];
lean_object* v_huv_311_ = _args[3];
lean_object* v_kvu_312_ = _args[4];
lean_object* v_a_313_ = _args[5];
lean_object* v_a_314_ = _args[6];
lean_object* v_a_315_ = _args[7];
lean_object* v_a_316_ = _args[8];
lean_object* v_a_317_ = _args[9];
lean_object* v_a_318_ = _args[10];
lean_object* v_a_319_ = _args[11];
lean_object* v_a_320_ = _args[12];
lean_object* v_a_321_ = _args[13];
lean_object* v_a_322_ = _args[14];
lean_object* v_a_323_ = _args[15];
lean_object* v_a_324_ = _args[16];
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(v_u_308_, v_v_309_, v_kuv_310_, v_huv_311_, v_kvu_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
lean_dec(v_a_319_);
lean_dec_ref(v_a_318_);
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
lean_dec(v_a_315_);
lean_dec(v_a_314_);
lean_dec(v_a_313_);
lean_dec_ref(v_kvu_312_);
lean_dec_ref(v_kuv_310_);
lean_dec(v_v_309_);
lean_dec(v_u_308_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_326_, lean_object* v_x_327_, lean_object* v_x_328_, lean_object* v_x_329_){
_start:
{
lean_object* v_ks_330_; lean_object* v_vs_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_355_; 
v_ks_330_ = lean_ctor_get(v_x_326_, 0);
v_vs_331_ = lean_ctor_get(v_x_326_, 1);
v_isSharedCheck_355_ = !lean_is_exclusive(v_x_326_);
if (v_isSharedCheck_355_ == 0)
{
v___x_333_ = v_x_326_;
v_isShared_334_ = v_isSharedCheck_355_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_vs_331_);
lean_inc(v_ks_330_);
lean_dec(v_x_326_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_355_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_335_ = lean_array_get_size(v_ks_330_);
v___x_336_ = lean_nat_dec_lt(v_x_327_, v___x_335_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_340_; 
lean_dec(v_x_327_);
v___x_337_ = lean_array_push(v_ks_330_, v_x_328_);
v___x_338_ = lean_array_push(v_vs_331_, v_x_329_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 1, v___x_338_);
lean_ctor_set(v___x_333_, 0, v___x_337_);
v___x_340_ = v___x_333_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v___x_337_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v___x_338_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
else
{
lean_object* v_k_x27_342_; uint8_t v___x_343_; 
v_k_x27_342_ = lean_array_fget_borrowed(v_ks_330_, v_x_327_);
v___x_343_ = lean_nat_dec_eq(v_x_328_, v_k_x27_342_);
if (v___x_343_ == 0)
{
lean_object* v___x_345_; 
if (v_isShared_334_ == 0)
{
v___x_345_ = v___x_333_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_ks_330_);
lean_ctor_set(v_reuseFailAlloc_349_, 1, v_vs_331_);
v___x_345_ = v_reuseFailAlloc_349_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_346_ = lean_unsigned_to_nat(1u);
v___x_347_ = lean_nat_add(v_x_327_, v___x_346_);
lean_dec(v_x_327_);
v_x_326_ = v___x_345_;
v_x_327_ = v___x_347_;
goto _start;
}
}
else
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_350_ = lean_array_fset(v_ks_330_, v_x_327_, v_x_328_);
v___x_351_ = lean_array_fset(v_vs_331_, v_x_327_, v_x_329_);
lean_dec(v_x_327_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 1, v___x_351_);
lean_ctor_set(v___x_333_, 0, v___x_350_);
v___x_353_ = v___x_333_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v___x_351_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(lean_object* v_n_356_, lean_object* v_k_357_, lean_object* v_v_358_){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = lean_unsigned_to_nat(0u);
v___x_360_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(v_n_356_, v___x_359_, v_k_357_, v_v_358_);
return v___x_360_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(lean_object* v_x_362_, size_t v_x_363_, size_t v_x_364_, lean_object* v_x_365_, lean_object* v_x_366_){
_start:
{
if (lean_ptr_tag(v_x_362_) == 0)
{
lean_object* v_es_367_; size_t v___x_368_; size_t v___x_369_; lean_object* v_j_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v_es_367_ = lean_ctor_get(v_x_362_, 0);
v___x_368_ = ((size_t)31ULL);
v___x_369_ = lean_usize_land(v_x_363_, v___x_368_);
v_j_370_ = lean_usize_to_nat(v___x_369_);
v___x_371_ = lean_array_get_size(v_es_367_);
v___x_372_ = lean_nat_dec_lt(v_j_370_, v___x_371_);
if (v___x_372_ == 0)
{
lean_dec(v_j_370_);
lean_dec(v_x_366_);
lean_dec(v_x_365_);
return v_x_362_;
}
else
{
lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_412_; 
lean_inc_ref(v_es_367_);
v_isSharedCheck_412_ = !lean_is_exclusive(v_x_362_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; 
v_unused_413_ = lean_ctor_get(v_x_362_, 0);
lean_dec(v_unused_413_);
v___x_374_ = v_x_362_;
v_isShared_375_ = v_isSharedCheck_412_;
goto v_resetjp_373_;
}
else
{
lean_dec(v_x_362_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_412_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v_xs_376_; lean_object* v_v_377_; lean_object* v___x_378_; lean_object* v_xs_x27_379_; lean_object* v___y_381_; 
v_xs_376_ = lean_ensure_exclusive_array(v_es_367_);
v_v_377_ = lean_array_fget_borrowed(v_xs_376_, v_j_370_);
v___x_378_ = lean_box(0);
v_xs_x27_379_ = lean_array_fset_exclusive_no_dec(v_xs_376_, v_j_370_, v___x_378_);
switch(lean_obj_tag(v_v_377_))
{
case 0:
{
lean_object* v_key_386_; lean_object* v_val_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_397_; 
v_key_386_ = lean_ctor_get(v_v_377_, 0);
v_val_387_ = lean_ctor_get(v_v_377_, 1);
v_isSharedCheck_397_ = !lean_is_exclusive(v_v_377_);
if (v_isSharedCheck_397_ == 0)
{
v___x_389_ = v_v_377_;
v_isShared_390_ = v_isSharedCheck_397_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_val_387_);
lean_inc(v_key_386_);
lean_dec(v_v_377_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_397_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
uint8_t v___x_391_; 
v___x_391_ = lean_nat_dec_eq(v_x_365_, v_key_386_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; lean_object* v___x_393_; 
lean_del_object(v___x_389_);
v___x_392_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_386_, v_val_387_, v_x_365_, v_x_366_);
v___x_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
v___y_381_ = v___x_393_;
goto v___jp_380_;
}
else
{
lean_object* v___x_395_; 
lean_dec(v_val_387_);
lean_dec(v_key_386_);
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 1, v_x_366_);
lean_ctor_set(v___x_389_, 0, v_x_365_);
v___x_395_ = v___x_389_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_x_365_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_x_366_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
v___y_381_ = v___x_395_;
goto v___jp_380_;
}
}
}
}
case 1:
{
lean_object* v_node_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_410_; 
v_node_398_ = lean_ctor_get(v_v_377_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v_v_377_);
if (v_isSharedCheck_410_ == 0)
{
v___x_400_ = v_v_377_;
v_isShared_401_ = v_isSharedCheck_410_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_node_398_);
lean_dec(v_v_377_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_410_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
size_t v___x_402_; size_t v___x_403_; size_t v___x_404_; size_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_408_; 
v___x_402_ = ((size_t)5ULL);
v___x_403_ = lean_usize_shift_right(v_x_363_, v___x_402_);
v___x_404_ = ((size_t)1ULL);
v___x_405_ = lean_usize_add(v_x_364_, v___x_404_);
v___x_406_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_node_398_, v___x_403_, v___x_405_, v_x_365_, v_x_366_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 0, v___x_406_);
v___x_408_ = v___x_400_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_406_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
v___y_381_ = v___x_408_;
goto v___jp_380_;
}
}
}
case 2:
{
lean_object* v___x_411_; 
v___x_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_411_, 0, v_x_365_);
lean_ctor_set(v___x_411_, 1, v_x_366_);
v___y_381_ = v___x_411_;
goto v___jp_380_;
}
default: LEAN_UNREACHABLE();
}
v___jp_380_:
{
lean_object* v___x_382_; lean_object* v___x_384_; 
v___x_382_ = lean_array_fset(v_xs_x27_379_, v_j_370_, v___y_381_);
lean_dec(v_j_370_);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 0, v___x_382_);
v___x_384_ = v___x_374_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_382_);
v___x_384_ = v_reuseFailAlloc_385_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
return v___x_384_;
}
}
}
}
}
else
{
lean_object* v_ks_414_; lean_object* v_vs_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_433_; 
v_ks_414_ = lean_ctor_get(v_x_362_, 0);
v_vs_415_ = lean_ctor_get(v_x_362_, 1);
v_isSharedCheck_433_ = !lean_is_exclusive(v_x_362_);
if (v_isSharedCheck_433_ == 0)
{
v___x_417_ = v_x_362_;
v_isShared_418_ = v_isSharedCheck_433_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_vs_415_);
lean_inc(v_ks_414_);
lean_dec(v_x_362_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_433_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v___x_420_; 
if (v_isShared_418_ == 0)
{
v___x_420_ = v___x_417_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_ks_414_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_vs_415_);
v___x_420_ = v_reuseFailAlloc_432_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v_newNode_421_; size_t v___x_422_; uint8_t v___x_423_; 
v_newNode_421_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(v___x_420_, v_x_365_, v_x_366_);
v___x_422_ = ((size_t)7ULL);
v___x_423_ = lean_usize_dec_le(v___x_422_, v_x_364_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; 
v___x_424_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_421_);
v___x_425_ = lean_unsigned_to_nat(4u);
v___x_426_ = lean_nat_dec_lt(v___x_424_, v___x_425_);
lean_dec(v___x_424_);
if (v___x_426_ == 0)
{
lean_object* v_ks_427_; lean_object* v_vs_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v_ks_427_ = lean_ctor_get(v_newNode_421_, 0);
lean_inc_ref(v_ks_427_);
v_vs_428_ = lean_ctor_get(v_newNode_421_, 1);
lean_inc_ref(v_vs_428_);
lean_dec_ref(v_newNode_421_);
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0);
v___x_431_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_x_364_, v_ks_427_, v_vs_428_, v___x_429_, v___x_430_);
lean_dec_ref(v_vs_428_);
lean_dec_ref(v_ks_427_);
return v___x_431_;
}
else
{
return v_newNode_421_;
}
}
else
{
return v_newNode_421_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(size_t v_depth_434_, lean_object* v_keys_435_, lean_object* v_vals_436_, lean_object* v_i_437_, lean_object* v_entries_438_){
_start:
{
lean_object* v___x_439_; uint8_t v___x_440_; 
v___x_439_ = lean_array_get_size(v_keys_435_);
v___x_440_ = lean_nat_dec_lt(v_i_437_, v___x_439_);
if (v___x_440_ == 0)
{
lean_dec(v_i_437_);
return v_entries_438_;
}
else
{
lean_object* v_k_441_; lean_object* v_v_442_; uint64_t v___x_443_; size_t v_h_444_; size_t v___x_445_; lean_object* v___x_446_; size_t v___x_447_; size_t v___x_448_; size_t v___x_449_; size_t v_h_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v_k_441_ = lean_array_fget_borrowed(v_keys_435_, v_i_437_);
v_v_442_ = lean_array_fget_borrowed(v_vals_436_, v_i_437_);
v___x_443_ = lean_uint64_of_nat(v_k_441_);
v_h_444_ = lean_uint64_to_usize(v___x_443_);
v___x_445_ = ((size_t)5ULL);
v___x_446_ = lean_unsigned_to_nat(1u);
v___x_447_ = ((size_t)1ULL);
v___x_448_ = lean_usize_sub(v_depth_434_, v___x_447_);
v___x_449_ = lean_usize_mul(v___x_445_, v___x_448_);
v_h_450_ = lean_usize_shift_right(v_h_444_, v___x_449_);
v___x_451_ = lean_nat_add(v_i_437_, v___x_446_);
lean_dec(v_i_437_);
lean_inc(v_v_442_);
lean_inc(v_k_441_);
v___x_452_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_entries_438_, v_h_450_, v_depth_434_, v_k_441_, v_v_442_);
v_i_437_ = v___x_451_;
v_entries_438_ = v___x_452_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_454_, lean_object* v_keys_455_, lean_object* v_vals_456_, lean_object* v_i_457_, lean_object* v_entries_458_){
_start:
{
size_t v_depth_boxed_459_; lean_object* v_res_460_; 
v_depth_boxed_459_ = lean_unbox_usize(v_depth_454_);
lean_dec(v_depth_454_);
v_res_460_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_depth_boxed_459_, v_keys_455_, v_vals_456_, v_i_457_, v_entries_458_);
lean_dec_ref(v_vals_456_);
lean_dec_ref(v_keys_455_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___boxed(lean_object* v_x_461_, lean_object* v_x_462_, lean_object* v_x_463_, lean_object* v_x_464_, lean_object* v_x_465_){
_start:
{
size_t v_x_525__boxed_466_; size_t v_x_526__boxed_467_; lean_object* v_res_468_; 
v_x_525__boxed_466_ = lean_unbox_usize(v_x_462_);
lean_dec(v_x_462_);
v_x_526__boxed_467_ = lean_unbox_usize(v_x_463_);
lean_dec(v_x_463_);
v_res_468_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_461_, v_x_525__boxed_466_, v_x_526__boxed_467_, v_x_464_, v_x_465_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(lean_object* v_x_469_, lean_object* v_x_470_, lean_object* v_x_471_){
_start:
{
uint64_t v___x_472_; size_t v___x_473_; size_t v___x_474_; lean_object* v___x_475_; 
v___x_472_ = lean_uint64_of_nat(v_x_470_);
v___x_473_ = lean_uint64_to_usize(v___x_472_);
v___x_474_ = ((size_t)1ULL);
v___x_475_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_469_, v___x_473_, v___x_474_, v_x_470_, v_x_471_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(lean_object* v_u_476_, lean_object* v_k_477_, lean_object* v_x_478_, size_t v_x_479_, size_t v_x_480_){
_start:
{
if (lean_ptr_tag(v_x_478_) == 0)
{
lean_object* v_cs_481_; size_t v_j_482_; lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v___x_485_; 
v_cs_481_ = lean_ctor_get(v_x_478_, 0);
v_j_482_ = lean_usize_shift_right(v_x_479_, v_x_480_);
v___x_483_ = lean_usize_to_nat(v_j_482_);
v___x_484_ = lean_array_get_size(v_cs_481_);
v___x_485_ = lean_nat_dec_lt(v___x_483_, v___x_484_);
if (v___x_485_ == 0)
{
lean_dec(v___x_483_);
lean_dec_ref(v_k_477_);
lean_dec(v_u_476_);
return v_x_478_;
}
else
{
lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_504_; 
lean_inc_ref(v_cs_481_);
v_isSharedCheck_504_ = !lean_is_exclusive(v_x_478_);
if (v_isSharedCheck_504_ == 0)
{
lean_object* v_unused_505_; 
v_unused_505_ = lean_ctor_get(v_x_478_, 0);
lean_dec(v_unused_505_);
v___x_487_ = v_x_478_;
v_isShared_488_ = v_isSharedCheck_504_;
goto v_resetjp_486_;
}
else
{
lean_dec(v_x_478_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_504_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
size_t v___x_489_; size_t v___x_490_; size_t v___x_491_; size_t v_i_492_; size_t v___x_493_; size_t v_shift_494_; lean_object* v_xs_495_; lean_object* v_v_496_; lean_object* v___x_497_; lean_object* v_xs_x27_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_489_ = ((size_t)1ULL);
v___x_490_ = lean_usize_shift_left(v___x_489_, v_x_480_);
v___x_491_ = lean_usize_sub(v___x_490_, v___x_489_);
v_i_492_ = lean_usize_land(v_x_479_, v___x_491_);
v___x_493_ = ((size_t)5ULL);
v_shift_494_ = lean_usize_sub(v_x_480_, v___x_493_);
v_xs_495_ = lean_ensure_exclusive_array(v_cs_481_);
v_v_496_ = lean_array_fget_borrowed(v_xs_495_, v___x_483_);
v___x_497_ = lean_box(0);
v_xs_x27_498_ = lean_array_fset_exclusive_no_dec(v_xs_495_, v___x_483_, v___x_497_);
v___x_499_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_476_, v_k_477_, v_v_496_, v_i_492_, v_shift_494_);
v___x_500_ = lean_array_fset(v_xs_x27_498_, v___x_483_, v___x_499_);
lean_dec(v___x_483_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 0, v___x_500_);
v___x_502_ = v___x_487_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
}
else
{
lean_object* v_vs_506_; lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v_vs_506_ = lean_ctor_get(v_x_478_, 0);
v___x_507_ = lean_usize_to_nat(v_x_479_);
v___x_508_ = lean_array_get_size(v_vs_506_);
v___x_509_ = lean_nat_dec_lt(v___x_507_, v___x_508_);
if (v___x_509_ == 0)
{
lean_dec(v___x_507_);
lean_dec_ref(v_k_477_);
lean_dec(v_u_476_);
return v_x_478_;
}
else
{
lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_522_; 
lean_inc_ref(v_vs_506_);
v_isSharedCheck_522_ = !lean_is_exclusive(v_x_478_);
if (v_isSharedCheck_522_ == 0)
{
lean_object* v_unused_523_; 
v_unused_523_ = lean_ctor_get(v_x_478_, 0);
lean_dec(v_unused_523_);
v___x_511_ = v_x_478_;
v_isShared_512_ = v_isSharedCheck_522_;
goto v_resetjp_510_;
}
else
{
lean_dec(v_x_478_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_522_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v_xs_513_; lean_object* v_v_514_; lean_object* v___x_515_; lean_object* v_xs_x27_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_520_; 
v_xs_513_ = lean_ensure_exclusive_array(v_vs_506_);
v_v_514_ = lean_array_fget_borrowed(v_xs_513_, v___x_507_);
v___x_515_ = lean_box(0);
v_xs_x27_516_ = lean_array_fset_exclusive_no_dec(v_xs_513_, v___x_507_, v___x_515_);
v___x_517_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_514_, v_u_476_, v_k_477_);
v___x_518_ = lean_array_fset(v_xs_x27_516_, v___x_507_, v___x_517_);
lean_dec(v___x_507_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 0, v___x_518_);
v___x_520_ = v___x_511_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_518_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
return v___x_520_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2___boxed(lean_object* v_u_524_, lean_object* v_k_525_, lean_object* v_x_526_, lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
size_t v_x_693__boxed_529_; size_t v_x_694__boxed_530_; lean_object* v_res_531_; 
v_x_693__boxed_529_ = lean_unbox_usize(v_x_527_);
lean_dec(v_x_527_);
v_x_694__boxed_530_ = lean_unbox_usize(v_x_528_);
lean_dec(v_x_528_);
v_res_531_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_524_, v_k_525_, v_x_526_, v_x_693__boxed_529_, v_x_694__boxed_530_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(lean_object* v_u_532_, lean_object* v_k_533_, lean_object* v_t_534_, lean_object* v_i_535_){
_start:
{
lean_object* v_root_536_; lean_object* v_tail_537_; lean_object* v_size_538_; size_t v_shift_539_; lean_object* v_tailOff_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_565_; 
v_root_536_ = lean_ctor_get(v_t_534_, 0);
v_tail_537_ = lean_ctor_get(v_t_534_, 1);
v_size_538_ = lean_ctor_get(v_t_534_, 2);
v_shift_539_ = lean_ctor_get_usize(v_t_534_, 4);
v_tailOff_540_ = lean_ctor_get(v_t_534_, 3);
v_isSharedCheck_565_ = !lean_is_exclusive(v_t_534_);
if (v_isSharedCheck_565_ == 0)
{
v___x_542_ = v_t_534_;
v_isShared_543_ = v_isSharedCheck_565_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_tailOff_540_);
lean_inc(v_size_538_);
lean_inc(v_tail_537_);
lean_inc(v_root_536_);
lean_dec(v_t_534_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_565_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
uint8_t v___x_544_; 
v___x_544_ = lean_nat_dec_le(v_tailOff_540_, v_i_535_);
if (v___x_544_ == 0)
{
size_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_548_; 
v___x_545_ = lean_usize_of_nat(v_i_535_);
v___x_546_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_532_, v_k_533_, v_root_536_, v___x_545_, v_shift_539_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 0, v___x_546_);
v___x_548_ = v___x_542_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v___x_546_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_tail_537_);
lean_ctor_set(v_reuseFailAlloc_549_, 2, v_size_538_);
lean_ctor_set(v_reuseFailAlloc_549_, 3, v_tailOff_540_);
lean_ctor_set_usize(v_reuseFailAlloc_549_, 4, v_shift_539_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
return v___x_548_;
}
}
else
{
lean_object* v___x_550_; lean_object* v___x_551_; uint8_t v___x_552_; 
v___x_550_ = lean_nat_sub(v_i_535_, v_tailOff_540_);
v___x_551_ = lean_array_get_size(v_tail_537_);
v___x_552_ = lean_nat_dec_lt(v___x_550_, v___x_551_);
if (v___x_552_ == 0)
{
lean_object* v___x_554_; 
lean_dec(v___x_550_);
lean_dec_ref(v_k_533_);
lean_dec(v_u_532_);
if (v_isShared_543_ == 0)
{
v___x_554_ = v___x_542_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_root_536_);
lean_ctor_set(v_reuseFailAlloc_555_, 1, v_tail_537_);
lean_ctor_set(v_reuseFailAlloc_555_, 2, v_size_538_);
lean_ctor_set(v_reuseFailAlloc_555_, 3, v_tailOff_540_);
lean_ctor_set_usize(v_reuseFailAlloc_555_, 4, v_shift_539_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
else
{
lean_object* v_xs_556_; lean_object* v_v_557_; lean_object* v___x_558_; lean_object* v_xs_x27_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v_xs_556_ = lean_ensure_exclusive_array(v_tail_537_);
v_v_557_ = lean_array_fget_borrowed(v_xs_556_, v___x_550_);
v___x_558_ = lean_box(0);
v_xs_x27_559_ = lean_array_fset_exclusive_no_dec(v_xs_556_, v___x_550_, v___x_558_);
v___x_560_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_557_, v_u_532_, v_k_533_);
v___x_561_ = lean_array_fset(v_xs_x27_559_, v___x_550_, v___x_560_);
lean_dec(v___x_550_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v___x_561_);
v___x_563_ = v___x_542_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v_root_536_);
lean_ctor_set(v_reuseFailAlloc_564_, 1, v___x_561_);
lean_ctor_set(v_reuseFailAlloc_564_, 2, v_size_538_);
lean_ctor_set(v_reuseFailAlloc_564_, 3, v_tailOff_540_);
lean_ctor_set_usize(v_reuseFailAlloc_564_, 4, v_shift_539_);
v___x_563_ = v_reuseFailAlloc_564_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
return v___x_563_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1___boxed(lean_object* v_u_566_, lean_object* v_k_567_, lean_object* v_t_568_, lean_object* v_i_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_u_566_, v_k_567_, v_t_568_, v_i_569_);
lean_dec(v_i_569_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___lam__0(lean_object* v_u_571_, lean_object* v_k_572_, lean_object* v_v_573_, lean_object* v_s_574_){
_start:
{
lean_object* v_id_575_; lean_object* v_nodes_576_; lean_object* v_nodeMap_577_; lean_object* v_cnstrs_578_; lean_object* v_cnstrsOf_579_; lean_object* v_cnstrPeers_580_; lean_object* v_zero_x3f_581_; lean_object* v_fixed_582_; lean_object* v_sources_583_; lean_object* v_targets_584_; lean_object* v_proofs_585_; lean_object* v_propagate_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_595_; 
v_id_575_ = lean_ctor_get(v_s_574_, 0);
v_nodes_576_ = lean_ctor_get(v_s_574_, 1);
v_nodeMap_577_ = lean_ctor_get(v_s_574_, 2);
v_cnstrs_578_ = lean_ctor_get(v_s_574_, 3);
v_cnstrsOf_579_ = lean_ctor_get(v_s_574_, 4);
v_cnstrPeers_580_ = lean_ctor_get(v_s_574_, 5);
v_zero_x3f_581_ = lean_ctor_get(v_s_574_, 6);
v_fixed_582_ = lean_ctor_get(v_s_574_, 7);
v_sources_583_ = lean_ctor_get(v_s_574_, 8);
v_targets_584_ = lean_ctor_get(v_s_574_, 9);
v_proofs_585_ = lean_ctor_get(v_s_574_, 10);
v_propagate_586_ = lean_ctor_get(v_s_574_, 11);
v_isSharedCheck_595_ = !lean_is_exclusive(v_s_574_);
if (v_isSharedCheck_595_ == 0)
{
v___x_588_ = v_s_574_;
v_isShared_589_ = v_isSharedCheck_595_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_propagate_586_);
lean_inc(v_proofs_585_);
lean_inc(v_targets_584_);
lean_inc(v_sources_583_);
lean_inc(v_fixed_582_);
lean_inc(v_zero_x3f_581_);
lean_inc(v_cnstrPeers_580_);
lean_inc(v_cnstrsOf_579_);
lean_inc(v_cnstrs_578_);
lean_inc(v_nodeMap_577_);
lean_inc(v_nodes_576_);
lean_inc(v_id_575_);
lean_dec(v_s_574_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_595_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_593_; 
lean_inc_ref(v_k_572_);
lean_inc(v_u_571_);
v___x_590_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_u_571_, v_k_572_, v_sources_583_, v_v_573_);
v___x_591_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_v_573_, v_k_572_, v_targets_584_, v_u_571_);
lean_dec(v_u_571_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 9, v___x_591_);
lean_ctor_set(v___x_588_, 8, v___x_590_);
v___x_593_ = v___x_588_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_id_575_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v_nodes_576_);
lean_ctor_set(v_reuseFailAlloc_594_, 2, v_nodeMap_577_);
lean_ctor_set(v_reuseFailAlloc_594_, 3, v_cnstrs_578_);
lean_ctor_set(v_reuseFailAlloc_594_, 4, v_cnstrsOf_579_);
lean_ctor_set(v_reuseFailAlloc_594_, 5, v_cnstrPeers_580_);
lean_ctor_set(v_reuseFailAlloc_594_, 6, v_zero_x3f_581_);
lean_ctor_set(v_reuseFailAlloc_594_, 7, v_fixed_582_);
lean_ctor_set(v_reuseFailAlloc_594_, 8, v___x_590_);
lean_ctor_set(v_reuseFailAlloc_594_, 9, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_594_, 10, v_proofs_585_);
lean_ctor_set(v_reuseFailAlloc_594_, 11, v_propagate_586_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(lean_object* v_u_596_, lean_object* v_v_597_, lean_object* v_k_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
lean_object* v___f_602_; 
v___f_602_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___lam__0), 4, 3);
lean_closure_set(v___f_602_, 0, v_u_596_);
lean_closure_set(v___f_602_, 1, v_k_598_);
lean_closure_set(v___f_602_, 2, v_v_597_);
return l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_602_, v_a_599_, v_a_600_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___boxed(lean_object* v_u_605_, lean_object* v_v_606_, lean_object* v_k_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_){
_start:
{
lean_object* v_res_611_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_605_, v_v_606_, v_k_607_, v_a_608_, v_a_609_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v_a_609_);
lean_dec(v_a_608_);
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(lean_object* v_u_612_, lean_object* v_v_613_, lean_object* v_k_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_612_, v_v_613_, v_k_614_, v_a_615_, v_a_616_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___boxed(lean_object* v_u_629_, lean_object* v_v_630_, lean_object* v_k_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_){
_start:
{
lean_object* v_res_644_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(v_u_629_, v_v_630_, v_k_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_, v_a_641_, v_a_642_);
v_res_644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_644_, 0, _res.v0);
}
lean_dec(v_a_642_);
lean_dec_ref(v_a_641_);
lean_dec(v_a_640_);
lean_dec_ref(v_a_639_);
lean_dec(v_a_638_);
lean_dec_ref(v_a_637_);
lean_dec(v_a_636_);
lean_dec_ref(v_a_635_);
lean_dec(v_a_634_);
lean_dec(v_a_633_);
lean_dec(v_a_632_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0(lean_object* v_00_u03b2_645_, lean_object* v_x_646_, lean_object* v_x_647_, lean_object* v_x_648_){
_start:
{
lean_object* v___x_649_; 
v___x_649_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_x_646_, v_x_647_, v_x_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0(lean_object* v_00_u03b2_650_, lean_object* v_x_651_, size_t v_x_652_, size_t v_x_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_651_, v_x_652_, v_x_653_, v_x_654_, v_x_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___boxed(lean_object* v_00_u03b2_657_, lean_object* v_x_658_, lean_object* v_x_659_, lean_object* v_x_660_, lean_object* v_x_661_, lean_object* v_x_662_){
_start:
{
size_t v_x_866__boxed_663_; size_t v_x_867__boxed_664_; lean_object* v_res_665_; 
v_x_866__boxed_663_ = lean_unbox_usize(v_x_659_);
lean_dec(v_x_659_);
v_x_867__boxed_664_ = lean_unbox_usize(v_x_660_);
lean_dec(v_x_660_);
v_res_665_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0(v_00_u03b2_657_, v_x_658_, v_x_866__boxed_663_, v_x_867__boxed_664_, v_x_661_, v_x_662_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_666_, lean_object* v_n_667_, lean_object* v_k_668_, lean_object* v_v_669_){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(v_n_667_, v_k_668_, v_v_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_671_, size_t v_depth_672_, lean_object* v_keys_673_, lean_object* v_vals_674_, lean_object* v_heq_675_, lean_object* v_i_676_, lean_object* v_entries_677_){
_start:
{
lean_object* v___x_678_; 
v___x_678_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_depth_672_, v_keys_673_, v_vals_674_, v_i_676_, v_entries_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_679_, lean_object* v_depth_680_, lean_object* v_keys_681_, lean_object* v_vals_682_, lean_object* v_heq_683_, lean_object* v_i_684_, lean_object* v_entries_685_){
_start:
{
size_t v_depth_boxed_686_; lean_object* v_res_687_; 
v_depth_boxed_686_ = lean_unbox_usize(v_depth_680_);
lean_dec(v_depth_680_);
v_res_687_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2(v_00_u03b2_679_, v_depth_boxed_686_, v_keys_681_, v_vals_682_, v_heq_683_, v_i_684_, v_entries_685_);
lean_dec_ref(v_vals_682_);
lean_dec_ref(v_keys_681_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_688_, lean_object* v_x_689_, lean_object* v_x_690_, lean_object* v_x_691_, lean_object* v_x_692_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(v_x_689_, v_x_690_, v_x_691_, v_x_692_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(lean_object* v_v_694_, lean_object* v_p_695_, lean_object* v_x_696_, size_t v_x_697_, size_t v_x_698_){
_start:
{
if (lean_ptr_tag(v_x_696_) == 0)
{
lean_object* v_cs_699_; size_t v_j_700_; lean_object* v___x_701_; lean_object* v___x_702_; uint8_t v___x_703_; 
v_cs_699_ = lean_ctor_get(v_x_696_, 0);
v_j_700_ = lean_usize_shift_right(v_x_697_, v_x_698_);
v___x_701_ = lean_usize_to_nat(v_j_700_);
v___x_702_ = lean_array_get_size(v_cs_699_);
v___x_703_ = lean_nat_dec_lt(v___x_701_, v___x_702_);
if (v___x_703_ == 0)
{
lean_dec(v___x_701_);
lean_dec_ref(v_p_695_);
lean_dec(v_v_694_);
return v_x_696_;
}
else
{
lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_722_; 
lean_inc_ref(v_cs_699_);
v_isSharedCheck_722_ = !lean_is_exclusive(v_x_696_);
if (v_isSharedCheck_722_ == 0)
{
lean_object* v_unused_723_; 
v_unused_723_ = lean_ctor_get(v_x_696_, 0);
lean_dec(v_unused_723_);
v___x_705_ = v_x_696_;
v_isShared_706_ = v_isSharedCheck_722_;
goto v_resetjp_704_;
}
else
{
lean_dec(v_x_696_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_722_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
size_t v___x_707_; size_t v___x_708_; size_t v___x_709_; size_t v_i_710_; size_t v___x_711_; size_t v_shift_712_; lean_object* v_xs_713_; lean_object* v_v_714_; lean_object* v___x_715_; lean_object* v_xs_x27_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_707_ = ((size_t)1ULL);
v___x_708_ = lean_usize_shift_left(v___x_707_, v_x_698_);
v___x_709_ = lean_usize_sub(v___x_708_, v___x_707_);
v_i_710_ = lean_usize_land(v_x_697_, v___x_709_);
v___x_711_ = ((size_t)5ULL);
v_shift_712_ = lean_usize_sub(v_x_698_, v___x_711_);
v_xs_713_ = lean_ensure_exclusive_array(v_cs_699_);
v_v_714_ = lean_array_fget_borrowed(v_xs_713_, v___x_701_);
v___x_715_ = lean_box(0);
v_xs_x27_716_ = lean_array_fset_exclusive_no_dec(v_xs_713_, v___x_701_, v___x_715_);
v___x_717_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_694_, v_p_695_, v_v_714_, v_i_710_, v_shift_712_);
v___x_718_ = lean_array_fset(v_xs_x27_716_, v___x_701_, v___x_717_);
lean_dec(v___x_701_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 0, v___x_718_);
v___x_720_ = v___x_705_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v___x_718_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
}
else
{
lean_object* v_vs_724_; lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v_vs_724_ = lean_ctor_get(v_x_696_, 0);
v___x_725_ = lean_usize_to_nat(v_x_697_);
v___x_726_ = lean_array_get_size(v_vs_724_);
v___x_727_ = lean_nat_dec_lt(v___x_725_, v___x_726_);
if (v___x_727_ == 0)
{
lean_dec(v___x_725_);
lean_dec_ref(v_p_695_);
lean_dec(v_v_694_);
return v_x_696_;
}
else
{
lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_740_; 
lean_inc_ref(v_vs_724_);
v_isSharedCheck_740_ = !lean_is_exclusive(v_x_696_);
if (v_isSharedCheck_740_ == 0)
{
lean_object* v_unused_741_; 
v_unused_741_ = lean_ctor_get(v_x_696_, 0);
lean_dec(v_unused_741_);
v___x_729_ = v_x_696_;
v_isShared_730_ = v_isSharedCheck_740_;
goto v_resetjp_728_;
}
else
{
lean_dec(v_x_696_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_740_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v_xs_731_; lean_object* v_v_732_; lean_object* v___x_733_; lean_object* v_xs_x27_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
v_xs_731_ = lean_ensure_exclusive_array(v_vs_724_);
v_v_732_ = lean_array_fget_borrowed(v_xs_731_, v___x_725_);
v___x_733_ = lean_box(0);
v_xs_x27_734_ = lean_array_fset_exclusive_no_dec(v_xs_731_, v___x_725_, v___x_733_);
v___x_735_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_732_, v_v_694_, v_p_695_);
v___x_736_ = lean_array_fset(v_xs_x27_734_, v___x_725_, v___x_735_);
lean_dec(v___x_725_);
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 0, v___x_736_);
v___x_738_ = v___x_729_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v___x_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0___boxed(lean_object* v_v_742_, lean_object* v_p_743_, lean_object* v_x_744_, lean_object* v_x_745_, lean_object* v_x_746_){
_start:
{
size_t v_x_149__boxed_747_; size_t v_x_150__boxed_748_; lean_object* v_res_749_; 
v_x_149__boxed_747_ = lean_unbox_usize(v_x_745_);
lean_dec(v_x_745_);
v_x_150__boxed_748_ = lean_unbox_usize(v_x_746_);
lean_dec(v_x_746_);
v_res_749_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_742_, v_p_743_, v_x_744_, v_x_149__boxed_747_, v_x_150__boxed_748_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(lean_object* v_v_750_, lean_object* v_p_751_, lean_object* v_t_752_, lean_object* v_i_753_){
_start:
{
lean_object* v_root_754_; lean_object* v_tail_755_; lean_object* v_size_756_; size_t v_shift_757_; lean_object* v_tailOff_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_783_; 
v_root_754_ = lean_ctor_get(v_t_752_, 0);
v_tail_755_ = lean_ctor_get(v_t_752_, 1);
v_size_756_ = lean_ctor_get(v_t_752_, 2);
v_shift_757_ = lean_ctor_get_usize(v_t_752_, 4);
v_tailOff_758_ = lean_ctor_get(v_t_752_, 3);
v_isSharedCheck_783_ = !lean_is_exclusive(v_t_752_);
if (v_isSharedCheck_783_ == 0)
{
v___x_760_ = v_t_752_;
v_isShared_761_ = v_isSharedCheck_783_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_tailOff_758_);
lean_inc(v_size_756_);
lean_inc(v_tail_755_);
lean_inc(v_root_754_);
lean_dec(v_t_752_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_783_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
uint8_t v___x_762_; 
v___x_762_ = lean_nat_dec_le(v_tailOff_758_, v_i_753_);
if (v___x_762_ == 0)
{
size_t v___x_763_; lean_object* v___x_764_; lean_object* v___x_766_; 
v___x_763_ = lean_usize_of_nat(v_i_753_);
v___x_764_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_750_, v_p_751_, v_root_754_, v___x_763_, v_shift_757_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v___x_764_);
v___x_766_ = v___x_760_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_tail_755_);
lean_ctor_set(v_reuseFailAlloc_767_, 2, v_size_756_);
lean_ctor_set(v_reuseFailAlloc_767_, 3, v_tailOff_758_);
lean_ctor_set_usize(v_reuseFailAlloc_767_, 4, v_shift_757_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
return v___x_766_;
}
}
else
{
lean_object* v___x_768_; lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_768_ = lean_nat_sub(v_i_753_, v_tailOff_758_);
v___x_769_ = lean_array_get_size(v_tail_755_);
v___x_770_ = lean_nat_dec_lt(v___x_768_, v___x_769_);
if (v___x_770_ == 0)
{
lean_object* v___x_772_; 
lean_dec(v___x_768_);
lean_dec_ref(v_p_751_);
lean_dec(v_v_750_);
if (v_isShared_761_ == 0)
{
v___x_772_ = v___x_760_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_root_754_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_tail_755_);
lean_ctor_set(v_reuseFailAlloc_773_, 2, v_size_756_);
lean_ctor_set(v_reuseFailAlloc_773_, 3, v_tailOff_758_);
lean_ctor_set_usize(v_reuseFailAlloc_773_, 4, v_shift_757_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
else
{
lean_object* v_xs_774_; lean_object* v_v_775_; lean_object* v___x_776_; lean_object* v_xs_x27_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_781_; 
v_xs_774_ = lean_ensure_exclusive_array(v_tail_755_);
v_v_775_ = lean_array_fget_borrowed(v_xs_774_, v___x_768_);
v___x_776_ = lean_box(0);
v_xs_x27_777_ = lean_array_fset_exclusive_no_dec(v_xs_774_, v___x_768_, v___x_776_);
v___x_778_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_775_, v_v_750_, v_p_751_);
v___x_779_ = lean_array_fset(v_xs_x27_777_, v___x_768_, v___x_778_);
lean_dec(v___x_768_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 1, v___x_779_);
v___x_781_ = v___x_760_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v_root_754_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v___x_779_);
lean_ctor_set(v_reuseFailAlloc_782_, 2, v_size_756_);
lean_ctor_set(v_reuseFailAlloc_782_, 3, v_tailOff_758_);
lean_ctor_set_usize(v_reuseFailAlloc_782_, 4, v_shift_757_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0___boxed(lean_object* v_v_784_, lean_object* v_p_785_, lean_object* v_t_786_, lean_object* v_i_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(v_v_784_, v_p_785_, v_t_786_, v_i_787_);
lean_dec(v_i_787_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0(lean_object* v_v_789_, lean_object* v_p_790_, lean_object* v_u_791_, lean_object* v_s_792_){
_start:
{
lean_object* v_id_793_; lean_object* v_nodes_794_; lean_object* v_nodeMap_795_; lean_object* v_cnstrs_796_; lean_object* v_cnstrsOf_797_; lean_object* v_cnstrPeers_798_; lean_object* v_zero_x3f_799_; lean_object* v_fixed_800_; lean_object* v_sources_801_; lean_object* v_targets_802_; lean_object* v_proofs_803_; lean_object* v_propagate_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_812_; 
v_id_793_ = lean_ctor_get(v_s_792_, 0);
v_nodes_794_ = lean_ctor_get(v_s_792_, 1);
v_nodeMap_795_ = lean_ctor_get(v_s_792_, 2);
v_cnstrs_796_ = lean_ctor_get(v_s_792_, 3);
v_cnstrsOf_797_ = lean_ctor_get(v_s_792_, 4);
v_cnstrPeers_798_ = lean_ctor_get(v_s_792_, 5);
v_zero_x3f_799_ = lean_ctor_get(v_s_792_, 6);
v_fixed_800_ = lean_ctor_get(v_s_792_, 7);
v_sources_801_ = lean_ctor_get(v_s_792_, 8);
v_targets_802_ = lean_ctor_get(v_s_792_, 9);
v_proofs_803_ = lean_ctor_get(v_s_792_, 10);
v_propagate_804_ = lean_ctor_get(v_s_792_, 11);
v_isSharedCheck_812_ = !lean_is_exclusive(v_s_792_);
if (v_isSharedCheck_812_ == 0)
{
v___x_806_ = v_s_792_;
v_isShared_807_ = v_isSharedCheck_812_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_propagate_804_);
lean_inc(v_proofs_803_);
lean_inc(v_targets_802_);
lean_inc(v_sources_801_);
lean_inc(v_fixed_800_);
lean_inc(v_zero_x3f_799_);
lean_inc(v_cnstrPeers_798_);
lean_inc(v_cnstrsOf_797_);
lean_inc(v_cnstrs_796_);
lean_inc(v_nodeMap_795_);
lean_inc(v_nodes_794_);
lean_inc(v_id_793_);
lean_dec(v_s_792_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_812_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
lean_object* v___x_808_; lean_object* v___x_810_; 
v___x_808_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(v_v_789_, v_p_790_, v_proofs_803_, v_u_791_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 10, v___x_808_);
v___x_810_ = v___x_806_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v_id_793_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_nodes_794_);
lean_ctor_set(v_reuseFailAlloc_811_, 2, v_nodeMap_795_);
lean_ctor_set(v_reuseFailAlloc_811_, 3, v_cnstrs_796_);
lean_ctor_set(v_reuseFailAlloc_811_, 4, v_cnstrsOf_797_);
lean_ctor_set(v_reuseFailAlloc_811_, 5, v_cnstrPeers_798_);
lean_ctor_set(v_reuseFailAlloc_811_, 6, v_zero_x3f_799_);
lean_ctor_set(v_reuseFailAlloc_811_, 7, v_fixed_800_);
lean_ctor_set(v_reuseFailAlloc_811_, 8, v_sources_801_);
lean_ctor_set(v_reuseFailAlloc_811_, 9, v_targets_802_);
lean_ctor_set(v_reuseFailAlloc_811_, 10, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_811_, 11, v_propagate_804_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
return v___x_810_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0___boxed(lean_object* v_v_813_, lean_object* v_p_814_, lean_object* v_u_815_, lean_object* v_s_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0(v_v_813_, v_p_814_, v_u_815_, v_s_816_);
lean_dec(v_u_815_);
return v_res_817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(lean_object* v_u_818_, lean_object* v_v_819_, lean_object* v_p_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
lean_object* v___f_824_; 
v___f_824_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_824_, 0, v_v_819_);
lean_closure_set(v___f_824_, 1, v_p_820_);
lean_closure_set(v___f_824_, 2, v_u_818_);
return l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_824_, v_a_821_, v_a_822_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___boxed(lean_object* v_u_827_, lean_object* v_v_828_, lean_object* v_p_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
lean_object* v_res_833_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_827_, v_v_828_, v_p_829_, v_a_830_, v_a_831_);
v_res_833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_833_, 0, _res.v0);
}
lean_dec(v_a_831_);
lean_dec(v_a_830_);
return v_res_833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(lean_object* v_u_834_, lean_object* v_v_835_, lean_object* v_p_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_834_, v_v_835_, v_p_836_, v_a_837_, v_a_838_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___boxed(lean_object* v_u_851_, lean_object* v_v_852_, lean_object* v_p_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_){
_start:
{
lean_object* v_res_866_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(v_u_851_, v_v_852_, v_p_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
lean_dec(v_a_864_);
lean_dec_ref(v_a_863_);
lean_dec(v_a_862_);
lean_dec_ref(v_a_861_);
lean_dec(v_a_860_);
lean_dec_ref(v_a_859_);
lean_dec(v_a_858_);
lean_dec_ref(v_a_857_);
lean_dec(v_a_856_);
lean_dec(v_a_855_);
lean_dec(v_a_854_);
return v_res_866_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(lean_object* v_u_867_, lean_object* v_v_868_, lean_object* v_k_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_){
_start:
{
lean_object* v___y_874_; uint8_t v___y_875_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_867_, v_v_868_, v_a_870_, v_a_871_, v_a_872_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
if (v___y_875_ == 0)
{
if (lean_obj_tag(v___y_874_) == 1)
{
lean_object* v_val_876_; uint8_t v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; uint8_t v___x_881_; uint8_t v_tag_882_; lean_object* v___x_883_; 
v_val_876_ = lean_ctor_get(v___y_874_, 0);
lean_inc(v_val_876_);
lean_dec_ref_known(v___y_874_, 1);
v___x_877_ = l_Lean_Meta_Grind_Order_Weight_compare(v_k_869_, v_val_876_);
lean_dec(v_val_876_);
v___x_878_ = lean_box(v___x_877_);
v___x_879_ = lean_obj_tag_nat(v___x_878_);
lean_dec(v___x_878_);
v___x_880_ = lean_unsigned_to_nat(0u);
v___x_881_ = lean_nat_dec_eq(v___x_879_, v___x_880_);
v_tag_882_ = 0;
v___x_883_ = lean_box(v___x_881_);
struct lean_results_1 _res = {v___x_883_, v_tag_882_};
return _res;
}
else
{
uint8_t v___x_884_; uint8_t v_tag_885_; lean_object* v___x_886_; 
lean_dec(v___y_874_);
v___x_884_ = 1;
v_tag_885_ = 0;
v___x_886_ = lean_box(v___x_884_);
struct lean_results_1 _res = {v___x_886_, v_tag_885_};
return _res;
}
}
else
{
uint8_t v_tag_887_; 
v_tag_887_ = 1;
struct lean_results_1 _res = {v___y_874_, v_tag_887_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg___boxed(lean_object* v_u_888_, lean_object* v_v_889_, lean_object* v_k_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_res_895_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_888_, v_v_889_, v_k_890_, v_a_891_, v_a_892_, v_a_893_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec_ref(v_a_893_);
lean_dec(v_a_892_);
lean_dec(v_a_891_);
lean_dec_ref(v_k_890_);
lean_dec(v_v_889_);
lean_dec(v_u_888_);
return v_res_895_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(lean_object* v_u_896_, lean_object* v_v_897_, lean_object* v_k_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_896_, v_v_897_, v_k_898_, v_a_899_, v_a_900_, v_a_908_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___boxed(lean_object* v_u_913_, lean_object* v_v_914_, lean_object* v_k_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_){
_start:
{
lean_object* v_res_928_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(v_u_913_, v_v_914_, v_k_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_);
v_res_928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_928_, 0, _res.v0);
}
lean_dec(v_a_926_);
lean_dec_ref(v_a_925_);
lean_dec(v_a_924_);
lean_dec_ref(v_a_923_);
lean_dec(v_a_922_);
lean_dec_ref(v_a_921_);
lean_dec(v_a_920_);
lean_dec_ref(v_a_919_);
lean_dec(v_a_918_);
lean_dec(v_a_917_);
lean_dec(v_a_916_);
lean_dec_ref(v_k_915_);
lean_dec(v_v_914_);
lean_dec(v_u_913_);
return v_res_928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0(lean_object* v_p_929_, lean_object* v_s_930_){
_start:
{
lean_object* v_id_931_; lean_object* v_nodes_932_; lean_object* v_nodeMap_933_; lean_object* v_cnstrs_934_; lean_object* v_cnstrsOf_935_; lean_object* v_cnstrPeers_936_; lean_object* v_zero_x3f_937_; lean_object* v_fixed_938_; lean_object* v_sources_939_; lean_object* v_targets_940_; lean_object* v_proofs_941_; lean_object* v_propagate_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_950_; 
v_id_931_ = lean_ctor_get(v_s_930_, 0);
v_nodes_932_ = lean_ctor_get(v_s_930_, 1);
v_nodeMap_933_ = lean_ctor_get(v_s_930_, 2);
v_cnstrs_934_ = lean_ctor_get(v_s_930_, 3);
v_cnstrsOf_935_ = lean_ctor_get(v_s_930_, 4);
v_cnstrPeers_936_ = lean_ctor_get(v_s_930_, 5);
v_zero_x3f_937_ = lean_ctor_get(v_s_930_, 6);
v_fixed_938_ = lean_ctor_get(v_s_930_, 7);
v_sources_939_ = lean_ctor_get(v_s_930_, 8);
v_targets_940_ = lean_ctor_get(v_s_930_, 9);
v_proofs_941_ = lean_ctor_get(v_s_930_, 10);
v_propagate_942_ = lean_ctor_get(v_s_930_, 11);
v_isSharedCheck_950_ = !lean_is_exclusive(v_s_930_);
if (v_isSharedCheck_950_ == 0)
{
v___x_944_ = v_s_930_;
v_isShared_945_ = v_isSharedCheck_950_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_propagate_942_);
lean_inc(v_proofs_941_);
lean_inc(v_targets_940_);
lean_inc(v_sources_939_);
lean_inc(v_fixed_938_);
lean_inc(v_zero_x3f_937_);
lean_inc(v_cnstrPeers_936_);
lean_inc(v_cnstrsOf_935_);
lean_inc(v_cnstrs_934_);
lean_inc(v_nodeMap_933_);
lean_inc(v_nodes_932_);
lean_inc(v_id_931_);
lean_dec(v_s_930_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_950_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v___x_946_; lean_object* v___x_948_; 
v___x_946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_946_, 0, v_p_929_);
lean_ctor_set(v___x_946_, 1, v_propagate_942_);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 11, v___x_946_);
v___x_948_ = v___x_944_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_id_931_);
lean_ctor_set(v_reuseFailAlloc_949_, 1, v_nodes_932_);
lean_ctor_set(v_reuseFailAlloc_949_, 2, v_nodeMap_933_);
lean_ctor_set(v_reuseFailAlloc_949_, 3, v_cnstrs_934_);
lean_ctor_set(v_reuseFailAlloc_949_, 4, v_cnstrsOf_935_);
lean_ctor_set(v_reuseFailAlloc_949_, 5, v_cnstrPeers_936_);
lean_ctor_set(v_reuseFailAlloc_949_, 6, v_zero_x3f_937_);
lean_ctor_set(v_reuseFailAlloc_949_, 7, v_fixed_938_);
lean_ctor_set(v_reuseFailAlloc_949_, 8, v_sources_939_);
lean_ctor_set(v_reuseFailAlloc_949_, 9, v_targets_940_);
lean_ctor_set(v_reuseFailAlloc_949_, 10, v_proofs_941_);
lean_ctor_set(v_reuseFailAlloc_949_, 11, v___x_946_);
v___x_948_ = v_reuseFailAlloc_949_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
return v___x_948_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(lean_object* v_cls_954_, lean_object* v_msg_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_ref_961_; lean_object* v___y_962_; uint8_t v___y_963_; lean_object* v___x_964_; lean_object* v_traceState_965_; lean_object* v_env_966_; lean_object* v_nextMacroScope_967_; lean_object* v_ngen_968_; lean_object* v_auxDeclNGen_969_; lean_object* v_cache_970_; lean_object* v_recordedDeps_971_; lean_object* v_messages_972_; lean_object* v_infoState_973_; lean_object* v_snapshotTasks_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_1002_; 
v_ref_961_ = lean_ctor_get(v___y_958_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(v_msg_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
v___x_964_ = lean_st_ref_take(v___y_959_);
v_traceState_965_ = lean_ctor_get(v___x_964_, 4);
v_env_966_ = lean_ctor_get(v___x_964_, 0);
v_nextMacroScope_967_ = lean_ctor_get(v___x_964_, 1);
v_ngen_968_ = lean_ctor_get(v___x_964_, 2);
v_auxDeclNGen_969_ = lean_ctor_get(v___x_964_, 3);
v_cache_970_ = lean_ctor_get(v___x_964_, 5);
v_recordedDeps_971_ = lean_ctor_get(v___x_964_, 6);
v_messages_972_ = lean_ctor_get(v___x_964_, 7);
v_infoState_973_ = lean_ctor_get(v___x_964_, 8);
v_snapshotTasks_974_ = lean_ctor_get(v___x_964_, 9);
v_isSharedCheck_1002_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_1002_ == 0)
{
v___x_976_ = v___x_964_;
v_isShared_977_ = v_isSharedCheck_1002_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_snapshotTasks_974_);
lean_inc(v_infoState_973_);
lean_inc(v_messages_972_);
lean_inc(v_recordedDeps_971_);
lean_inc(v_cache_970_);
lean_inc(v_traceState_965_);
lean_inc(v_auxDeclNGen_969_);
lean_inc(v_ngen_968_);
lean_inc(v_nextMacroScope_967_);
lean_inc(v_env_966_);
lean_dec(v___x_964_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_1002_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
uint64_t v_tid_978_; lean_object* v_traces_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1001_; 
v_tid_978_ = lean_ctor_get_uint64(v_traceState_965_, sizeof(void*)*1);
v_traces_979_ = lean_ctor_get(v_traceState_965_, 0);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_traceState_965_);
if (v_isSharedCheck_1001_ == 0)
{
v___x_981_ = v_traceState_965_;
v_isShared_982_ = v_isSharedCheck_1001_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_traces_979_);
lean_dec(v_traceState_965_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1001_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_984_; double v___x_985_; uint8_t v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_983_ = lean_box(0);
v___x_984_ = lean_box(0);
v___x_985_ = lean_float_of_bits(0ULL);
v___x_986_ = 0;
v___x_987_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0));
v___x_988_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_988_, 0, v_cls_954_);
lean_ctor_set(v___x_988_, 1, v___x_984_);
lean_ctor_set(v___x_988_, 2, v___x_987_);
lean_ctor_set_float(v___x_988_, sizeof(void*)*3, v___x_985_);
lean_ctor_set_float(v___x_988_, sizeof(void*)*3 + 8, v___x_985_);
lean_ctor_set_uint8(v___x_988_, sizeof(void*)*3 + 16, v___x_986_);
v___x_989_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1));
v___x_990_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_990_, 0, v___x_988_);
lean_ctor_set(v___x_990_, 1, v___y_962_);
lean_ctor_set(v___x_990_, 2, v___x_989_);
lean_inc(v_ref_961_);
v___x_991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_991_, 0, v_ref_961_);
lean_ctor_set(v___x_991_, 1, v___x_990_);
v___x_992_ = l_Lean_PersistentArray_push___redArg(v_traces_979_, v___x_991_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 0, v___x_992_);
v___x_994_ = v___x_981_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v___x_992_);
lean_ctor_set_uint64(v_reuseFailAlloc_1000_, sizeof(void*)*1, v_tid_978_);
v___x_994_ = v_reuseFailAlloc_1000_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_996_; 
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 4, v___x_994_);
v___x_996_ = v___x_976_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v_env_966_);
lean_ctor_set(v_reuseFailAlloc_999_, 1, v_nextMacroScope_967_);
lean_ctor_set(v_reuseFailAlloc_999_, 2, v_ngen_968_);
lean_ctor_set(v_reuseFailAlloc_999_, 3, v_auxDeclNGen_969_);
lean_ctor_set(v_reuseFailAlloc_999_, 4, v___x_994_);
lean_ctor_set(v_reuseFailAlloc_999_, 5, v_cache_970_);
lean_ctor_set(v_reuseFailAlloc_999_, 6, v_recordedDeps_971_);
lean_ctor_set(v_reuseFailAlloc_999_, 7, v_messages_972_);
lean_ctor_set(v_reuseFailAlloc_999_, 8, v_infoState_973_);
lean_ctor_set(v_reuseFailAlloc_999_, 9, v_snapshotTasks_974_);
v___x_996_ = v_reuseFailAlloc_999_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
lean_object* v___x_997_; uint8_t v_tag_998_; 
v___x_997_ = lean_st_ref_put(v___y_959_, v___x_996_);
v_tag_998_ = 0;
struct lean_results_1 _res = {v___x_983_, v_tag_998_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___boxed(lean_object* v_cls_1003_, lean_object* v_msg_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1003_, v_msg_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
return v_res_1010_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7(void){
_start:
{
lean_object* v_cls_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v_cls_1023_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4));
v___x_1024_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_1025_ = l_Lean_Name_append(v___x_1024_, v_cls_1023_);
return v___x_1025_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(lean_object* v_p_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_toCold_1039_; lean_object* v_options_1040_; lean_object* v_inheritedTraceOptions_1041_; uint8_t v_hasTrace_1042_; lean_object* v___f_1043_; 
v_toCold_1039_ = lean_ctor_get(v_a_1036_, 0);
v_options_1040_ = lean_ctor_get(v_toCold_1039_, 2);
v_inheritedTraceOptions_1041_ = lean_ctor_get(v_toCold_1039_, 11);
v_hasTrace_1042_ = lean_ctor_get_uint8(v_options_1040_, sizeof(void*)*1);
lean_inc_ref(v_p_1026_);
v___f_1043_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0), 2, 1);
lean_closure_set(v___f_1043_, 0, v_p_1026_);
if (v_hasTrace_1042_ == 0)
{
lean_dec_ref(v_p_1026_);
return l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1043_, v_a_1027_, v_a_1028_);
}
else
{
lean_object* v_cls_1046_; lean_object* v___x_1047_; uint8_t v___x_1048_; 
v_cls_1046_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4));
v___x_1047_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7);
v___x_1048_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1041_, v_options_1040_, v___x_1047_);
if (v___x_1048_ == 0)
{
lean_dec_ref(v_p_1026_);
return l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1043_, v_a_1027_, v_a_1028_);
}
else
{
lean_object* v___y_1051_; uint8_t v___y_1052_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(v_p_1026_, v_a_1027_, v_a_1028_, v_a_1036_);
v___y_1051_ = _res.v0;
v___y_1052_ = _res.v1;
}
if (v___y_1052_ == 0)
{
lean_object* v___y_1053_; uint8_t v___y_1054_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1046_, v___y_1051_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
lean_dec(v___y_1053_);
return l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1043_, v_a_1027_, v_a_1028_);
}
else
{
lean_dec_ref(v___f_1043_);
struct lean_results_1 _res = {v___y_1053_, v___y_1054_};
return _res;
}
}
else
{
uint8_t v_tag_1057_; 
lean_dec_ref(v___f_1043_);
v_tag_1057_ = 1;
struct lean_results_1 _res = {v___y_1051_, v_tag_1057_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___boxed(lean_object* v_p_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v_p_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
lean_dec(v_a_1069_);
lean_dec_ref(v_a_1068_);
lean_dec(v_a_1067_);
lean_dec_ref(v_a_1066_);
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
lean_dec(v_a_1061_);
lean_dec(v_a_1060_);
lean_dec(v_a_1059_);
return v_res_1071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(lean_object* v_cls_1072_, lean_object* v_msg_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1072_, v_msg_1073_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___boxed(lean_object* v_cls_1088_, lean_object* v_msg_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_res_1102_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(v_cls_1088_, v_msg_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
v_res_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1102_, 0, _res.v0);
}
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec(v___y_1090_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1103_, lean_object* v_vals_1104_, lean_object* v_k_1105_, lean_object* v_miss_1106_, size_t v_i_1107_){
_start:
{
size_t v___x_1108_; uint8_t v___x_1109_; 
v___x_1108_ = lean_array_size(v_keys_1103_);
v___x_1109_ = lean_usize_dec_lt(v_i_1107_, v___x_1108_);
if (v___x_1109_ == 0)
{
lean_inc(v_miss_1106_);
return v_miss_1106_;
}
else
{
lean_object* v_key_1110_; size_t v___x_1111_; size_t v___x_1112_; uint8_t v___x_1113_; 
v_key_1110_ = lean_array_uget_borrowed(v_keys_1103_, v_i_1107_);
v___x_1111_ = lean_ptr_addr(v_k_1105_);
v___x_1112_ = lean_ptr_addr(v_key_1110_);
v___x_1113_ = lean_usize_dec_eq(v___x_1111_, v___x_1112_);
if (v___x_1113_ == 0)
{
size_t v___x_1114_; size_t v___x_1115_; 
v___x_1114_ = ((size_t)1ULL);
v___x_1115_ = lean_usize_add(v_i_1107_, v___x_1114_);
v_i_1107_ = v___x_1115_;
goto _start;
}
else
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = lean_array_uget_borrowed(v_vals_1104_, v_i_1107_);
lean_inc(v___x_1117_);
v___x_1118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1118_, 0, v___x_1117_);
return v___x_1118_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1119_, lean_object* v_vals_1120_, lean_object* v_k_1121_, lean_object* v_miss_1122_, lean_object* v_i_1123_){
_start:
{
size_t v_i_boxed_1124_; lean_object* v_res_1125_; 
v_i_boxed_1124_ = lean_unbox_usize(v_i_1123_);
lean_dec(v_i_1123_);
v_res_1125_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1119_, v_vals_1120_, v_k_1121_, v_miss_1122_, v_i_boxed_1124_);
lean_dec(v_miss_1122_);
lean_dec_ref(v_k_1121_);
lean_dec_ref(v_vals_1120_);
lean_dec_ref(v_keys_1119_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(lean_object* v_x_1126_, size_t v_x_1127_, lean_object* v_x_1128_){
_start:
{
if (lean_ptr_tag(v_x_1126_) == 0)
{
lean_object* v_es_1129_; lean_object* v___x_1130_; size_t v___x_1131_; size_t v___x_1132_; lean_object* v_j_1133_; lean_object* v___x_1134_; 
v_es_1129_ = lean_ctor_get(v_x_1126_, 0);
v___x_1130_ = lean_box(2);
v___x_1131_ = ((size_t)31ULL);
v___x_1132_ = lean_usize_land(v_x_1127_, v___x_1131_);
v_j_1133_ = lean_usize_to_nat(v___x_1132_);
v___x_1134_ = lean_array_get_borrowed(v___x_1130_, v_es_1129_, v_j_1133_);
lean_dec(v_j_1133_);
switch(lean_obj_tag(v___x_1134_))
{
case 0:
{
lean_object* v_key_1135_; lean_object* v_val_1136_; size_t v___x_1137_; size_t v___x_1138_; uint8_t v___x_1139_; 
v_key_1135_ = lean_ctor_get(v___x_1134_, 0);
v_val_1136_ = lean_ctor_get(v___x_1134_, 1);
v___x_1137_ = lean_ptr_addr(v_x_1128_);
v___x_1138_ = lean_ptr_addr(v_key_1135_);
v___x_1139_ = lean_usize_dec_eq(v___x_1137_, v___x_1138_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1140_; 
v___x_1140_ = lean_box(0);
return v___x_1140_;
}
else
{
lean_object* v___x_1141_; 
lean_inc(v_val_1136_);
v___x_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1141_, 0, v_val_1136_);
return v___x_1141_;
}
}
case 1:
{
lean_object* v_node_1142_; size_t v___x_1143_; size_t v___x_1144_; 
v_node_1142_ = lean_ctor_get(v___x_1134_, 0);
v___x_1143_ = ((size_t)5ULL);
v___x_1144_ = lean_usize_shift_right(v_x_1127_, v___x_1143_);
v_x_1126_ = v_node_1142_;
v_x_1127_ = v___x_1144_;
goto _start;
}
case 2:
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_box(0);
return v___x_1146_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1147_; lean_object* v_vs_1148_; lean_object* v___x_1149_; size_t v_i_1150_; lean_object* v___x_1151_; 
v_ks_1147_ = lean_ctor_get(v_x_1126_, 0);
v_vs_1148_ = lean_ctor_get(v_x_1126_, 1);
v___x_1149_ = lean_box(0);
v_i_1150_ = ((size_t)0ULL);
v___x_1151_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_ks_1147_, v_vs_1148_, v_x_1128_, v___x_1149_, v_i_1150_);
return v___x_1151_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg___boxed(lean_object* v_x_1152_, lean_object* v_x_1153_, lean_object* v_x_1154_){
_start:
{
size_t v_x_12154__boxed_1155_; lean_object* v_res_1156_; 
v_x_12154__boxed_1155_ = lean_unbox_usize(v_x_1153_);
lean_dec(v_x_1153_);
v_res_1156_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1152_, v_x_12154__boxed_1155_, v_x_1154_);
lean_dec_ref(v_x_1154_);
lean_dec_ref(v_x_1152_);
return v_res_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(lean_object* v_x_1157_, lean_object* v_x_1158_){
_start:
{
size_t v___x_1159_; size_t v___x_1160_; size_t v___x_1161_; uint64_t v___x_1162_; size_t v___x_1163_; lean_object* v___x_1164_; 
v___x_1159_ = lean_ptr_addr(v_x_1158_);
v___x_1160_ = ((size_t)3ULL);
v___x_1161_ = lean_usize_shift_right(v___x_1159_, v___x_1160_);
v___x_1162_ = lean_usize_to_uint64(v___x_1161_);
v___x_1163_ = lean_uint64_to_usize(v___x_1162_);
v___x_1164_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1157_, v___x_1163_, v_x_1158_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg___boxed(lean_object* v_x_1165_, lean_object* v_x_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1165_, v_x_1166_);
lean_dec_ref(v_x_1166_);
lean_dec_ref(v_x_1165_);
return v_res_1167_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5(void){
_start:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1177_ = lean_box(0);
v___x_1178_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4));
v___x_1179_ = l_Lean_mkConst(v___x_1178_, v___x_1177_);
return v___x_1179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateEqTrue(lean_object* v_c_1180_, lean_object* v_e_1181_, lean_object* v_u_1182_, lean_object* v_v_1183_, lean_object* v_k_x27_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_){
_start:
{
lean_object* v_h_1198_; lean_object* v___y_1199_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; lean_object* v___y_1205_; lean_object* v___y_1220_; uint8_t v___y_1221_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1182_, v_v_1183_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v___y_1220_ = _res.v0;
v___y_1221_ = _res.v1;
}
if (v___y_1221_ == 0)
{
lean_object* v___y_1222_; uint8_t v___y_1223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1182_, v_v_1183_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v___y_1222_ = _res.v0;
v___y_1223_ = _res.v1;
}
if (v___y_1223_ == 0)
{
lean_object* v___y_1224_; uint8_t v___y_1225_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1182_, v_a_1185_, v_a_1186_, v_a_1194_);
v___y_1224_ = _res.v0;
v___y_1225_ = _res.v1;
}
if (v___y_1225_ == 0)
{
lean_object* v___y_1226_; uint8_t v___y_1227_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1183_, v_a_1185_, v_a_1186_, v_a_1194_);
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
if (v___y_1227_ == 0)
{
lean_object* v___y_1228_; uint8_t v___y_1229_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkPropagateEqTrueProof(v___y_1224_, v___y_1226_, v___y_1220_, v___y_1222_, v_k_x27_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v___y_1228_ = _res.v0;
v___y_1229_ = _res.v1;
}
lean_dec(v___y_1220_);
if (v___y_1229_ == 0)
{
lean_object* v_h_x3f_1230_; 
v_h_x3f_1230_ = lean_ctor_get(v_c_1180_, 4);
lean_inc(v_h_x3f_1230_);
if (lean_obj_tag(v_h_x3f_1230_) == 1)
{
lean_object* v_e_1231_; lean_object* v_val_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v_e_1231_ = lean_ctor_get(v_c_1180_, 3);
lean_inc_ref(v_e_1231_);
lean_dec_ref(v_c_1180_);
v_val_1232_ = lean_ctor_get(v_h_x3f_1230_, 0);
lean_inc(v_val_1232_);
lean_dec_ref_known(v_h_x3f_1230_, 1);
v___x_1233_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1181_);
v___x_1234_ = l_Lean_mkApp4(v___x_1233_, v_e_1181_, v_e_1231_, v_val_1232_, v___y_1228_);
v_h_1198_ = v___x_1234_;
v___y_1199_ = v_a_1186_;
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1190_;
v___y_1202_ = v_a_1192_;
v___y_1203_ = v_a_1193_;
v___y_1204_ = v_a_1194_;
v___y_1205_ = v_a_1195_;
goto v___jp_1197_;
}
else
{
lean_dec(v_h_x3f_1230_);
lean_dec_ref(v_c_1180_);
v_h_1198_ = v___y_1228_;
v___y_1199_ = v_a_1186_;
v___y_1200_ = v_a_1188_;
v___y_1201_ = v_a_1190_;
v___y_1202_ = v_a_1192_;
v___y_1203_ = v_a_1193_;
v___y_1204_ = v_a_1194_;
v___y_1205_ = v_a_1195_;
goto v___jp_1197_;
}
}
else
{
uint8_t v_tag_1235_; 
lean_dec_ref(v_e_1181_);
lean_dec_ref(v_c_1180_);
v_tag_1235_ = 1;
struct lean_results_1 _res = {v___y_1228_, v_tag_1235_};
return _res;
}
}
else
{
uint8_t v_tag_1236_; 
lean_dec(v___y_1224_);
lean_dec(v___y_1222_);
lean_dec(v___y_1220_);
lean_dec_ref(v_e_1181_);
lean_dec_ref(v_c_1180_);
v_tag_1236_ = 1;
struct lean_results_1 _res = {v___y_1226_, v_tag_1236_};
return _res;
}
}
else
{
uint8_t v_tag_1237_; 
lean_dec(v___y_1222_);
lean_dec(v___y_1220_);
lean_dec_ref(v_e_1181_);
lean_dec_ref(v_c_1180_);
v_tag_1237_ = 1;
struct lean_results_1 _res = {v___y_1224_, v_tag_1237_};
return _res;
}
}
else
{
uint8_t v_tag_1238_; 
lean_dec(v___y_1220_);
lean_dec_ref(v_e_1181_);
lean_dec_ref(v_c_1180_);
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___y_1222_, v_tag_1238_};
return _res;
}
}
else
{
uint8_t v_tag_1239_; 
lean_dec_ref(v_e_1181_);
lean_dec_ref(v_c_1180_);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1220_, v_tag_1239_};
return _res;
}
v___jp_1197_:
{
lean_object* v___y_1206_; uint8_t v___y_1207_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1199_, v___y_1204_);
v___y_1206_ = _res.v0;
v___y_1207_ = _res.v1;
}
if (v___y_1207_ == 0)
{
lean_object* v_termMapInv_1208_; lean_object* v___x_1209_; 
v_termMapInv_1208_ = lean_ctor_get(v___y_1206_, 4);
lean_inc_ref(v_termMapInv_1208_);
lean_dec(v___y_1206_);
v___x_1209_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1208_, v_e_1181_);
lean_dec_ref(v_termMapInv_1208_);
if (lean_obj_tag(v___x_1209_) == 1)
{
lean_object* v_val_1210_; lean_object* v_fst_1211_; lean_object* v_snd_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v_val_1210_ = lean_ctor_get(v___x_1209_, 0);
lean_inc(v_val_1210_);
lean_dec_ref_known(v___x_1209_, 1);
v_fst_1211_ = lean_ctor_get(v_val_1210_, 0);
lean_inc_n(v_fst_1211_, 2);
v_snd_1212_ = lean_ctor_get(v_val_1210_, 1);
lean_inc(v_snd_1212_);
lean_dec(v_val_1210_);
v___x_1213_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1214_ = l_Lean_mkApp4(v___x_1213_, v_fst_1211_, v_e_1181_, v_snd_1212_, v_h_1198_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1211_, v___x_1214_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
}
else
{
lean_dec(v___x_1209_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1181_, v_h_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
}
}
else
{
uint8_t v_tag_1219_; 
lean_dec_ref(v_h_1198_);
lean_dec_ref(v_e_1181_);
v_tag_1219_ = 1;
struct lean_results_1 _res = {v___y_1206_, v_tag_1219_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___boxed(lean_object** _args){
lean_object* v_c_1240_ = _args[0];
lean_object* v_e_1241_ = _args[1];
lean_object* v_u_1242_ = _args[2];
lean_object* v_v_1243_ = _args[3];
lean_object* v_k_x27_1244_ = _args[4];
lean_object* v_a_1245_ = _args[5];
lean_object* v_a_1246_ = _args[6];
lean_object* v_a_1247_ = _args[7];
lean_object* v_a_1248_ = _args[8];
lean_object* v_a_1249_ = _args[9];
lean_object* v_a_1250_ = _args[10];
lean_object* v_a_1251_ = _args[11];
lean_object* v_a_1252_ = _args[12];
lean_object* v_a_1253_ = _args[13];
lean_object* v_a_1254_ = _args[14];
lean_object* v_a_1255_ = _args[15];
lean_object* v_a_1256_ = _args[16];
_start:
{
lean_object* v_res_1257_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1240_, v_e_1241_, v_u_1242_, v_v_1243_, v_k_x27_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_);
v_res_1257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1257_, 0, _res.v0);
}
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
lean_dec(v_a_1251_);
lean_dec_ref(v_a_1250_);
lean_dec(v_a_1249_);
lean_dec_ref(v_a_1248_);
lean_dec(v_a_1247_);
lean_dec(v_a_1246_);
lean_dec(v_a_1245_);
lean_dec_ref(v_k_x27_1244_);
lean_dec(v_v_1243_);
lean_dec(v_u_1242_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(lean_object* v_00_u03b2_1258_, lean_object* v_x_1259_, lean_object* v_x_1260_){
_start:
{
lean_object* v___x_1261_; 
v___x_1261_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1259_, v_x_1260_);
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___boxed(lean_object* v_00_u03b2_1262_, lean_object* v_x_1263_, lean_object* v_x_1264_){
_start:
{
lean_object* v_res_1265_; 
v_res_1265_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(v_00_u03b2_1262_, v_x_1263_, v_x_1264_);
lean_dec_ref(v_x_1264_);
lean_dec_ref(v_x_1263_);
return v_res_1265_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(lean_object* v_00_u03b2_1266_, lean_object* v_x_1267_, size_t v_x_1268_, lean_object* v_x_1269_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1267_, v_x_1268_, v_x_1269_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1271_, lean_object* v_x_1272_, lean_object* v_x_1273_, lean_object* v_x_1274_){
_start:
{
size_t v_x_12382__boxed_1275_; lean_object* v_res_1276_; 
v_x_12382__boxed_1275_ = lean_unbox_usize(v_x_1273_);
lean_dec(v_x_1273_);
v_res_1276_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(v_00_u03b2_1271_, v_x_1272_, v_x_12382__boxed_1275_, v_x_1274_);
lean_dec_ref(v_x_1274_);
lean_dec_ref(v_x_1272_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1277_, lean_object* v_keys_1278_, lean_object* v_vals_1279_, lean_object* v_heq_1280_, lean_object* v_k_1281_, lean_object* v_miss_1282_, size_t v_i_1283_){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1278_, v_vals_1279_, v_k_1281_, v_miss_1282_, v_i_1283_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1285_, lean_object* v_keys_1286_, lean_object* v_vals_1287_, lean_object* v_heq_1288_, lean_object* v_k_1289_, lean_object* v_miss_1290_, lean_object* v_i_1291_){
_start:
{
size_t v_i_boxed_1292_; lean_object* v_res_1293_; 
v_i_boxed_1292_ = lean_unbox_usize(v_i_1291_);
lean_dec(v_i_1291_);
v_res_1293_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(v_00_u03b2_1285_, v_keys_1286_, v_vals_1287_, v_heq_1288_, v_k_1289_, v_miss_1290_, v_i_boxed_1292_);
lean_dec(v_miss_1290_);
lean_dec_ref(v_k_1289_);
lean_dec_ref(v_vals_1287_);
lean_dec_ref(v_keys_1286_);
return v_res_1293_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(lean_object* v_msg_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___x_1307_; lean_object* v___f_1308_; lean_object* v___x_5226__overap_1309_; lean_object* v___x_1310_; 
v___x_1307_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0);
v___f_1308_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1308_, 0, v___x_1307_);
v___x_5226__overap_1309_ = lean_panic_fn_borrowed(v___f_1308_, v_msg_1294_);
lean_dec_ref(v___f_1308_);
lean_inc(v___y_1305_);
lean_inc_ref(v___y_1304_);
lean_inc(v___y_1303_);
lean_inc_ref(v___y_1302_);
lean_inc(v___y_1301_);
lean_inc_ref(v___y_1300_);
lean_inc(v___y_1299_);
lean_inc_ref(v___y_1298_);
lean_inc(v___y_1297_);
lean_inc(v___y_1296_);
lean_inc(v___y_1295_);
v___x_1310_ = lean_apply_12(v___x_5226__overap_1309_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1310_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1310_);
lean_dec_ref(v___x_1310_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0___boxed(lean_object* v_msg_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v_res_1324_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v_msg_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
v_res_1324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1324_, 0, _res.v0);
}
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec(v___y_1313_);
lean_dec(v___y_1312_);
return v_res_1324_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1327_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1328_ = lean_unsigned_to_nat(2u);
v___x_1329_ = lean_unsigned_to_nat(91u);
v___x_1330_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0));
v___x_1331_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1332_ = l_mkPanicMessageWithDecl(v___x_1331_, v___x_1330_, v___x_1329_, v___x_1328_, v___x_1327_);
return v___x_1332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateSelfEqTrue(lean_object* v_c_1333_, lean_object* v_e_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_){
_start:
{
lean_object* v_h_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v_u_1370_; lean_object* v_v_1371_; lean_object* v_e_1372_; lean_object* v_h_x3f_1373_; lean_object* v___y_1374_; uint8_t v___y_1375_; 
v_u_1370_ = lean_ctor_get(v_c_1333_, 0);
v_v_1371_ = lean_ctor_get(v_c_1333_, 1);
v_e_1372_ = lean_ctor_get(v_c_1333_, 3);
lean_inc_ref(v_e_1372_);
v_h_x3f_1373_ = lean_ctor_get(v_c_1333_, 4);
lean_inc(v_h_x3f_1373_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1370_, v_a_1335_, v_a_1336_, v_a_1344_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
if (v___y_1375_ == 0)
{
uint8_t v___x_1376_; 
v___x_1376_ = lean_nat_dec_eq(v_u_1370_, v_v_1371_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; 
lean_dec(v___y_1374_);
lean_dec(v_h_x3f_1373_);
lean_dec_ref(v_e_1372_);
lean_dec_ref(v_e_1334_);
lean_dec_ref(v_c_1333_);
v___x_1377_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2, &l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2);
return l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1377_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_);
}
else
{
lean_object* v___x_1380_; lean_object* v___y_1381_; uint8_t v___y_1382_; 
v___x_1380_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1333_);
lean_dec_ref(v_c_1333_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkPropagateSelfEqTrueProof(v___y_1374_, v___x_1380_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_);
v___y_1381_ = _res.v0;
v___y_1382_ = _res.v1;
}
lean_dec_ref(v___x_1380_);
if (v___y_1382_ == 0)
{
if (lean_obj_tag(v_h_x3f_1373_) == 1)
{
lean_object* v_val_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v_val_1383_ = lean_ctor_get(v_h_x3f_1373_, 0);
lean_inc(v_val_1383_);
lean_dec_ref_known(v_h_x3f_1373_, 1);
v___x_1384_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1334_);
v___x_1385_ = l_Lean_mkApp4(v___x_1384_, v_e_1334_, v_e_1372_, v_val_1383_, v___y_1381_);
v_h_1348_ = v___x_1385_;
v___y_1349_ = v_a_1336_;
v___y_1350_ = v_a_1338_;
v___y_1351_ = v_a_1340_;
v___y_1352_ = v_a_1342_;
v___y_1353_ = v_a_1343_;
v___y_1354_ = v_a_1344_;
v___y_1355_ = v_a_1345_;
goto v___jp_1347_;
}
else
{
lean_dec(v_h_x3f_1373_);
lean_dec_ref(v_e_1372_);
v_h_1348_ = v___y_1381_;
v___y_1349_ = v_a_1336_;
v___y_1350_ = v_a_1338_;
v___y_1351_ = v_a_1340_;
v___y_1352_ = v_a_1342_;
v___y_1353_ = v_a_1343_;
v___y_1354_ = v_a_1344_;
v___y_1355_ = v_a_1345_;
goto v___jp_1347_;
}
}
else
{
uint8_t v_tag_1386_; 
lean_dec(v_h_x3f_1373_);
lean_dec_ref(v_e_1372_);
lean_dec_ref(v_e_1334_);
v_tag_1386_ = 1;
struct lean_results_1 _res = {v___y_1381_, v_tag_1386_};
return _res;
}
}
}
else
{
uint8_t v_tag_1387_; 
lean_dec(v_h_x3f_1373_);
lean_dec_ref(v_e_1372_);
lean_dec_ref(v_e_1334_);
lean_dec_ref(v_c_1333_);
v_tag_1387_ = 1;
struct lean_results_1 _res = {v___y_1374_, v_tag_1387_};
return _res;
}
v___jp_1347_:
{
lean_object* v___y_1356_; uint8_t v___y_1357_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1349_, v___y_1354_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
if (v___y_1357_ == 0)
{
lean_object* v_termMapInv_1358_; lean_object* v___x_1359_; 
v_termMapInv_1358_ = lean_ctor_get(v___y_1356_, 4);
lean_inc_ref(v_termMapInv_1358_);
lean_dec(v___y_1356_);
v___x_1359_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1358_, v_e_1334_);
lean_dec_ref(v_termMapInv_1358_);
if (lean_obj_tag(v___x_1359_) == 1)
{
lean_object* v_val_1360_; lean_object* v_fst_1361_; lean_object* v_snd_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v_val_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc(v_val_1360_);
lean_dec_ref_known(v___x_1359_, 1);
v_fst_1361_ = lean_ctor_get(v_val_1360_, 0);
lean_inc_n(v_fst_1361_, 2);
v_snd_1362_ = lean_ctor_get(v_val_1360_, 1);
lean_inc(v_snd_1362_);
lean_dec(v_val_1360_);
v___x_1363_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1364_ = l_Lean_mkApp4(v___x_1363_, v_fst_1361_, v_e_1334_, v_snd_1362_, v_h_1348_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1361_, v___x_1364_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
}
else
{
lean_dec(v___x_1359_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1334_, v_h_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
}
}
else
{
uint8_t v_tag_1369_; 
lean_dec_ref(v_h_1348_);
lean_dec_ref(v_e_1334_);
v_tag_1369_ = 1;
struct lean_results_1 _res = {v___y_1356_, v_tag_1369_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___boxed(lean_object* v_c_1388_, lean_object* v_e_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_){
_start:
{
lean_object* v_res_1402_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_propagateSelfEqTrue(v_c_1388_, v_e_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_);
v_res_1402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1402_, 0, _res.v0);
}
lean_dec(v_a_1400_);
lean_dec_ref(v_a_1399_);
lean_dec(v_a_1398_);
lean_dec_ref(v_a_1397_);
lean_dec(v_a_1396_);
lean_dec_ref(v_a_1395_);
lean_dec(v_a_1394_);
lean_dec_ref(v_a_1393_);
lean_dec(v_a_1392_);
lean_dec(v_a_1391_);
lean_dec(v_a_1390_);
return v_res_1402_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1409_ = lean_box(0);
v___x_1410_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1));
v___x_1411_ = l_Lean_mkConst(v___x_1410_, v___x_1409_);
return v___x_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateEqFalse(lean_object* v_c_1412_, lean_object* v_e_1413_, lean_object* v_u_1414_, lean_object* v_v_1415_, lean_object* v_k_x27_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_){
_start:
{
lean_object* v_h_1430_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1436_; lean_object* v___y_1437_; lean_object* v___y_1452_; uint8_t v___y_1453_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1414_, v_v_1415_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
lean_object* v___y_1454_; uint8_t v___y_1455_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1414_, v_v_1415_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___y_1456_; uint8_t v___y_1457_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1414_, v_a_1417_, v_a_1418_, v_a_1426_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
if (v___y_1457_ == 0)
{
lean_object* v___y_1458_; uint8_t v___y_1459_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1415_, v_a_1417_, v_a_1418_, v_a_1426_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
if (v___y_1459_ == 0)
{
lean_object* v___y_1460_; uint8_t v___y_1461_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkPropagateEqFalseProof(v___y_1456_, v___y_1458_, v___y_1452_, v___y_1454_, v_k_x27_1416_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_);
v___y_1460_ = _res.v0;
v___y_1461_ = _res.v1;
}
lean_dec(v___y_1452_);
if (v___y_1461_ == 0)
{
lean_object* v_h_x3f_1462_; 
v_h_x3f_1462_ = lean_ctor_get(v_c_1412_, 4);
lean_inc(v_h_x3f_1462_);
if (lean_obj_tag(v_h_x3f_1462_) == 1)
{
lean_object* v_e_1463_; lean_object* v_val_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v_e_1463_ = lean_ctor_get(v_c_1412_, 3);
lean_inc_ref(v_e_1463_);
lean_dec_ref(v_c_1412_);
v_val_1464_ = lean_ctor_get(v_h_x3f_1462_, 0);
lean_inc(v_val_1464_);
lean_dec_ref_known(v_h_x3f_1462_, 1);
v___x_1465_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1413_);
v___x_1466_ = l_Lean_mkApp4(v___x_1465_, v_e_1413_, v_e_1463_, v_val_1464_, v___y_1460_);
v_h_1430_ = v___x_1466_;
v___y_1431_ = v_a_1418_;
v___y_1432_ = v_a_1420_;
v___y_1433_ = v_a_1422_;
v___y_1434_ = v_a_1424_;
v___y_1435_ = v_a_1425_;
v___y_1436_ = v_a_1426_;
v___y_1437_ = v_a_1427_;
goto v___jp_1429_;
}
else
{
lean_dec(v_h_x3f_1462_);
lean_dec_ref(v_c_1412_);
v_h_1430_ = v___y_1460_;
v___y_1431_ = v_a_1418_;
v___y_1432_ = v_a_1420_;
v___y_1433_ = v_a_1422_;
v___y_1434_ = v_a_1424_;
v___y_1435_ = v_a_1425_;
v___y_1436_ = v_a_1426_;
v___y_1437_ = v_a_1427_;
goto v___jp_1429_;
}
}
else
{
uint8_t v_tag_1467_; 
lean_dec_ref(v_e_1413_);
lean_dec_ref(v_c_1412_);
v_tag_1467_ = 1;
struct lean_results_1 _res = {v___y_1460_, v_tag_1467_};
return _res;
}
}
else
{
uint8_t v_tag_1468_; 
lean_dec(v___y_1456_);
lean_dec(v___y_1454_);
lean_dec(v___y_1452_);
lean_dec_ref(v_e_1413_);
lean_dec_ref(v_c_1412_);
v_tag_1468_ = 1;
struct lean_results_1 _res = {v___y_1458_, v_tag_1468_};
return _res;
}
}
else
{
uint8_t v_tag_1469_; 
lean_dec(v___y_1454_);
lean_dec(v___y_1452_);
lean_dec_ref(v_e_1413_);
lean_dec_ref(v_c_1412_);
v_tag_1469_ = 1;
struct lean_results_1 _res = {v___y_1456_, v_tag_1469_};
return _res;
}
}
else
{
uint8_t v_tag_1470_; 
lean_dec(v___y_1452_);
lean_dec_ref(v_e_1413_);
lean_dec_ref(v_c_1412_);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1470_};
return _res;
}
}
else
{
uint8_t v_tag_1471_; 
lean_dec_ref(v_e_1413_);
lean_dec_ref(v_c_1412_);
v_tag_1471_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1471_};
return _res;
}
v___jp_1429_:
{
lean_object* v___y_1438_; uint8_t v___y_1439_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1431_, v___y_1436_);
v___y_1438_ = _res.v0;
v___y_1439_ = _res.v1;
}
if (v___y_1439_ == 0)
{
lean_object* v_termMapInv_1440_; lean_object* v___x_1441_; 
v_termMapInv_1440_ = lean_ctor_get(v___y_1438_, 4);
lean_inc_ref(v_termMapInv_1440_);
lean_dec(v___y_1438_);
v___x_1441_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1440_, v_e_1413_);
lean_dec_ref(v_termMapInv_1440_);
if (lean_obj_tag(v___x_1441_) == 1)
{
lean_object* v_val_1442_; lean_object* v_fst_1443_; lean_object* v_snd_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v_val_1442_ = lean_ctor_get(v___x_1441_, 0);
lean_inc(v_val_1442_);
lean_dec_ref_known(v___x_1441_, 1);
v_fst_1443_ = lean_ctor_get(v_val_1442_, 0);
lean_inc_n(v_fst_1443_, 2);
v_snd_1444_ = lean_ctor_get(v_val_1442_, 1);
lean_inc(v_snd_1444_);
lean_dec(v_val_1442_);
v___x_1445_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1446_ = l_Lean_mkApp4(v___x_1445_, v_fst_1443_, v_e_1413_, v_snd_1444_, v_h_1430_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1443_, v___x_1446_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_);
}
else
{
lean_dec(v___x_1441_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1413_, v_h_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_);
}
}
else
{
uint8_t v_tag_1451_; 
lean_dec_ref(v_h_1430_);
lean_dec_ref(v_e_1413_);
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1438_, v_tag_1451_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___boxed(lean_object** _args){
lean_object* v_c_1472_ = _args[0];
lean_object* v_e_1473_ = _args[1];
lean_object* v_u_1474_ = _args[2];
lean_object* v_v_1475_ = _args[3];
lean_object* v_k_x27_1476_ = _args[4];
lean_object* v_a_1477_ = _args[5];
lean_object* v_a_1478_ = _args[6];
lean_object* v_a_1479_ = _args[7];
lean_object* v_a_1480_ = _args[8];
lean_object* v_a_1481_ = _args[9];
lean_object* v_a_1482_ = _args[10];
lean_object* v_a_1483_ = _args[11];
lean_object* v_a_1484_ = _args[12];
lean_object* v_a_1485_ = _args[13];
lean_object* v_a_1486_ = _args[14];
lean_object* v_a_1487_ = _args[15];
lean_object* v_a_1488_ = _args[16];
_start:
{
lean_object* v_res_1489_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1472_, v_e_1473_, v_u_1474_, v_v_1475_, v_k_x27_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_);
v_res_1489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1489_, 0, _res.v0);
}
lean_dec(v_a_1487_);
lean_dec_ref(v_a_1486_);
lean_dec(v_a_1485_);
lean_dec_ref(v_a_1484_);
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
lean_dec(v_a_1481_);
lean_dec_ref(v_a_1480_);
lean_dec(v_a_1479_);
lean_dec(v_a_1478_);
lean_dec(v_a_1477_);
lean_dec_ref(v_k_x27_1476_);
lean_dec(v_v_1475_);
lean_dec(v_u_1474_);
return v_res_1489_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1(void){
_start:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1491_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1492_ = lean_unsigned_to_nat(2u);
v___x_1493_ = lean_unsigned_to_nat(117u);
v___x_1494_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0));
v___x_1495_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1496_ = l_mkPanicMessageWithDecl(v___x_1495_, v___x_1494_, v___x_1493_, v___x_1492_, v___x_1491_);
return v___x_1496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_propagateSelfEqFalse(lean_object* v_c_1497_, lean_object* v_e_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_){
_start:
{
lean_object* v_h_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v_u_1534_; lean_object* v_v_1535_; lean_object* v_e_1536_; lean_object* v_h_x3f_1537_; lean_object* v___y_1538_; uint8_t v___y_1539_; 
v_u_1534_ = lean_ctor_get(v_c_1497_, 0);
v_v_1535_ = lean_ctor_get(v_c_1497_, 1);
v_e_1536_ = lean_ctor_get(v_c_1497_, 3);
lean_inc_ref(v_e_1536_);
v_h_x3f_1537_ = lean_ctor_get(v_c_1497_, 4);
lean_inc(v_h_x3f_1537_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1534_, v_a_1499_, v_a_1500_, v_a_1508_);
v___y_1538_ = _res.v0;
v___y_1539_ = _res.v1;
}
if (v___y_1539_ == 0)
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_nat_dec_eq(v_u_1534_, v_v_1535_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; 
lean_dec(v___y_1538_);
lean_dec(v_h_x3f_1537_);
lean_dec_ref(v_e_1536_);
lean_dec_ref(v_e_1498_);
lean_dec_ref(v_c_1497_);
v___x_1541_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1, &l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1);
return l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1541_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_);
}
else
{
lean_object* v___x_1544_; lean_object* v___y_1545_; uint8_t v___y_1546_; 
v___x_1544_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1497_);
lean_dec_ref(v_c_1497_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkPropagateSelfEqFalseProof(v___y_1538_, v___x_1544_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_);
v___y_1545_ = _res.v0;
v___y_1546_ = _res.v1;
}
lean_dec_ref(v___x_1544_);
if (v___y_1546_ == 0)
{
if (lean_obj_tag(v_h_x3f_1537_) == 1)
{
lean_object* v_val_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v_val_1547_ = lean_ctor_get(v_h_x3f_1537_, 0);
lean_inc(v_val_1547_);
lean_dec_ref_known(v_h_x3f_1537_, 1);
v___x_1548_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1498_);
v___x_1549_ = l_Lean_mkApp4(v___x_1548_, v_e_1498_, v_e_1536_, v_val_1547_, v___y_1545_);
v_h_1512_ = v___x_1549_;
v___y_1513_ = v_a_1500_;
v___y_1514_ = v_a_1502_;
v___y_1515_ = v_a_1504_;
v___y_1516_ = v_a_1506_;
v___y_1517_ = v_a_1507_;
v___y_1518_ = v_a_1508_;
v___y_1519_ = v_a_1509_;
goto v___jp_1511_;
}
else
{
lean_dec(v_h_x3f_1537_);
lean_dec_ref(v_e_1536_);
v_h_1512_ = v___y_1545_;
v___y_1513_ = v_a_1500_;
v___y_1514_ = v_a_1502_;
v___y_1515_ = v_a_1504_;
v___y_1516_ = v_a_1506_;
v___y_1517_ = v_a_1507_;
v___y_1518_ = v_a_1508_;
v___y_1519_ = v_a_1509_;
goto v___jp_1511_;
}
}
else
{
uint8_t v_tag_1550_; 
lean_dec(v_h_x3f_1537_);
lean_dec_ref(v_e_1536_);
lean_dec_ref(v_e_1498_);
v_tag_1550_ = 1;
struct lean_results_1 _res = {v___y_1545_, v_tag_1550_};
return _res;
}
}
}
else
{
uint8_t v_tag_1551_; 
lean_dec(v_h_x3f_1537_);
lean_dec_ref(v_e_1536_);
lean_dec_ref(v_e_1498_);
lean_dec_ref(v_c_1497_);
v_tag_1551_ = 1;
struct lean_results_1 _res = {v___y_1538_, v_tag_1551_};
return _res;
}
v___jp_1511_:
{
lean_object* v___y_1520_; uint8_t v___y_1521_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1513_, v___y_1518_);
v___y_1520_ = _res.v0;
v___y_1521_ = _res.v1;
}
if (v___y_1521_ == 0)
{
lean_object* v_termMapInv_1522_; lean_object* v___x_1523_; 
v_termMapInv_1522_ = lean_ctor_get(v___y_1520_, 4);
lean_inc_ref(v_termMapInv_1522_);
lean_dec(v___y_1520_);
v___x_1523_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1522_, v_e_1498_);
lean_dec_ref(v_termMapInv_1522_);
if (lean_obj_tag(v___x_1523_) == 1)
{
lean_object* v_val_1524_; lean_object* v_fst_1525_; lean_object* v_snd_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v_val_1524_ = lean_ctor_get(v___x_1523_, 0);
lean_inc(v_val_1524_);
lean_dec_ref_known(v___x_1523_, 1);
v_fst_1525_ = lean_ctor_get(v_val_1524_, 0);
lean_inc_n(v_fst_1525_, 2);
v_snd_1526_ = lean_ctor_get(v_val_1524_, 1);
lean_inc(v_snd_1526_);
lean_dec(v_val_1524_);
v___x_1527_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1528_ = l_Lean_mkApp4(v___x_1527_, v_fst_1525_, v_e_1498_, v_snd_1526_, v_h_1512_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1525_, v___x_1528_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
}
else
{
lean_dec(v___x_1523_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1498_, v_h_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
}
}
else
{
uint8_t v_tag_1533_; 
lean_dec_ref(v_h_1512_);
lean_dec_ref(v_e_1498_);
v_tag_1533_ = 1;
struct lean_results_1 _res = {v___y_1520_, v_tag_1533_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___boxed(lean_object* v_c_1552_, lean_object* v_e_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_){
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_propagateSelfEqFalse(v_c_1552_, v_e_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_, v_a_1560_, v_a_1561_, v_a_1562_, v_a_1563_, v_a_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec(v_a_1564_);
lean_dec_ref(v_a_1563_);
lean_dec(v_a_1562_);
lean_dec_ref(v_a_1561_);
lean_dec(v_a_1560_);
lean_dec_ref(v_a_1559_);
lean_dec(v_a_1558_);
lean_dec_ref(v_a_1557_);
lean_dec(v_a_1556_);
lean_dec(v_a_1555_);
lean_dec(v_a_1554_);
return v_res_1566_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(lean_object* v_e_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v___y_1571_; uint8_t v___y_1572_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_1568_, v_a_1569_);
v___y_1571_ = _res.v0;
v___y_1572_ = _res.v1;
}
if (v___y_1572_ == 0)
{
lean_object* v_termMapInv_1573_; lean_object* v___x_1574_; uint8_t v_tag_1575_; 
v_termMapInv_1573_ = lean_ctor_get(v___y_1571_, 4);
lean_inc_ref(v_termMapInv_1573_);
lean_dec(v___y_1571_);
v___x_1574_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1573_, v_e_1567_);
lean_dec_ref(v_termMapInv_1573_);
v_tag_1575_ = 0;
struct lean_results_1 _res = {v___x_1574_, v_tag_1575_};
return _res;
}
else
{
uint8_t v_tag_1576_; 
v_tag_1576_ = 1;
struct lean_results_1 _res = {v___y_1571_, v_tag_1576_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg___boxed(lean_object* v_e_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_){
_start:
{
lean_object* v_res_1581_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1577_, v_a_1578_, v_a_1579_);
v_res_1581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1581_, 0, _res.v0);
}
lean_dec_ref(v_a_1579_);
lean_dec(v_a_1578_);
lean_dec_ref(v_e_1577_);
return v_res_1581_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(lean_object* v_e_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1582_, v_a_1583_, v_a_1591_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___boxed(lean_object* v_e_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_){
_start:
{
lean_object* v_res_1608_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(v_e_1596_, v_a_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_);
v_res_1608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1608_, 0, _res.v0);
}
lean_dec(v_a_1606_);
lean_dec_ref(v_a_1605_);
lean_dec(v_a_1604_);
lean_dec_ref(v_a_1603_);
lean_dec(v_a_1602_);
lean_dec_ref(v_a_1601_);
lean_dec(v_a_1600_);
lean_dec_ref(v_a_1599_);
lean_dec(v_a_1598_);
lean_dec(v_a_1597_);
lean_dec_ref(v_e_1596_);
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___lam__0(lean_object* v_s_1609_){
_start:
{
lean_object* v_id_1610_; lean_object* v_nodes_1611_; lean_object* v_nodeMap_1612_; lean_object* v_cnstrs_1613_; lean_object* v_cnstrsOf_1614_; lean_object* v_cnstrPeers_1615_; lean_object* v_zero_x3f_1616_; lean_object* v_fixed_1617_; lean_object* v_sources_1618_; lean_object* v_targets_1619_; lean_object* v_proofs_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1628_; 
v_id_1610_ = lean_ctor_get(v_s_1609_, 0);
v_nodes_1611_ = lean_ctor_get(v_s_1609_, 1);
v_nodeMap_1612_ = lean_ctor_get(v_s_1609_, 2);
v_cnstrs_1613_ = lean_ctor_get(v_s_1609_, 3);
v_cnstrsOf_1614_ = lean_ctor_get(v_s_1609_, 4);
v_cnstrPeers_1615_ = lean_ctor_get(v_s_1609_, 5);
v_zero_x3f_1616_ = lean_ctor_get(v_s_1609_, 6);
v_fixed_1617_ = lean_ctor_get(v_s_1609_, 7);
v_sources_1618_ = lean_ctor_get(v_s_1609_, 8);
v_targets_1619_ = lean_ctor_get(v_s_1609_, 9);
v_proofs_1620_ = lean_ctor_get(v_s_1609_, 10);
v_isSharedCheck_1628_ = !lean_is_exclusive(v_s_1609_);
if (v_isSharedCheck_1628_ == 0)
{
lean_object* v_unused_1629_; 
v_unused_1629_ = lean_ctor_get(v_s_1609_, 11);
lean_dec(v_unused_1629_);
v___x_1622_ = v_s_1609_;
v_isShared_1623_ = v_isSharedCheck_1628_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_proofs_1620_);
lean_inc(v_targets_1619_);
lean_inc(v_sources_1618_);
lean_inc(v_fixed_1617_);
lean_inc(v_zero_x3f_1616_);
lean_inc(v_cnstrPeers_1615_);
lean_inc(v_cnstrsOf_1614_);
lean_inc(v_cnstrs_1613_);
lean_inc(v_nodeMap_1612_);
lean_inc(v_nodes_1611_);
lean_inc(v_id_1610_);
lean_dec(v_s_1609_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1628_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1624_; lean_object* v___x_1626_; 
v___x_1624_ = lean_box(0);
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 11, v___x_1624_);
v___x_1626_ = v___x_1622_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_id_1610_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_nodes_1611_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_nodeMap_1612_);
lean_ctor_set(v_reuseFailAlloc_1627_, 3, v_cnstrs_1613_);
lean_ctor_set(v_reuseFailAlloc_1627_, 4, v_cnstrsOf_1614_);
lean_ctor_set(v_reuseFailAlloc_1627_, 5, v_cnstrPeers_1615_);
lean_ctor_set(v_reuseFailAlloc_1627_, 6, v_zero_x3f_1616_);
lean_ctor_set(v_reuseFailAlloc_1627_, 7, v_fixed_1617_);
lean_ctor_set(v_reuseFailAlloc_1627_, 8, v_sources_1618_);
lean_ctor_set(v_reuseFailAlloc_1627_, 9, v_targets_1619_);
lean_ctor_set(v_reuseFailAlloc_1627_, 10, v_proofs_1620_);
lean_ctor_set(v_reuseFailAlloc_1627_, 11, v___x_1624_);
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
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1636_ = lean_box(0);
v___x_1637_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1));
v___x_1638_ = l_Lean_mkConst(v___x_1637_, v___x_1636_);
return v___x_1638_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(lean_object* v_as_x27_1639_, lean_object* v_b_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_){
_start:
{
if (!lean_is_scalar(v_as_x27_1639_))
{
lean_object* v_head_1654_; lean_object* v_tail_1655_; lean_object* v___x_1656_; 
v_head_1654_ = lean_ctor_get(v_as_x27_1639_, 0);
v_tail_1655_ = lean_ctor_get(v_as_x27_1639_, 1);
v___x_1656_ = lean_box(0);
switch(lean_obj_tag(v_head_1654_))
{
case 0:
{
lean_object* v_c_1657_; lean_object* v_e_1658_; lean_object* v_u_1659_; lean_object* v_v_1660_; lean_object* v_k_x27_1661_; lean_object* v___y_1662_; uint8_t v___y_1663_; 
v_c_1657_ = lean_ctor_get(v_head_1654_, 0);
v_e_1658_ = lean_ctor_get(v_head_1654_, 1);
v_u_1659_ = lean_ctor_get(v_head_1654_, 2);
v_v_1660_ = lean_ctor_get(v_head_1654_, 3);
v_k_x27_1661_ = lean_ctor_get(v_head_1654_, 4);
lean_inc_ref(v_e_1658_);
lean_inc_ref(v_c_1657_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1657_, v_e_1658_, v_u_1659_, v_v_1660_, v_k_x27_1661_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
v___y_1662_ = _res.v0;
v___y_1663_ = _res.v1;
}
if (v___y_1663_ == 0)
{
lean_dec(v___y_1662_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1662_, v___y_1663_};
return _res;
}
}
case 1:
{
lean_object* v_c_1666_; lean_object* v_e_1667_; lean_object* v_u_1668_; lean_object* v_v_1669_; lean_object* v_k_x27_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; 
v_c_1666_ = lean_ctor_get(v_head_1654_, 0);
v_e_1667_ = lean_ctor_get(v_head_1654_, 1);
v_u_1668_ = lean_ctor_get(v_head_1654_, 2);
v_v_1669_ = lean_ctor_get(v_head_1654_, 3);
v_k_x27_1670_ = lean_ctor_get(v_head_1654_, 4);
lean_inc_ref(v_e_1667_);
lean_inc_ref(v_c_1666_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1666_, v_e_1667_, v_u_1668_, v_v_1669_, v_k_x27_1670_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
if (v___y_1672_ == 0)
{
lean_dec(v___y_1671_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1671_, v___y_1672_};
return _res;
}
}
case 2:
{
lean_object* v_u_1675_; lean_object* v_v_1676_; lean_object* v___y_1677_; uint8_t v___y_1678_; 
v_u_1675_ = lean_ctor_get(v_head_1654_, 0);
v_v_1676_ = lean_ctor_get(v_head_1654_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1675_, v___y_1641_, v___y_1642_, v___y_1650_);
v___y_1677_ = _res.v0;
v___y_1678_ = _res.v1;
}
if (v___y_1678_ == 0)
{
lean_object* v___y_1679_; uint8_t v___y_1680_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1676_, v___y_1641_, v___y_1642_, v___y_1650_);
v___y_1679_ = _res.v0;
v___y_1680_ = _res.v1;
}
if (v___y_1680_ == 0)
{
lean_object* v___y_1682_; lean_object* v___y_1683_; lean_object* v___y_1684_; lean_object* v___y_1685_; lean_object* v___y_1686_; lean_object* v___y_1687_; lean_object* v___y_1688_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1751_; uint8_t v___y_1752_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v___y_1677_, v___y_1642_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
uint8_t v___x_1753_; 
v___x_1753_ = lean_unbox(v___y_1751_);
lean_dec(v___y_1751_);
if (v___x_1753_ == 0)
{
v___y_1682_ = v___y_1641_;
v___y_1683_ = v___y_1642_;
v___y_1684_ = v___y_1643_;
v___y_1685_ = v___y_1644_;
v___y_1686_ = v___y_1645_;
v___y_1687_ = v___y_1646_;
v___y_1688_ = v___y_1647_;
v___y_1689_ = v___y_1648_;
v___y_1690_ = v___y_1649_;
v___y_1691_ = v___y_1650_;
v___y_1692_ = v___y_1651_;
goto v___jp_1681_;
}
else
{
lean_object* v___y_1754_; uint8_t v___y_1755_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v___y_1679_, v___y_1642_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
if (v___y_1755_ == 0)
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_unbox(v___y_1754_);
lean_dec(v___y_1754_);
if (v___x_1756_ == 0)
{
v___y_1682_ = v___y_1641_;
v___y_1683_ = v___y_1642_;
v___y_1684_ = v___y_1643_;
v___y_1685_ = v___y_1644_;
v___y_1686_ = v___y_1645_;
v___y_1687_ = v___y_1646_;
v___y_1688_ = v___y_1647_;
v___y_1689_ = v___y_1648_;
v___y_1690_ = v___y_1649_;
v___y_1691_ = v___y_1650_;
v___y_1692_ = v___y_1651_;
goto v___jp_1681_;
}
else
{
lean_object* v___y_1757_; uint8_t v___y_1758_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___y_1677_, v___y_1679_, v___y_1642_);
v___y_1757_ = _res.v0;
v___y_1758_ = _res.v1;
}
if (v___y_1758_ == 0)
{
uint8_t v___x_1759_; 
v___x_1759_ = lean_unbox(v___y_1757_);
if (v___x_1759_ == 0)
{
lean_object* v___y_1760_; uint8_t v___y_1761_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1675_, v_v_1676_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
v___y_1760_ = _res.v0;
v___y_1761_ = _res.v1;
}
if (v___y_1761_ == 0)
{
lean_object* v___y_1762_; uint8_t v___y_1763_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1676_, v_u_1675_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
v___y_1762_ = _res.v0;
v___y_1763_ = _res.v1;
}
if (v___y_1763_ == 0)
{
lean_object* v___y_1764_; uint8_t v___y_1765_; 
lean_inc(v___y_1679_);
lean_inc(v___y_1677_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v___y_1677_, v___y_1679_, v___y_1760_, v___y_1762_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
v___y_1764_ = _res.v0;
v___y_1765_ = _res.v1;
}
if (v___y_1765_ == 0)
{
uint8_t v___x_1766_; lean_object* v___y_1767_; uint8_t v___y_1768_; 
v___x_1766_ = lean_unbox(v___y_1757_);
lean_dec(v___y_1757_);
lean_inc(v___y_1679_);
lean_inc(v___y_1677_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqCore___redArg(v___y_1677_, v___y_1679_, v___y_1764_, v___x_1766_, v___y_1642_, v___y_1644_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
v___y_1767_ = _res.v0;
v___y_1768_ = _res.v1;
}
if (v___y_1768_ == 0)
{
lean_dec(v___y_1767_);
v___y_1682_ = v___y_1641_;
v___y_1683_ = v___y_1642_;
v___y_1684_ = v___y_1643_;
v___y_1685_ = v___y_1644_;
v___y_1686_ = v___y_1645_;
v___y_1687_ = v___y_1646_;
v___y_1688_ = v___y_1647_;
v___y_1689_ = v___y_1648_;
v___y_1690_ = v___y_1649_;
v___y_1691_ = v___y_1650_;
v___y_1692_ = v___y_1651_;
goto v___jp_1681_;
}
else
{
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
struct lean_results_1 _res = {v___y_1767_, v___y_1768_};
return _res;
}
}
else
{
uint8_t v_tag_1769_; 
lean_dec(v___y_1757_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1769_ = 1;
struct lean_results_1 _res = {v___y_1764_, v_tag_1769_};
return _res;
}
}
else
{
uint8_t v_tag_1770_; 
lean_dec(v___y_1760_);
lean_dec(v___y_1757_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1770_ = 1;
struct lean_results_1 _res = {v___y_1762_, v_tag_1770_};
return _res;
}
}
else
{
uint8_t v_tag_1771_; 
lean_dec(v___y_1757_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1771_ = 1;
struct lean_results_1 _res = {v___y_1760_, v_tag_1771_};
return _res;
}
}
else
{
lean_dec(v___y_1757_);
v___y_1682_ = v___y_1641_;
v___y_1683_ = v___y_1642_;
v___y_1684_ = v___y_1643_;
v___y_1685_ = v___y_1644_;
v___y_1686_ = v___y_1645_;
v___y_1687_ = v___y_1646_;
v___y_1688_ = v___y_1647_;
v___y_1689_ = v___y_1648_;
v___y_1690_ = v___y_1649_;
v___y_1691_ = v___y_1650_;
v___y_1692_ = v___y_1651_;
goto v___jp_1681_;
}
}
else
{
uint8_t v_tag_1772_; 
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1772_ = 1;
struct lean_results_1 _res = {v___y_1757_, v_tag_1772_};
return _res;
}
}
}
else
{
uint8_t v_tag_1773_; 
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1773_ = 1;
struct lean_results_1 _res = {v___y_1754_, v_tag_1773_};
return _res;
}
}
}
else
{
uint8_t v_tag_1774_; 
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1774_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1774_};
return _res;
}
v___jp_1681_:
{
lean_object* v___y_1693_; uint8_t v___y_1694_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v___y_1677_, v___y_1683_, v___y_1691_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
if (lean_obj_tag(v___y_1693_) == 1)
{
lean_object* v_val_1695_; lean_object* v_fst_1696_; lean_object* v_snd_1697_; lean_object* v___y_1698_; uint8_t v___y_1699_; 
v_val_1695_ = lean_ctor_get(v___y_1693_, 0);
lean_inc(v_val_1695_);
lean_dec_ref_known(v___y_1693_, 1);
v_fst_1696_ = lean_ctor_get(v_val_1695_, 0);
lean_inc(v_fst_1696_);
v_snd_1697_ = lean_ctor_get(v_val_1695_, 1);
lean_inc(v_snd_1697_);
lean_dec(v_val_1695_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v___y_1679_, v___y_1683_, v___y_1691_);
v___y_1698_ = _res.v0;
v___y_1699_ = _res.v1;
}
if (v___y_1699_ == 0)
{
if (lean_obj_tag(v___y_1698_) == 1)
{
lean_object* v_val_1700_; lean_object* v_fst_1701_; lean_object* v_snd_1702_; lean_object* v___y_1703_; uint8_t v___y_1704_; 
v_val_1700_ = lean_ctor_get(v___y_1698_, 0);
lean_inc(v_val_1700_);
lean_dec_ref_known(v___y_1698_, 1);
v_fst_1701_ = lean_ctor_get(v_val_1700_, 0);
lean_inc(v_fst_1701_);
v_snd_1702_ = lean_ctor_get(v_val_1700_, 1);
lean_inc(v_snd_1702_);
lean_dec(v_val_1700_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1696_, v___y_1683_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
if (v___y_1704_ == 0)
{
uint8_t v___x_1705_; 
v___x_1705_ = lean_unbox(v___y_1703_);
lean_dec(v___y_1703_);
if (v___x_1705_ == 0)
{
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
else
{
lean_object* v___y_1708_; uint8_t v___y_1709_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1701_, v___y_1683_);
v___y_1708_ = _res.v0;
v___y_1709_ = _res.v1;
}
if (v___y_1709_ == 0)
{
uint8_t v___x_1710_; 
v___x_1710_ = lean_unbox(v___y_1708_);
lean_dec(v___y_1708_);
if (v___x_1710_ == 0)
{
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
else
{
lean_object* v___y_1713_; uint8_t v___y_1714_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_fst_1696_, v_fst_1701_, v___y_1683_);
v___y_1713_ = _res.v0;
v___y_1714_ = _res.v1;
}
if (v___y_1714_ == 0)
{
uint8_t v___x_1715_; 
v___x_1715_ = lean_unbox(v___y_1713_);
if (v___x_1715_ == 0)
{
lean_object* v___y_1716_; uint8_t v___y_1717_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1675_, v_v_1676_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
v___y_1716_ = _res.v0;
v___y_1717_ = _res.v1;
}
if (v___y_1717_ == 0)
{
lean_object* v___y_1718_; uint8_t v___y_1719_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1676_, v_u_1675_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
v___y_1718_ = _res.v0;
v___y_1719_ = _res.v1;
}
if (v___y_1719_ == 0)
{
lean_object* v___y_1720_; uint8_t v___y_1721_; 
lean_inc(v___y_1679_);
lean_inc(v___y_1677_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v___y_1677_, v___y_1679_, v___y_1716_, v___y_1718_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
v___y_1720_ = _res.v0;
v___y_1721_ = _res.v1;
}
if (v___y_1721_ == 0)
{
lean_object* v___x_1722_; 
lean_inc(v___y_1677_);
v___x_1722_ = lean_infer_type(v___y_1677_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_a_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; 
v_a_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1724_ = l_Lean_Int_mkType;
v___x_1725_ = lean_expr_eqv(v_a_1723_, v___x_1724_);
lean_dec(v_a_1723_);
if (v___x_1725_ == 0)
{
lean_dec(v___y_1720_);
lean_dec(v___y_1713_);
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
else
{
lean_object* v___x_1728_; lean_object* v___x_1729_; uint8_t v___x_1730_; lean_object* v___y_1731_; uint8_t v___y_1732_; 
v___x_1728_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2);
lean_inc(v_fst_1701_);
lean_inc(v_fst_1696_);
v___x_1729_ = l_Lean_mkApp7(v___x_1728_, v_fst_1696_, v_fst_1701_, v___y_1677_, v___y_1679_, v_snd_1697_, v_snd_1702_, v___y_1720_);
v___x_1730_ = lean_unbox(v___y_1713_);
lean_dec(v___y_1713_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqCore___redArg(v_fst_1696_, v_fst_1701_, v___x_1729_, v___x_1730_, v___y_1683_, v___y_1685_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_);
v___y_1731_ = _res.v0;
v___y_1732_ = _res.v1;
}
if (v___y_1732_ == 0)
{
lean_dec(v___y_1731_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1731_, v___y_1732_};
return _res;
}
}
}
else
{
lean_object* v_a_1735_; uint8_t v_tag_1736_; 
lean_dec(v___y_1720_);
lean_dec(v___y_1713_);
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_a_1735_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1735_);
lean_dec_ref_known(v___x_1722_, 1);
v_tag_1736_ = 1;
struct lean_results_1 _res = {v_a_1735_, v_tag_1736_};
return _res;
}
}
else
{
uint8_t v_tag_1737_; 
lean_dec(v___y_1713_);
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1737_ = 1;
struct lean_results_1 _res = {v___y_1720_, v_tag_1737_};
return _res;
}
}
else
{
uint8_t v_tag_1738_; 
lean_dec(v___y_1716_);
lean_dec(v___y_1713_);
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1738_ = 1;
struct lean_results_1 _res = {v___y_1718_, v_tag_1738_};
return _res;
}
}
else
{
uint8_t v_tag_1739_; 
lean_dec(v___y_1713_);
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1739_ = 1;
struct lean_results_1 _res = {v___y_1716_, v_tag_1739_};
return _res;
}
}
else
{
lean_dec(v___y_1713_);
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
}
else
{
uint8_t v_tag_1742_; 
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1742_ = 1;
struct lean_results_1 _res = {v___y_1713_, v_tag_1742_};
return _res;
}
}
}
else
{
uint8_t v_tag_1743_; 
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1743_ = 1;
struct lean_results_1 _res = {v___y_1708_, v_tag_1743_};
return _res;
}
}
}
else
{
uint8_t v_tag_1744_; 
lean_dec(v_snd_1702_);
lean_dec(v_fst_1701_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1744_ = 1;
struct lean_results_1 _res = {v___y_1703_, v_tag_1744_};
return _res;
}
}
else
{
lean_dec(v___y_1698_);
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
}
else
{
uint8_t v_tag_1747_; 
lean_dec(v_snd_1697_);
lean_dec(v_fst_1696_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1747_ = 1;
struct lean_results_1 _res = {v___y_1698_, v_tag_1747_};
return _res;
}
}
else
{
lean_dec(v___y_1693_);
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_as_x27_1639_ = v_tail_1655_;
v_b_1640_ = v___x_1656_;
goto _start;
}
}
else
{
uint8_t v_tag_1750_; 
lean_dec(v___y_1679_);
lean_dec(v___y_1677_);
v_tag_1750_ = 1;
struct lean_results_1 _res = {v___y_1693_, v_tag_1750_};
return _res;
}
}
}
else
{
uint8_t v_tag_1775_; 
lean_dec(v___y_1677_);
v_tag_1775_ = 1;
struct lean_results_1 _res = {v___y_1679_, v_tag_1775_};
return _res;
}
}
else
{
uint8_t v_tag_1776_; 
v_tag_1776_ = 1;
struct lean_results_1 _res = {v___y_1677_, v_tag_1776_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_1653_; 
v_tag_1653_ = 0;
struct lean_results_1 _res = {v_b_1640_, v_tag_1653_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___boxed(lean_object* v_as_x27_1777_, lean_object* v_b_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_){
_start:
{
lean_object* v_res_1791_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_1777_, v_b_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_);
v_res_1791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1791_, 0, _res.v0);
}
lean_dec(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
lean_dec(v___y_1785_);
lean_dec_ref(v___y_1784_);
lean_dec(v___y_1783_);
lean_dec_ref(v___y_1782_);
lean_dec(v___y_1781_);
lean_dec(v___y_1780_);
lean_dec(v___y_1779_);
lean_dec(v_as_x27_1777_);
return v_res_1791_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_){
_start:
{
lean_object* v___f_1805_; lean_object* v___y_1806_; uint8_t v___y_1807_; 
v___f_1805_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_1793_, v_a_1794_, v_a_1802_);
v___y_1806_ = _res.v0;
v___y_1807_ = _res.v1;
}
if (v___y_1807_ == 0)
{
lean_object* v_propagate_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
v_propagate_1808_ = lean_ctor_get(v___y_1806_, 11);
lean_inc(v_propagate_1808_);
lean_dec(v___y_1806_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1805_, v_a_1793_, v_a_1794_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
lean_object* v___x_1811_; lean_object* v___y_1812_; uint8_t v___y_1813_; 
lean_dec(v___y_1809_);
v___x_1811_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_propagate_1808_, v___x_1811_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_);
v___y_1812_ = _res.v0;
v___y_1813_ = _res.v1;
}
lean_dec(v_propagate_1808_);
if (v___y_1813_ == 0)
{
uint8_t v_tag_1814_; 
lean_dec(v___y_1812_);
v_tag_1814_ = 0;
struct lean_results_1 _res = {v___x_1811_, v_tag_1814_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1812_, v___y_1813_};
return _res;
}
}
else
{
lean_dec(v_propagate_1808_);
struct lean_results_1 _res = {v___y_1809_, v___y_1810_};
return _res;
}
}
else
{
uint8_t v_tag_1815_; 
v_tag_1815_ = 1;
struct lean_results_1 _res = {v___y_1806_, v_tag_1815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___boxed(lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_){
_start:
{
lean_object* v_res_1828_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_);
v_res_1828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1828_, 0, _res.v0);
}
lean_dec(v_a_1826_);
lean_dec_ref(v_a_1825_);
lean_dec(v_a_1824_);
lean_dec_ref(v_a_1823_);
lean_dec(v_a_1822_);
lean_dec_ref(v_a_1821_);
lean_dec(v_a_1820_);
lean_dec_ref(v_a_1819_);
lean_dec(v_a_1818_);
lean_dec(v_a_1817_);
lean_dec(v_a_1816_);
return v_res_1828_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(lean_object* v_as_1829_, lean_object* v_as_x27_1830_, lean_object* v_b_1831_, lean_object* v_a_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_1830_, v_b_1831_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___boxed(lean_object* v_as_1847_, lean_object* v_as_x27_1848_, lean_object* v_b_1849_, lean_object* v_a_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_){
_start:
{
lean_object* v_res_1863_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(v_as_1847_, v_as_x27_1848_, v_b_1849_, v_a_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_);
v_res_1863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1863_, 0, _res.v0);
}
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1859_);
lean_dec_ref(v___y_1858_);
lean_dec(v___y_1857_);
lean_dec_ref(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec(v___y_1853_);
lean_dec(v___y_1852_);
lean_dec(v___y_1851_);
lean_dec(v_as_x27_1848_);
lean_dec(v_as_1847_);
return v_res_1863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(lean_object* v_e_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
lean_object* v___y_1872_; uint8_t v___y_1873_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_1865_, v_a_1869_);
v___y_1872_ = _res.v0;
v___y_1873_ = _res.v1;
}
if (v___y_1873_ == 0)
{
lean_object* v_termMapInv_1874_; lean_object* v___x_1875_; 
v_termMapInv_1874_ = lean_ctor_get(v___y_1872_, 4);
lean_inc_ref(v_termMapInv_1874_);
lean_dec(v___y_1872_);
v___x_1875_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1874_, v_e_1864_);
lean_dec_ref(v_termMapInv_1874_);
if (lean_obj_tag(v___x_1875_) == 1)
{
lean_object* v_val_1876_; lean_object* v_fst_1877_; lean_object* v___y_1878_; uint8_t v___y_1879_; 
lean_dec_ref(v_e_1864_);
v_val_1876_ = lean_ctor_get(v___x_1875_, 0);
lean_inc(v_val_1876_);
lean_dec_ref_known(v___x_1875_, 1);
v_fst_1877_ = lean_ctor_get(v_val_1876_, 0);
lean_inc(v_fst_1877_);
lean_dec(v_val_1876_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1877_, v_a_1865_);
v___y_1878_ = _res.v0;
v___y_1879_ = _res.v1;
}
if (v___y_1879_ == 0)
{
uint8_t v___x_1880_; 
v___x_1880_ = lean_unbox(v___y_1878_);
if (v___x_1880_ == 0)
{
lean_dec(v_fst_1877_);
struct lean_results_1 _res = {v___y_1878_, v___y_1879_};
return _res;
}
else
{
lean_dec(v___y_1878_);
return l_Lean_Meta_Grind_isEqTrue___redArg(v_fst_1877_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
}
}
else
{
lean_dec(v_fst_1877_);
struct lean_results_1 _res = {v___y_1878_, v___y_1879_};
return _res;
}
}
else
{
lean_object* v___y_1883_; uint8_t v___y_1884_; 
lean_dec(v___x_1875_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_1864_, v_a_1865_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
uint8_t v___x_1885_; 
v___x_1885_ = lean_unbox(v___y_1883_);
if (v___x_1885_ == 0)
{
lean_dec_ref(v_e_1864_);
struct lean_results_1 _res = {v___y_1883_, v___y_1884_};
return _res;
}
else
{
lean_dec(v___y_1883_);
return l_Lean_Meta_Grind_isEqTrue___redArg(v_e_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
}
}
else
{
lean_dec_ref(v_e_1864_);
struct lean_results_1 _res = {v___y_1883_, v___y_1884_};
return _res;
}
}
}
else
{
uint8_t v_tag_1888_; 
lean_dec_ref(v_e_1864_);
v_tag_1888_ = 1;
struct lean_results_1 _res = {v___y_1872_, v_tag_1888_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg___boxed(lean_object* v_e_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_){
_start:
{
lean_object* v_res_1897_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_);
v_res_1897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1897_, 0, _res.v0);
}
lean_dec(v_a_1895_);
lean_dec_ref(v_a_1894_);
lean_dec(v_a_1893_);
lean_dec_ref(v_a_1892_);
lean_dec_ref(v_a_1891_);
lean_dec(v_a_1890_);
return v_res_1897_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(lean_object* v_e_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_1898_, v_a_1900_, v_a_1904_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___boxed(lean_object* v_e_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_){
_start:
{
lean_object* v_res_1926_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(v_e_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_, v_a_1924_);
v_res_1926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1926_, 0, _res.v0);
}
lean_dec(v_a_1924_);
lean_dec_ref(v_a_1923_);
lean_dec(v_a_1922_);
lean_dec_ref(v_a_1921_);
lean_dec(v_a_1920_);
lean_dec_ref(v_a_1919_);
lean_dec(v_a_1918_);
lean_dec_ref(v_a_1917_);
lean_dec(v_a_1916_);
lean_dec(v_a_1915_);
lean_dec(v_a_1914_);
return v_res_1926_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2(void){
_start:
{
lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___x_1933_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_1934_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_1935_ = l_Lean_Name_append(v___x_1934_, v___x_1933_);
return v___x_1935_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4(void){
_start:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
v___x_1937_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__3));
v___x_1938_ = l_Lean_stringToMessageData(v___x_1937_);
return v___x_1938_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(lean_object* v_u_1940_, lean_object* v_v_1941_, lean_object* v_k_1942_, lean_object* v_c_1943_, lean_object* v_e_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_){
_start:
{
lean_object* v___y_1957_; uint8_t v___y_1958_; 
lean_inc_ref(v_e_1944_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_1944_, v_a_1946_, v_a_1950_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_);
v___y_1957_ = _res.v0;
v___y_1958_ = _res.v1;
}
if (v___y_1958_ == 0)
{
uint8_t v___x_1959_; 
v___x_1959_ = lean_unbox(v___y_1957_);
lean_dec(v___y_1957_);
if (v___x_1959_ == 0)
{
lean_object* v_toCold_1960_; lean_object* v_options_1961_; lean_object* v_inheritedTraceOptions_1962_; uint8_t v_hasTrace_1963_; lean_object* v___x_1964_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___y_1972_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v___y_1975_; lean_object* v___y_1976_; 
v_toCold_1960_ = lean_ctor_get(v_a_1954_, 0);
v_options_1961_ = lean_ctor_get(v_toCold_1960_, 2);
v_inheritedTraceOptions_1962_ = lean_ctor_get(v_toCold_1960_, 11);
v_hasTrace_1963_ = lean_ctor_get_uint8(v_options_1961_, sizeof(void*)*1);
v___x_1964_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1943_);
if (v_hasTrace_1963_ == 0)
{
v___y_1966_ = v_a_1945_;
v___y_1967_ = v_a_1946_;
v___y_1968_ = v_a_1947_;
v___y_1969_ = v_a_1948_;
v___y_1970_ = v_a_1949_;
v___y_1971_ = v_a_1950_;
v___y_1972_ = v_a_1951_;
v___y_1973_ = v_a_1952_;
v___y_1974_ = v_a_1953_;
v___y_1975_ = v_a_1954_;
v___y_1976_ = v_a_1955_;
goto v___jp_1965_;
}
else
{
lean_object* v___x_1983_; lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1983_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_1984_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2);
v___x_1985_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1962_, v_options_1961_, v___x_1984_);
if (v___x_1985_ == 0)
{
v___y_1966_ = v_a_1945_;
v___y_1967_ = v_a_1946_;
v___y_1968_ = v_a_1947_;
v___y_1969_ = v_a_1948_;
v___y_1970_ = v_a_1949_;
v___y_1971_ = v_a_1950_;
v___y_1972_ = v_a_1951_;
v___y_1973_ = v_a_1952_;
v___y_1974_ = v_a_1953_;
v___y_1975_ = v_a_1954_;
v___y_1976_ = v_a_1955_;
goto v___jp_1965_;
}
else
{
lean_object* v___y_1986_; uint8_t v___y_1987_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1940_, v_a_1945_, v_a_1946_, v_a_1954_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
if (v___y_1987_ == 0)
{
lean_object* v___y_1988_; uint8_t v___y_1989_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1941_, v_a_1945_, v_a_1946_, v_a_1954_);
v___y_1988_ = _res.v0;
v___y_1989_ = _res.v1;
}
if (v___y_1989_ == 0)
{
lean_object* v___y_1990_; uint8_t v___y_1991_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_1943_, v_a_1945_, v_a_1946_, v_a_1954_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
lean_object* v_k_1992_; uint8_t v_strict_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___y_1997_; lean_object* v___y_1998_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___y_2011_; 
v_k_1992_ = lean_ctor_get(v_k_1942_, 0);
v_strict_1993_ = lean_ctor_get_uint8(v_k_1942_, sizeof(void*)*1);
v___x_1994_ = l_Lean_MessageData_ofExpr(v___y_1986_);
v___x_1995_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2006_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2006_, 0, v___x_1994_);
lean_ctor_set(v___x_2006_, 1, v___x_1995_);
v___x_2007_ = l_Lean_MessageData_ofExpr(v___y_1988_);
v___x_2008_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2008_, 0, v___x_2006_);
lean_ctor_set(v___x_2008_, 1, v___x_2007_);
v___x_2009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2009_, 0, v___x_2008_);
lean_ctor_set(v___x_2009_, 1, v___x_1995_);
if (v_strict_1993_ == 0)
{
lean_object* v___x_2022_; 
v___x_2022_ = l_Int_repr(v_k_1992_);
v___y_2011_ = v___x_2022_;
goto v___jp_2010_;
}
else
{
lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2023_ = l_Int_repr(v_k_1992_);
v___x_2024_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2025_ = lean_string_append(v___x_2023_, v___x_2024_);
v___y_2011_ = v___x_2025_;
goto v___jp_2010_;
}
v___jp_1996_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___y_2004_; uint8_t v___y_2005_; 
v___x_1999_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1999_, 0, v___y_1998_);
v___x_2000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1999_);
v___x_2001_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___y_1997_);
lean_ctor_set(v___x_2001_, 1, v___x_2000_);
v___x_2002_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___x_2001_);
lean_ctor_set(v___x_2002_, 1, v___x_1995_);
v___x_2003_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
lean_ctor_set(v___x_2003_, 1, v___y_1990_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_1983_, v___x_2003_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_);
v___y_2004_ = _res.v0;
v___y_2005_ = _res.v1;
}
if (v___y_2005_ == 0)
{
lean_dec(v___y_2004_);
v___y_1966_ = v_a_1945_;
v___y_1967_ = v_a_1946_;
v___y_1968_ = v_a_1947_;
v___y_1969_ = v_a_1948_;
v___y_1970_ = v_a_1949_;
v___y_1971_ = v_a_1950_;
v___y_1972_ = v_a_1951_;
v___y_1973_ = v_a_1952_;
v___y_1974_ = v_a_1953_;
v___y_1975_ = v_a_1954_;
v___y_1976_ = v_a_1955_;
goto v___jp_1965_;
}
else
{
lean_dec_ref(v___x_1964_);
lean_dec_ref(v_e_1944_);
lean_dec_ref(v_c_1943_);
lean_dec(v_v_1941_);
lean_dec(v_u_1940_);
struct lean_results_1 _res = {v___y_2004_, v___y_2005_};
return _res;
}
}
v___jp_2010_:
{
lean_object* v_k_2012_; uint8_t v_strict_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v_k_2012_ = lean_ctor_get(v___x_1964_, 0);
v_strict_2013_ = lean_ctor_get_uint8(v___x_1964_, sizeof(void*)*1);
v___x_2014_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2014_, 0, v___y_2011_);
v___x_2015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2014_);
v___x_2016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2009_);
lean_ctor_set(v___x_2016_, 1, v___x_2015_);
v___x_2017_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2016_);
lean_ctor_set(v___x_2017_, 1, v___x_1995_);
if (v_strict_2013_ == 0)
{
lean_object* v___x_2018_; 
v___x_2018_ = l_Int_repr(v_k_2012_);
v___y_1997_ = v___x_2017_;
v___y_1998_ = v___x_2018_;
goto v___jp_1996_;
}
else
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
v___x_2019_ = l_Int_repr(v_k_2012_);
v___x_2020_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2021_ = lean_string_append(v___x_2019_, v___x_2020_);
v___y_1997_ = v___x_2017_;
v___y_1998_ = v___x_2021_;
goto v___jp_1996_;
}
}
}
else
{
uint8_t v_tag_2026_; 
lean_dec(v___y_1988_);
lean_dec(v___y_1986_);
lean_dec_ref(v___x_1964_);
lean_dec_ref(v_e_1944_);
lean_dec_ref(v_c_1943_);
lean_dec(v_v_1941_);
lean_dec(v_u_1940_);
v_tag_2026_ = 1;
struct lean_results_1 _res = {v___y_1990_, v_tag_2026_};
return _res;
}
}
else
{
uint8_t v_tag_2027_; 
lean_dec(v___y_1986_);
lean_dec_ref(v___x_1964_);
lean_dec_ref(v_e_1944_);
lean_dec_ref(v_c_1943_);
lean_dec(v_v_1941_);
lean_dec(v_u_1940_);
v_tag_2027_ = 1;
struct lean_results_1 _res = {v___y_1988_, v_tag_2027_};
return _res;
}
}
else
{
uint8_t v_tag_2028_; 
lean_dec_ref(v___x_1964_);
lean_dec_ref(v_e_1944_);
lean_dec_ref(v_c_1943_);
lean_dec(v_v_1941_);
lean_dec(v_u_1940_);
v_tag_2028_ = 1;
struct lean_results_1 _res = {v___y_1986_, v_tag_2028_};
return _res;
}
}
}
v___jp_1965_:
{
uint8_t v___x_1977_; 
v___x_1977_ = l_Lean_Meta_Grind_Order_instDecidableLEWeight(v_k_1942_, v___x_1964_);
if (v___x_1977_ == 0)
{
lean_object* v___x_1978_; uint8_t v_tag_1979_; 
lean_dec_ref(v___x_1964_);
lean_dec_ref(v_e_1944_);
lean_dec_ref(v_c_1943_);
lean_dec(v_v_1941_);
lean_dec(v_u_1940_);
v___x_1978_ = lean_box(0);
v_tag_1979_ = 0;
struct lean_results_1 _res = {v___x_1978_, v_tag_1979_};
return _res;
}
else
{
lean_object* v___x_1980_; 
v___x_1980_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1980_, 0, v_c_1943_);
lean_ctor_set(v___x_1980_, 1, v_e_1944_);
lean_ctor_set(v___x_1980_, 2, v_u_1940_);
lean_ctor_set(v___x_1980_, 3, v_v_1941_);
lean_ctor_set(v___x_1980_, 4, v___x_1964_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_1980_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_);
}
}
}
else
{
lean_object* v___x_2029_; uint8_t v_tag_2030_; 
lean_dec_ref(v_e_1944_);
lean_dec_ref(v_c_1943_);
lean_dec(v_v_1941_);
lean_dec(v_u_1940_);
v___x_2029_ = lean_box(0);
v_tag_2030_ = 0;
struct lean_results_1 _res = {v___x_2029_, v_tag_2030_};
return _res;
}
}
else
{
uint8_t v_tag_2031_; 
lean_dec_ref(v_e_1944_);
lean_dec_ref(v_c_1943_);
lean_dec(v_v_1941_);
lean_dec(v_u_1940_);
v_tag_2031_ = 1;
struct lean_results_1 _res = {v___y_1957_, v_tag_2031_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___boxed(lean_object** _args){
lean_object* v_u_2032_ = _args[0];
lean_object* v_v_2033_ = _args[1];
lean_object* v_k_2034_ = _args[2];
lean_object* v_c_2035_ = _args[3];
lean_object* v_e_2036_ = _args[4];
lean_object* v_a_2037_ = _args[5];
lean_object* v_a_2038_ = _args[6];
lean_object* v_a_2039_ = _args[7];
lean_object* v_a_2040_ = _args[8];
lean_object* v_a_2041_ = _args[9];
lean_object* v_a_2042_ = _args[10];
lean_object* v_a_2043_ = _args[11];
lean_object* v_a_2044_ = _args[12];
lean_object* v_a_2045_ = _args[13];
lean_object* v_a_2046_ = _args[14];
lean_object* v_a_2047_ = _args[15];
lean_object* v_a_2048_ = _args[16];
_start:
{
lean_object* v_res_2049_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_2032_, v_v_2033_, v_k_2034_, v_c_2035_, v_e_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_);
v_res_2049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2049_, 0, _res.v0);
}
lean_dec(v_a_2047_);
lean_dec_ref(v_a_2046_);
lean_dec(v_a_2045_);
lean_dec_ref(v_a_2044_);
lean_dec(v_a_2043_);
lean_dec_ref(v_a_2042_);
lean_dec(v_a_2041_);
lean_dec_ref(v_a_2040_);
lean_dec(v_a_2039_);
lean_dec(v_a_2038_);
lean_dec(v_a_2037_);
lean_dec_ref(v_k_2034_);
return v_res_2049_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(lean_object* v_e_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_){
_start:
{
lean_object* v___y_2058_; uint8_t v___y_2059_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2051_, v_a_2055_);
v___y_2058_ = _res.v0;
v___y_2059_ = _res.v1;
}
if (v___y_2059_ == 0)
{
lean_object* v_termMapInv_2060_; lean_object* v___x_2061_; 
v_termMapInv_2060_ = lean_ctor_get(v___y_2058_, 4);
lean_inc_ref(v_termMapInv_2060_);
lean_dec(v___y_2058_);
v___x_2061_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2060_, v_e_2050_);
lean_dec_ref(v_termMapInv_2060_);
if (lean_obj_tag(v___x_2061_) == 1)
{
lean_object* v_val_2062_; lean_object* v_fst_2063_; lean_object* v___y_2064_; uint8_t v___y_2065_; 
lean_dec_ref(v_e_2050_);
v_val_2062_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_val_2062_);
lean_dec_ref_known(v___x_2061_, 1);
v_fst_2063_ = lean_ctor_get(v_val_2062_, 0);
lean_inc(v_fst_2063_);
lean_dec(v_val_2062_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_2063_, v_a_2051_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
if (v___y_2065_ == 0)
{
uint8_t v___x_2066_; 
v___x_2066_ = lean_unbox(v___y_2064_);
if (v___x_2066_ == 0)
{
lean_dec(v_fst_2063_);
struct lean_results_1 _res = {v___y_2064_, v___y_2065_};
return _res;
}
else
{
lean_dec(v___y_2064_);
return l_Lean_Meta_Grind_isEqFalse___redArg(v_fst_2063_, v_a_2051_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_);
}
}
else
{
lean_dec(v_fst_2063_);
struct lean_results_1 _res = {v___y_2064_, v___y_2065_};
return _res;
}
}
else
{
lean_object* v___y_2069_; uint8_t v___y_2070_; 
lean_dec(v___x_2061_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2050_, v_a_2051_);
v___y_2069_ = _res.v0;
v___y_2070_ = _res.v1;
}
if (v___y_2070_ == 0)
{
uint8_t v___x_2071_; 
v___x_2071_ = lean_unbox(v___y_2069_);
if (v___x_2071_ == 0)
{
lean_dec_ref(v_e_2050_);
struct lean_results_1 _res = {v___y_2069_, v___y_2070_};
return _res;
}
else
{
lean_dec(v___y_2069_);
return l_Lean_Meta_Grind_isEqFalse___redArg(v_e_2050_, v_a_2051_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_);
}
}
else
{
lean_dec_ref(v_e_2050_);
struct lean_results_1 _res = {v___y_2069_, v___y_2070_};
return _res;
}
}
}
else
{
uint8_t v_tag_2074_; 
lean_dec_ref(v_e_2050_);
v_tag_2074_ = 1;
struct lean_results_1 _res = {v___y_2058_, v_tag_2074_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg___boxed(lean_object* v_e_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_){
_start:
{
lean_object* v_res_2083_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_, v_a_2081_);
v_res_2083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2083_, 0, _res.v0);
}
lean_dec(v_a_2081_);
lean_dec_ref(v_a_2080_);
lean_dec(v_a_2079_);
lean_dec_ref(v_a_2078_);
lean_dec_ref(v_a_2077_);
lean_dec(v_a_2076_);
return v_res_2083_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(lean_object* v_e_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2084_, v_a_2086_, v_a_2090_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___boxed(lean_object* v_e_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_){
_start:
{
lean_object* v_res_2112_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(v_e_2099_, v_a_2100_, v_a_2101_, v_a_2102_, v_a_2103_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_, v_a_2108_, v_a_2109_, v_a_2110_);
v_res_2112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2112_, 0, _res.v0);
}
lean_dec(v_a_2110_);
lean_dec_ref(v_a_2109_);
lean_dec(v_a_2108_);
lean_dec_ref(v_a_2107_);
lean_dec(v_a_2106_);
lean_dec_ref(v_a_2105_);
lean_dec(v_a_2104_);
lean_dec_ref(v_a_2103_);
lean_dec(v_a_2102_);
lean_dec(v_a_2101_);
lean_dec(v_a_2100_);
return v_res_2112_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2(void){
_start:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2119_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2120_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_2121_ = l_Lean_Name_append(v___x_2120_, v___x_2119_);
return v___x_2121_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4(void){
_start:
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__3));
v___x_2124_ = l_Lean_stringToMessageData(v___x_2123_);
return v___x_2124_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(lean_object* v_u_2125_, lean_object* v_v_2126_, lean_object* v_k_2127_, lean_object* v_c_2128_, lean_object* v_e_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_){
_start:
{
lean_object* v___y_2142_; uint8_t v___y_2143_; 
lean_inc_ref(v_e_2129_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2129_, v_a_2131_, v_a_2135_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_);
v___y_2142_ = _res.v0;
v___y_2143_ = _res.v1;
}
if (v___y_2143_ == 0)
{
uint8_t v___x_2144_; 
v___x_2144_ = lean_unbox(v___y_2142_);
lean_dec(v___y_2142_);
if (v___x_2144_ == 0)
{
lean_object* v_toCold_2145_; lean_object* v_options_2146_; lean_object* v_inheritedTraceOptions_2147_; uint8_t v_hasTrace_2148_; lean_object* v___x_2149_; lean_object* v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___y_2155_; lean_object* v___y_2156_; lean_object* v___y_2157_; lean_object* v___y_2158_; lean_object* v___y_2159_; lean_object* v___y_2160_; lean_object* v___y_2161_; 
v_toCold_2145_ = lean_ctor_get(v_a_2139_, 0);
v_options_2146_ = lean_ctor_get(v_toCold_2145_, 2);
v_inheritedTraceOptions_2147_ = lean_ctor_get(v_toCold_2145_, 11);
v_hasTrace_2148_ = lean_ctor_get_uint8(v_options_2146_, sizeof(void*)*1);
v___x_2149_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_2128_);
if (v_hasTrace_2148_ == 0)
{
v___y_2151_ = v_a_2130_;
v___y_2152_ = v_a_2131_;
v___y_2153_ = v_a_2132_;
v___y_2154_ = v_a_2133_;
v___y_2155_ = v_a_2134_;
v___y_2156_ = v_a_2135_;
v___y_2157_ = v_a_2136_;
v___y_2158_ = v_a_2137_;
v___y_2159_ = v_a_2138_;
v___y_2160_ = v_a_2139_;
v___y_2161_ = v_a_2140_;
goto v___jp_2150_;
}
else
{
lean_object* v___x_2169_; lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2169_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2170_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2);
v___x_2171_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2147_, v_options_2146_, v___x_2170_);
if (v___x_2171_ == 0)
{
v___y_2151_ = v_a_2130_;
v___y_2152_ = v_a_2131_;
v___y_2153_ = v_a_2132_;
v___y_2154_ = v_a_2133_;
v___y_2155_ = v_a_2134_;
v___y_2156_ = v_a_2135_;
v___y_2157_ = v_a_2136_;
v___y_2158_ = v_a_2137_;
v___y_2159_ = v_a_2138_;
v___y_2160_ = v_a_2139_;
v___y_2161_ = v_a_2140_;
goto v___jp_2150_;
}
else
{
lean_object* v___y_2172_; uint8_t v___y_2173_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2125_, v_a_2130_, v_a_2131_, v_a_2139_);
v___y_2172_ = _res.v0;
v___y_2173_ = _res.v1;
}
if (v___y_2173_ == 0)
{
lean_object* v___y_2174_; uint8_t v___y_2175_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2126_, v_a_2130_, v_a_2131_, v_a_2139_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
if (v___y_2175_ == 0)
{
lean_object* v___y_2176_; uint8_t v___y_2177_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_2128_, v_a_2130_, v_a_2131_, v_a_2139_);
v___y_2176_ = _res.v0;
v___y_2177_ = _res.v1;
}
if (v___y_2177_ == 0)
{
lean_object* v___y_2179_; lean_object* v___y_2180_; lean_object* v_k_2189_; uint8_t v_strict_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___y_2198_; 
v_k_2189_ = lean_ctor_get(v_k_2127_, 0);
v_strict_2190_ = lean_ctor_get_uint8(v_k_2127_, sizeof(void*)*1);
v___x_2191_ = l_Lean_MessageData_ofExpr(v___y_2172_);
v___x_2192_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2193_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2191_);
lean_ctor_set(v___x_2193_, 1, v___x_2192_);
v___x_2194_ = l_Lean_MessageData_ofExpr(v___y_2174_);
v___x_2195_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2193_);
lean_ctor_set(v___x_2195_, 1, v___x_2194_);
v___x_2196_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2195_);
lean_ctor_set(v___x_2196_, 1, v___x_2192_);
if (v_strict_2190_ == 0)
{
lean_object* v___x_2209_; 
v___x_2209_ = l_Int_repr(v_k_2189_);
v___y_2198_ = v___x_2209_;
goto v___jp_2197_;
}
else
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2210_ = l_Int_repr(v_k_2189_);
v___x_2211_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2212_ = lean_string_append(v___x_2210_, v___x_2211_);
v___y_2198_ = v___x_2212_;
goto v___jp_2197_;
}
v___jp_2178_:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___y_2187_; uint8_t v___y_2188_; 
v___x_2181_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2181_, 0, v___y_2180_);
v___x_2182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2182_, 0, v___x_2181_);
v___x_2183_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2183_, 0, v___y_2179_);
lean_ctor_set(v___x_2183_, 1, v___x_2182_);
v___x_2184_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4);
v___x_2185_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2183_);
lean_ctor_set(v___x_2185_, 1, v___x_2184_);
v___x_2186_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2185_);
lean_ctor_set(v___x_2186_, 1, v___y_2176_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_2169_, v___x_2186_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_);
v___y_2187_ = _res.v0;
v___y_2188_ = _res.v1;
}
if (v___y_2188_ == 0)
{
lean_dec(v___y_2187_);
v___y_2151_ = v_a_2130_;
v___y_2152_ = v_a_2131_;
v___y_2153_ = v_a_2132_;
v___y_2154_ = v_a_2133_;
v___y_2155_ = v_a_2134_;
v___y_2156_ = v_a_2135_;
v___y_2157_ = v_a_2136_;
v___y_2158_ = v_a_2137_;
v___y_2159_ = v_a_2138_;
v___y_2160_ = v_a_2139_;
v___y_2161_ = v_a_2140_;
goto v___jp_2150_;
}
else
{
lean_dec_ref(v___x_2149_);
lean_dec_ref(v_e_2129_);
lean_dec_ref(v_c_2128_);
lean_dec(v_v_2126_);
lean_dec(v_u_2125_);
struct lean_results_1 _res = {v___y_2187_, v___y_2188_};
return _res;
}
}
v___jp_2197_:
{
lean_object* v_k_2199_; uint8_t v_strict_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v_k_2199_ = lean_ctor_get(v___x_2149_, 0);
v_strict_2200_ = lean_ctor_get_uint8(v___x_2149_, sizeof(void*)*1);
v___x_2201_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2201_, 0, v___y_2198_);
v___x_2202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2201_);
v___x_2203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2196_);
lean_ctor_set(v___x_2203_, 1, v___x_2202_);
v___x_2204_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2204_, 0, v___x_2203_);
lean_ctor_set(v___x_2204_, 1, v___x_2192_);
if (v_strict_2200_ == 0)
{
lean_object* v___x_2205_; 
v___x_2205_ = l_Int_repr(v_k_2199_);
v___y_2179_ = v___x_2204_;
v___y_2180_ = v___x_2205_;
goto v___jp_2178_;
}
else
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2206_ = l_Int_repr(v_k_2199_);
v___x_2207_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2208_ = lean_string_append(v___x_2206_, v___x_2207_);
v___y_2179_ = v___x_2204_;
v___y_2180_ = v___x_2208_;
goto v___jp_2178_;
}
}
}
else
{
uint8_t v_tag_2213_; 
lean_dec(v___y_2174_);
lean_dec(v___y_2172_);
lean_dec_ref(v___x_2149_);
lean_dec_ref(v_e_2129_);
lean_dec_ref(v_c_2128_);
lean_dec(v_v_2126_);
lean_dec(v_u_2125_);
v_tag_2213_ = 1;
struct lean_results_1 _res = {v___y_2176_, v_tag_2213_};
return _res;
}
}
else
{
uint8_t v_tag_2214_; 
lean_dec(v___y_2172_);
lean_dec_ref(v___x_2149_);
lean_dec_ref(v_e_2129_);
lean_dec_ref(v_c_2128_);
lean_dec(v_v_2126_);
lean_dec(v_u_2125_);
v_tag_2214_ = 1;
struct lean_results_1 _res = {v___y_2174_, v_tag_2214_};
return _res;
}
}
else
{
uint8_t v_tag_2215_; 
lean_dec_ref(v___x_2149_);
lean_dec_ref(v_e_2129_);
lean_dec_ref(v_c_2128_);
lean_dec(v_v_2126_);
lean_dec(v_u_2125_);
v_tag_2215_ = 1;
struct lean_results_1 _res = {v___y_2172_, v_tag_2215_};
return _res;
}
}
}
v___jp_2150_:
{
lean_object* v___x_2162_; uint8_t v___x_2163_; 
lean_inc_ref(v___x_2149_);
v___x_2162_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_2127_, v___x_2149_);
v___x_2163_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_2162_);
lean_dec_ref(v___x_2162_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; uint8_t v_tag_2165_; 
lean_dec_ref(v___x_2149_);
lean_dec_ref(v_e_2129_);
lean_dec_ref(v_c_2128_);
lean_dec(v_v_2126_);
lean_dec(v_u_2125_);
v___x_2164_ = lean_box(0);
v_tag_2165_ = 0;
struct lean_results_1 _res = {v___x_2164_, v_tag_2165_};
return _res;
}
else
{
lean_object* v___x_2166_; 
v___x_2166_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_2166_, 0, v_c_2128_);
lean_ctor_set(v___x_2166_, 1, v_e_2129_);
lean_ctor_set(v___x_2166_, 2, v_u_2125_);
lean_ctor_set(v___x_2166_, 3, v_v_2126_);
lean_ctor_set(v___x_2166_, 4, v___x_2149_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2166_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_);
}
}
}
else
{
lean_object* v___x_2216_; uint8_t v_tag_2217_; 
lean_dec_ref(v_e_2129_);
lean_dec_ref(v_c_2128_);
lean_dec(v_v_2126_);
lean_dec(v_u_2125_);
v___x_2216_ = lean_box(0);
v_tag_2217_ = 0;
struct lean_results_1 _res = {v___x_2216_, v_tag_2217_};
return _res;
}
}
else
{
uint8_t v_tag_2218_; 
lean_dec_ref(v_e_2129_);
lean_dec_ref(v_c_2128_);
lean_dec(v_v_2126_);
lean_dec(v_u_2125_);
v_tag_2218_ = 1;
struct lean_results_1 _res = {v___y_2142_, v_tag_2218_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___boxed(lean_object** _args){
lean_object* v_u_2219_ = _args[0];
lean_object* v_v_2220_ = _args[1];
lean_object* v_k_2221_ = _args[2];
lean_object* v_c_2222_ = _args[3];
lean_object* v_e_2223_ = _args[4];
lean_object* v_a_2224_ = _args[5];
lean_object* v_a_2225_ = _args[6];
lean_object* v_a_2226_ = _args[7];
lean_object* v_a_2227_ = _args[8];
lean_object* v_a_2228_ = _args[9];
lean_object* v_a_2229_ = _args[10];
lean_object* v_a_2230_ = _args[11];
lean_object* v_a_2231_ = _args[12];
lean_object* v_a_2232_ = _args[13];
lean_object* v_a_2233_ = _args[14];
lean_object* v_a_2234_ = _args[15];
lean_object* v_a_2235_ = _args[16];
_start:
{
lean_object* v_res_2236_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_2219_, v_v_2220_, v_k_2221_, v_c_2222_, v_e_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_);
v_res_2236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2236_, 0, _res.v0);
}
lean_dec(v_a_2234_);
lean_dec_ref(v_a_2233_);
lean_dec(v_a_2232_);
lean_dec_ref(v_a_2231_);
lean_dec(v_a_2230_);
lean_dec_ref(v_a_2229_);
lean_dec(v_a_2228_);
lean_dec_ref(v_a_2227_);
lean_dec(v_a_2226_);
lean_dec(v_a_2225_);
lean_dec(v_a_2224_);
lean_dec_ref(v_k_2221_);
return v_res_2236_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(lean_object* v_f_2237_, lean_object* v_x_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_){
_start:
{
lean_object* v_fst_2251_; lean_object* v_snd_2252_; lean_object* v___x_2253_; 
v_fst_2251_ = lean_ctor_get(v_x_2238_, 0);
lean_inc(v_fst_2251_);
v_snd_2252_ = lean_ctor_get(v_x_2238_, 1);
lean_inc(v_snd_2252_);
lean_dec_ref(v_x_2238_);
lean_inc(v___y_2249_);
lean_inc_ref(v___y_2248_);
lean_inc(v___y_2247_);
lean_inc_ref(v___y_2246_);
lean_inc(v___y_2245_);
lean_inc_ref(v___y_2244_);
lean_inc(v___y_2243_);
lean_inc_ref(v___y_2242_);
lean_inc(v___y_2241_);
lean_inc(v___y_2240_);
lean_inc(v___y_2239_);
v___x_2253_ = lean_apply_14(v_f_2237_, v_fst_2251_, v_snd_2252_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2253_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2253_);
lean_dec_ref(v___x_2253_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed(lean_object* v_f_2254_, lean_object* v_x_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_){
_start:
{
lean_object* v_res_2268_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(v_f_2254_, v_x_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_);
v_res_2268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2268_, 0, _res.v0);
}
lean_dec(v___y_2266_);
lean_dec_ref(v___y_2265_);
lean_dec(v___y_2264_);
lean_dec_ref(v___y_2263_);
lean_dec(v___y_2262_);
lean_dec_ref(v___y_2261_);
lean_dec(v___y_2260_);
lean_dec_ref(v___y_2259_);
lean_dec(v___y_2258_);
lean_dec(v___y_2257_);
lean_dec(v___y_2256_);
return v_res_2268_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0(void){
_start:
{
lean_object* v___x_2269_; 
v___x_2269_ = l_instMonadEIO___redArg();
return v___x_2269_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2270_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0);
v___x_2271_ = l_StateRefT_x27_instMonad___redArg(v___x_2270_);
return v___x_2271_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8(void){
_start:
{
lean_object* v___x_2279_; lean_object* v___f_2280_; 
v___x_2279_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_2280_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2280_, 0, v___x_2279_);
return v___f_2280_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9(void){
_start:
{
lean_object* v___f_2281_; lean_object* v___f_2282_; 
v___f_2281_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8);
v___f_2282_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2282_, 0, v___f_2281_);
lean_closure_set(v___f_2282_, 1, v___f_2281_);
return v___f_2282_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(lean_object* v_u_2283_, lean_object* v_v_2284_, lean_object* v_f_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_){
_start:
{
lean_object* v___x_2298_; lean_object* v_toApplicative_2299_; lean_object* v_toFunctor_2300_; lean_object* v_toSeq_2301_; lean_object* v_toSeqLeft_2302_; lean_object* v_toSeqRight_2303_; lean_object* v___f_2304_; lean_object* v___f_2305_; lean_object* v___f_2306_; lean_object* v___f_2307_; lean_object* v___x_2308_; lean_object* v___f_2309_; lean_object* v___f_2310_; lean_object* v___f_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v_toApplicative_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2363_; 
v___x_2298_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1);
v_toApplicative_2299_ = lean_ctor_get(v___x_2298_, 0);
v_toFunctor_2300_ = lean_ctor_get(v_toApplicative_2299_, 0);
v_toSeq_2301_ = lean_ctor_get(v_toApplicative_2299_, 2);
v_toSeqLeft_2302_ = lean_ctor_get(v_toApplicative_2299_, 3);
v_toSeqRight_2303_ = lean_ctor_get(v_toApplicative_2299_, 4);
v___f_2304_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__2));
v___f_2305_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__3));
lean_inc_ref_n(v_toFunctor_2300_, 2);
v___f_2306_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2306_, 0, v_toFunctor_2300_);
v___f_2307_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2307_, 0, v_toFunctor_2300_);
v___x_2308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2308_, 0, v___f_2306_);
lean_ctor_set(v___x_2308_, 1, v___f_2307_);
lean_inc(v_toSeqRight_2303_);
v___f_2309_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2309_, 0, v_toSeqRight_2303_);
lean_inc(v_toSeqLeft_2302_);
v___f_2310_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2310_, 0, v_toSeqLeft_2302_);
lean_inc(v_toSeq_2301_);
v___f_2311_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2311_, 0, v_toSeq_2301_);
v___x_2312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2308_);
lean_ctor_set(v___x_2312_, 1, v___f_2304_);
lean_ctor_set(v___x_2312_, 2, v___f_2311_);
lean_ctor_set(v___x_2312_, 3, v___f_2310_);
lean_ctor_set(v___x_2312_, 4, v___f_2309_);
v___x_2313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2313_, 0, v___x_2312_);
lean_ctor_set(v___x_2313_, 1, v___f_2305_);
v___x_2314_ = l_StateRefT_x27_instMonad___redArg(v___x_2313_);
v_toApplicative_2315_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2363_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2363_ == 0)
{
lean_object* v_unused_2364_; 
v_unused_2364_ = lean_ctor_get(v___x_2314_, 1);
lean_dec(v_unused_2364_);
v___x_2317_ = v___x_2314_;
v_isShared_2318_ = v_isSharedCheck_2363_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_toApplicative_2315_);
lean_dec(v___x_2314_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2363_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v_toFunctor_2319_; lean_object* v_toSeq_2320_; lean_object* v_toSeqLeft_2321_; lean_object* v_toSeqRight_2322_; lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2361_; 
v_toFunctor_2319_ = lean_ctor_get(v_toApplicative_2315_, 0);
v_toSeq_2320_ = lean_ctor_get(v_toApplicative_2315_, 2);
v_toSeqLeft_2321_ = lean_ctor_get(v_toApplicative_2315_, 3);
v_toSeqRight_2322_ = lean_ctor_get(v_toApplicative_2315_, 4);
v_isSharedCheck_2361_ = !lean_is_exclusive(v_toApplicative_2315_);
if (v_isSharedCheck_2361_ == 0)
{
lean_object* v_unused_2362_; 
v_unused_2362_ = lean_ctor_get(v_toApplicative_2315_, 1);
lean_dec(v_unused_2362_);
v___x_2324_ = v_toApplicative_2315_;
v_isShared_2325_ = v_isSharedCheck_2361_;
goto v_resetjp_2323_;
}
else
{
lean_inc(v_toSeqRight_2322_);
lean_inc(v_toSeqLeft_2321_);
lean_inc(v_toSeq_2320_);
lean_inc(v_toFunctor_2319_);
lean_dec(v_toApplicative_2315_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2361_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v___f_2326_; lean_object* v___f_2327_; lean_object* v___f_2328_; lean_object* v___f_2329_; lean_object* v___f_2330_; lean_object* v___x_2331_; lean_object* v___f_2332_; lean_object* v___f_2333_; lean_object* v___f_2334_; lean_object* v___x_2336_; 
v___f_2326_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2326_, 0, v_f_2285_);
v___f_2327_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__4));
v___f_2328_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__5));
lean_inc_ref(v_toFunctor_2319_);
v___f_2329_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2329_, 0, v_toFunctor_2319_);
v___f_2330_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2330_, 0, v_toFunctor_2319_);
v___x_2331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2331_, 0, v___f_2329_);
lean_ctor_set(v___x_2331_, 1, v___f_2330_);
v___f_2332_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2332_, 0, v_toSeqRight_2322_);
v___f_2333_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2333_, 0, v_toSeqLeft_2321_);
v___f_2334_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2334_, 0, v_toSeq_2320_);
if (v_isShared_2325_ == 0)
{
lean_ctor_set(v___x_2324_, 4, v___f_2332_);
lean_ctor_set(v___x_2324_, 3, v___f_2333_);
lean_ctor_set(v___x_2324_, 2, v___f_2334_);
lean_ctor_set(v___x_2324_, 1, v___f_2327_);
lean_ctor_set(v___x_2324_, 0, v___x_2331_);
v___x_2336_ = v___x_2324_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v___x_2331_);
lean_ctor_set(v_reuseFailAlloc_2360_, 1, v___f_2327_);
lean_ctor_set(v_reuseFailAlloc_2360_, 2, v___f_2334_);
lean_ctor_set(v_reuseFailAlloc_2360_, 3, v___f_2333_);
lean_ctor_set(v_reuseFailAlloc_2360_, 4, v___f_2332_);
v___x_2336_ = v_reuseFailAlloc_2360_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
lean_object* v___x_2338_; 
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 1, v___f_2328_);
lean_ctor_set(v___x_2317_, 0, v___x_2336_);
v___x_2338_ = v___x_2317_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v___x_2336_);
lean_ctor_set(v_reuseFailAlloc_2359_, 1, v___f_2328_);
v___x_2338_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___f_2346_; lean_object* v___y_2347_; uint8_t v___y_2348_; 
v___x_2339_ = l_StateRefT_x27_instMonad___redArg(v___x_2338_);
v___x_2340_ = l_ReaderT_instMonad___redArg(v___x_2339_);
v___x_2341_ = l_StateRefT_x27_instMonad___redArg(v___x_2340_);
v___x_2342_ = l_ReaderT_instMonad___redArg(v___x_2341_);
v___x_2343_ = l_ReaderT_instMonad___redArg(v___x_2342_);
v___x_2344_ = l_StateRefT_x27_instMonad___redArg(v___x_2343_);
v___x_2345_ = l_ReaderT_instMonad___redArg(v___x_2344_);
v___f_2346_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__7));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2286_, v_a_2287_, v_a_2295_);
v___y_2347_ = _res.v0;
v___y_2348_ = _res.v1;
}
if (v___y_2348_ == 0)
{
lean_object* v___f_2349_; lean_object* v_cnstrsOf_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___f_2349_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9);
v_cnstrsOf_2350_ = lean_ctor_get(v___y_2347_, 4);
lean_inc_ref(v_cnstrsOf_2350_);
lean_dec(v___y_2347_);
v___x_2351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2351_, 0, v_u_2283_);
lean_ctor_set(v___x_2351_, 1, v_v_2284_);
v___x_2352_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2349_, v___f_2346_, v_cnstrsOf_2350_, v___x_2351_);
lean_dec_ref(v_cnstrsOf_2350_);
if (lean_obj_tag(v___x_2352_) == 1)
{
lean_object* v_val_2353_; lean_object* v___x_1226__overap_2354_; lean_object* v___x_2355_; 
v_val_2353_ = lean_ctor_get(v___x_2352_, 0);
lean_inc(v_val_2353_);
lean_dec_ref_known(v___x_2352_, 1);
v___x_1226__overap_2354_ = l_List_forM___redArg(v___x_2345_, v_val_2353_, v___f_2326_);
lean_inc(v_a_2296_);
lean_inc_ref(v_a_2295_);
lean_inc(v_a_2294_);
lean_inc_ref(v_a_2293_);
lean_inc(v_a_2292_);
lean_inc_ref(v_a_2291_);
lean_inc(v_a_2290_);
lean_inc_ref(v_a_2289_);
lean_inc(v_a_2288_);
lean_inc(v_a_2287_);
lean_inc(v_a_2286_);
v___x_2355_ = lean_apply_12(v___x_1226__overap_2354_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2355_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2355_);
lean_dec_ref(v___x_2355_);
return _res;
}
else
{
lean_object* v___x_2356_; uint8_t v_tag_2357_; 
lean_dec(v___x_2352_);
lean_dec_ref(v___x_2345_);
lean_dec_ref(v___f_2326_);
v___x_2356_ = lean_box(0);
v_tag_2357_ = 0;
struct lean_results_1 _res = {v___x_2356_, v_tag_2357_};
return _res;
}
}
else
{
uint8_t v_tag_2358_; 
lean_dec_ref(v___x_2345_);
lean_dec_ref(v___f_2326_);
lean_dec(v_v_2284_);
lean_dec(v_u_2283_);
v_tag_2358_ = 1;
struct lean_results_1 _res = {v___y_2347_, v_tag_2358_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___boxed(lean_object* v_u_2365_, lean_object* v_v_2366_, lean_object* v_f_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_){
_start:
{
lean_object* v_res_2380_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(v_u_2365_, v_v_2366_, v_f_2367_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
v_res_2380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2380_, 0, _res.v0);
}
lean_dec(v_a_2378_);
lean_dec_ref(v_a_2377_);
lean_dec(v_a_2376_);
lean_dec_ref(v_a_2375_);
lean_dec(v_a_2374_);
lean_dec_ref(v_a_2373_);
lean_dec(v_a_2372_);
lean_dec_ref(v_a_2371_);
lean_dec(v_a_2370_);
lean_dec(v_a_2369_);
lean_dec(v_a_2368_);
return v_res_2380_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(lean_object* v_e_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_){
_start:
{
lean_object* v___y_2385_; uint8_t v___y_2386_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2382_, v_a_2383_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
if (v___y_2386_ == 0)
{
lean_object* v_termMapInv_2387_; lean_object* v___x_2388_; 
v_termMapInv_2387_ = lean_ctor_get(v___y_2385_, 4);
lean_inc_ref(v_termMapInv_2387_);
lean_dec(v___y_2385_);
v___x_2388_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2387_, v_e_2381_);
lean_dec_ref(v_termMapInv_2387_);
if (lean_obj_tag(v___x_2388_) == 1)
{
lean_object* v_val_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2398_; 
v_val_2389_ = lean_ctor_get(v___x_2388_, 0);
v_isSharedCheck_2398_ = !lean_is_exclusive(v___x_2388_);
if (v_isSharedCheck_2398_ == 0)
{
v___x_2391_ = v___x_2388_;
v_isShared_2392_ = v_isSharedCheck_2398_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_val_2389_);
lean_dec(v___x_2388_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2398_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v_fst_2393_; lean_object* v___x_2395_; 
v_fst_2393_ = lean_ctor_get(v_val_2389_, 0);
lean_inc(v_fst_2393_);
lean_dec(v_val_2389_);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 0, v_fst_2393_);
v___x_2395_ = v___x_2391_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v_fst_2393_);
v___x_2395_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
uint8_t v_tag_2396_; 
v_tag_2396_ = 0;
struct lean_results_1 _res = {v___x_2395_, v_tag_2396_};
return _res;
}
}
}
else
{
lean_object* v___x_2399_; uint8_t v_tag_2400_; 
lean_dec(v___x_2388_);
v___x_2399_ = lean_box(0);
v_tag_2400_ = 0;
struct lean_results_1 _res = {v___x_2399_, v_tag_2400_};
return _res;
}
}
else
{
uint8_t v_tag_2401_; 
v_tag_2401_ = 1;
struct lean_results_1 _res = {v___y_2385_, v_tag_2401_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg___boxed(lean_object* v_e_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_){
_start:
{
lean_object* v_res_2406_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2402_, v_a_2403_, v_a_2404_);
v_res_2406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2406_, 0, _res.v0);
}
lean_dec_ref(v_a_2404_);
lean_dec(v_a_2403_);
lean_dec_ref(v_e_2402_);
return v_res_2406_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(lean_object* v_e_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2407_, v_a_2408_, v_a_2416_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___boxed(lean_object* v_e_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_){
_start:
{
lean_object* v_res_2433_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(v_e_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_);
v_res_2433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2433_, 0, _res.v0);
}
lean_dec(v_a_2431_);
lean_dec_ref(v_a_2430_);
lean_dec(v_a_2429_);
lean_dec_ref(v_a_2428_);
lean_dec(v_a_2427_);
lean_dec_ref(v_a_2426_);
lean_dec(v_a_2425_);
lean_dec_ref(v_a_2424_);
lean_dec(v_a_2423_);
lean_dec(v_a_2422_);
lean_dec_ref(v_e_2421_);
return v_res_2433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(lean_object* v_u_2434_, lean_object* v_v_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_){
_start:
{
lean_object* v___y_2451_; uint8_t v___y_2452_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2434_, v_a_2436_, v_a_2437_, v_a_2445_);
v___y_2451_ = _res.v0;
v___y_2452_ = _res.v1;
}
if (v___y_2452_ == 0)
{
lean_object* v___y_2453_; uint8_t v___y_2454_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2435_, v_a_2436_, v_a_2437_, v_a_2445_);
v___y_2453_ = _res.v0;
v___y_2454_ = _res.v1;
}
if (v___y_2454_ == 0)
{
lean_object* v___y_2485_; uint8_t v___y_2486_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v___y_2451_, v_a_2437_);
v___y_2485_ = _res.v0;
v___y_2486_ = _res.v1;
}
if (v___y_2486_ == 0)
{
uint8_t v___x_2487_; 
v___x_2487_ = lean_unbox(v___y_2485_);
lean_dec(v___y_2485_);
if (v___x_2487_ == 0)
{
goto v___jp_2455_;
}
else
{
lean_object* v___y_2488_; uint8_t v___y_2489_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v___y_2453_, v_a_2437_);
v___y_2488_ = _res.v0;
v___y_2489_ = _res.v1;
}
if (v___y_2489_ == 0)
{
uint8_t v___x_2490_; 
v___x_2490_ = lean_unbox(v___y_2488_);
lean_dec(v___y_2488_);
if (v___x_2490_ == 0)
{
goto v___jp_2455_;
}
else
{
lean_object* v___y_2491_; uint8_t v___y_2492_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___y_2451_, v___y_2453_, v_a_2437_);
v___y_2491_ = _res.v0;
v___y_2492_ = _res.v1;
}
lean_dec(v___y_2453_);
lean_dec(v___y_2451_);
if (v___y_2492_ == 0)
{
uint8_t v___x_2493_; 
v___x_2493_ = lean_unbox(v___y_2491_);
lean_dec(v___y_2491_);
if (v___x_2493_ == 0)
{
lean_object* v___x_2494_; 
v___x_2494_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2494_, 0, v_u_2434_);
lean_ctor_set(v___x_2494_, 1, v_v_2435_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2494_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_);
}
else
{
lean_object* v___x_2497_; uint8_t v_tag_2498_; 
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v___x_2497_ = lean_box(0);
v_tag_2498_ = 0;
struct lean_results_1 _res = {v___x_2497_, v_tag_2498_};
return _res;
}
}
else
{
uint8_t v_tag_2499_; 
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2491_, v_tag_2499_};
return _res;
}
}
}
else
{
uint8_t v_tag_2500_; 
lean_dec(v___y_2453_);
lean_dec(v___y_2451_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2500_ = 1;
struct lean_results_1 _res = {v___y_2488_, v_tag_2500_};
return _res;
}
}
}
else
{
uint8_t v_tag_2501_; 
lean_dec(v___y_2453_);
lean_dec(v___y_2451_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2501_ = 1;
struct lean_results_1 _res = {v___y_2485_, v_tag_2501_};
return _res;
}
v___jp_2455_:
{
lean_object* v___y_2456_; uint8_t v___y_2457_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v___y_2451_, v_a_2437_, v_a_2445_);
v___y_2456_ = _res.v0;
v___y_2457_ = _res.v1;
}
lean_dec(v___y_2451_);
if (v___y_2457_ == 0)
{
if (lean_obj_tag(v___y_2456_) == 1)
{
lean_object* v_val_2458_; lean_object* v___y_2459_; uint8_t v___y_2460_; 
v_val_2458_ = lean_ctor_get(v___y_2456_, 0);
lean_inc(v_val_2458_);
lean_dec_ref_known(v___y_2456_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v___y_2453_, v_a_2437_, v_a_2445_);
v___y_2459_ = _res.v0;
v___y_2460_ = _res.v1;
}
lean_dec(v___y_2453_);
if (v___y_2460_ == 0)
{
if (lean_obj_tag(v___y_2459_) == 1)
{
lean_object* v_val_2461_; lean_object* v___y_2462_; uint8_t v___y_2463_; 
v_val_2461_ = lean_ctor_get(v___y_2459_, 0);
lean_inc(v_val_2461_);
lean_dec_ref_known(v___y_2459_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2458_, v_a_2437_);
v___y_2462_ = _res.v0;
v___y_2463_ = _res.v1;
}
if (v___y_2463_ == 0)
{
uint8_t v___x_2464_; 
v___x_2464_ = lean_unbox(v___y_2462_);
lean_dec(v___y_2462_);
if (v___x_2464_ == 0)
{
lean_dec(v_val_2461_);
lean_dec(v_val_2458_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
goto v___jp_2448_;
}
else
{
lean_object* v___y_2465_; uint8_t v___y_2466_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2461_, v_a_2437_);
v___y_2465_ = _res.v0;
v___y_2466_ = _res.v1;
}
if (v___y_2466_ == 0)
{
uint8_t v___x_2467_; 
v___x_2467_ = lean_unbox(v___y_2465_);
lean_dec(v___y_2465_);
if (v___x_2467_ == 0)
{
lean_dec(v_val_2461_);
lean_dec(v_val_2458_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
goto v___jp_2448_;
}
else
{
lean_object* v___y_2468_; uint8_t v___y_2469_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_val_2458_, v_val_2461_, v_a_2437_);
v___y_2468_ = _res.v0;
v___y_2469_ = _res.v1;
}
lean_dec(v_val_2461_);
lean_dec(v_val_2458_);
if (v___y_2469_ == 0)
{
uint8_t v___x_2470_; 
v___x_2470_ = lean_unbox(v___y_2468_);
lean_dec(v___y_2468_);
if (v___x_2470_ == 0)
{
lean_object* v___x_2471_; 
v___x_2471_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2471_, 0, v_u_2434_);
lean_ctor_set(v___x_2471_, 1, v_v_2435_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2471_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_);
}
else
{
lean_object* v___x_2474_; uint8_t v_tag_2475_; 
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v___x_2474_ = lean_box(0);
v_tag_2475_ = 0;
struct lean_results_1 _res = {v___x_2474_, v_tag_2475_};
return _res;
}
}
else
{
uint8_t v_tag_2476_; 
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2476_ = 1;
struct lean_results_1 _res = {v___y_2468_, v_tag_2476_};
return _res;
}
}
}
else
{
uint8_t v_tag_2477_; 
lean_dec(v_val_2461_);
lean_dec(v_val_2458_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2477_ = 1;
struct lean_results_1 _res = {v___y_2465_, v_tag_2477_};
return _res;
}
}
}
else
{
uint8_t v_tag_2478_; 
lean_dec(v_val_2461_);
lean_dec(v_val_2458_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2478_ = 1;
struct lean_results_1 _res = {v___y_2462_, v_tag_2478_};
return _res;
}
}
else
{
lean_object* v___x_2479_; uint8_t v_tag_2480_; 
lean_dec(v___y_2459_);
lean_dec(v_val_2458_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v___x_2479_ = lean_box(0);
v_tag_2480_ = 0;
struct lean_results_1 _res = {v___x_2479_, v_tag_2480_};
return _res;
}
}
else
{
uint8_t v_tag_2481_; 
lean_dec(v_val_2458_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2481_ = 1;
struct lean_results_1 _res = {v___y_2459_, v_tag_2481_};
return _res;
}
}
else
{
lean_object* v___x_2482_; uint8_t v_tag_2483_; 
lean_dec(v___y_2456_);
lean_dec(v___y_2453_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v___x_2482_ = lean_box(0);
v_tag_2483_ = 0;
struct lean_results_1 _res = {v___x_2482_, v_tag_2483_};
return _res;
}
}
else
{
uint8_t v_tag_2484_; 
lean_dec(v___y_2453_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2484_ = 1;
struct lean_results_1 _res = {v___y_2456_, v_tag_2484_};
return _res;
}
}
}
else
{
uint8_t v_tag_2502_; 
lean_dec(v___y_2451_);
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2502_ = 1;
struct lean_results_1 _res = {v___y_2453_, v_tag_2502_};
return _res;
}
}
else
{
uint8_t v_tag_2503_; 
lean_dec(v_v_2435_);
lean_dec(v_u_2434_);
v_tag_2503_ = 1;
struct lean_results_1 _res = {v___y_2451_, v_tag_2503_};
return _res;
}
v___jp_2448_:
{
lean_object* v___x_2449_; uint8_t v_tag_2450_; 
v___x_2449_ = lean_box(0);
v_tag_2450_ = 0;
struct lean_results_1 _res = {v___x_2449_, v_tag_2450_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore___boxed(lean_object* v_u_2504_, lean_object* v_v_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_){
_start:
{
lean_object* v_res_2518_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_2504_, v_v_2505_, v_a_2506_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_);
v_res_2518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2518_, 0, _res.v0);
}
lean_dec(v_a_2516_);
lean_dec_ref(v_a_2515_);
lean_dec(v_a_2514_);
lean_dec_ref(v_a_2513_);
lean_dec(v_a_2512_);
lean_dec_ref(v_a_2511_);
lean_dec(v_a_2510_);
lean_dec_ref(v_a_2509_);
lean_dec(v_a_2508_);
lean_dec(v_a_2507_);
lean_dec(v_a_2506_);
return v_res_2518_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(lean_object* v_u_2519_, lean_object* v_v_2520_, lean_object* v_k_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_){
_start:
{
uint8_t v___x_2534_; 
v___x_2534_ = lean_nat_dec_eq(v_u_2519_, v_v_2520_);
if (v___x_2534_ == 0)
{
lean_object* v___y_2535_; uint8_t v___y_2536_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_2522_, v_a_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_);
v___y_2535_ = _res.v0;
v___y_2536_ = _res.v1;
}
if (v___y_2536_ == 0)
{
uint8_t v___x_2537_; 
v___x_2537_ = lean_unbox(v___y_2535_);
lean_dec(v___y_2535_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; uint8_t v_tag_2539_; 
lean_dec(v_v_2520_);
lean_dec(v_u_2519_);
v___x_2538_ = lean_box(0);
v_tag_2539_ = 0;
struct lean_results_1 _res = {v___x_2538_, v_tag_2539_};
return _res;
}
else
{
uint8_t v___x_2540_; 
v___x_2540_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_k_2521_);
if (v___x_2540_ == 0)
{
lean_object* v___x_2541_; uint8_t v_tag_2542_; 
lean_dec(v_v_2520_);
lean_dec(v_u_2519_);
v___x_2541_ = lean_box(0);
v_tag_2542_ = 0;
struct lean_results_1 _res = {v___x_2541_, v_tag_2542_};
return _res;
}
else
{
lean_object* v___y_2543_; uint8_t v___y_2544_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_2520_, v_u_2519_, v_a_2522_, v_a_2523_, v_a_2531_);
v___y_2543_ = _res.v0;
v___y_2544_ = _res.v1;
}
if (v___y_2544_ == 0)
{
if (lean_obj_tag(v___y_2543_) == 1)
{
lean_object* v_val_2545_; uint8_t v___x_2546_; 
v_val_2545_ = lean_ctor_get(v___y_2543_, 0);
lean_inc(v_val_2545_);
lean_dec_ref_known(v___y_2543_, 1);
v___x_2546_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_val_2545_);
lean_dec(v_val_2545_);
if (v___x_2546_ == 0)
{
lean_object* v___x_2547_; uint8_t v_tag_2548_; 
lean_dec(v_v_2520_);
lean_dec(v_u_2519_);
v___x_2547_ = lean_box(0);
v_tag_2548_ = 0;
struct lean_results_1 _res = {v___x_2547_, v_tag_2548_};
return _res;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_2519_, v_v_2520_, v_a_2522_, v_a_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_);
}
}
else
{
lean_object* v___x_2551_; uint8_t v_tag_2552_; 
lean_dec(v___y_2543_);
lean_dec(v_v_2520_);
lean_dec(v_u_2519_);
v___x_2551_ = lean_box(0);
v_tag_2552_ = 0;
struct lean_results_1 _res = {v___x_2551_, v_tag_2552_};
return _res;
}
}
else
{
uint8_t v_tag_2553_; 
lean_dec(v_v_2520_);
lean_dec(v_u_2519_);
v_tag_2553_ = 1;
struct lean_results_1 _res = {v___y_2543_, v_tag_2553_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2554_; 
lean_dec(v_v_2520_);
lean_dec(v_u_2519_);
v_tag_2554_ = 1;
struct lean_results_1 _res = {v___y_2535_, v_tag_2554_};
return _res;
}
}
else
{
lean_object* v___x_2555_; uint8_t v_tag_2556_; 
lean_dec(v_v_2520_);
lean_dec(v_u_2519_);
v___x_2555_ = lean_box(0);
v_tag_2556_ = 0;
struct lean_results_1 _res = {v___x_2555_, v_tag_2556_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq___boxed(lean_object* v_u_2557_, lean_object* v_v_2558_, lean_object* v_k_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_){
_start:
{
lean_object* v_res_2572_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_2557_, v_v_2558_, v_k_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_);
v_res_2572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2572_, 0, _res.v0);
}
lean_dec(v_a_2570_);
lean_dec_ref(v_a_2569_);
lean_dec(v_a_2568_);
lean_dec_ref(v_a_2567_);
lean_dec(v_a_2566_);
lean_dec_ref(v_a_2565_);
lean_dec(v_a_2564_);
lean_dec_ref(v_a_2563_);
lean_dec(v_a_2562_);
lean_dec(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_k_2559_);
return v_res_2572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2573_, lean_object* v_vals_2574_, lean_object* v_k_2575_, lean_object* v_miss_2576_, size_t v_i_2577_){
_start:
{
size_t v___x_2582_; uint8_t v___x_2583_; 
v___x_2582_ = lean_array_size(v_keys_2573_);
v___x_2583_ = lean_usize_dec_lt(v_i_2577_, v___x_2582_);
if (v___x_2583_ == 0)
{
lean_inc(v_miss_2576_);
return v_miss_2576_;
}
else
{
lean_object* v_fst_2584_; lean_object* v_snd_2585_; lean_object* v_key_2586_; lean_object* v_fst_2587_; lean_object* v_snd_2588_; uint8_t v___x_2589_; 
v_fst_2584_ = lean_ctor_get(v_k_2575_, 0);
v_snd_2585_ = lean_ctor_get(v_k_2575_, 1);
v_key_2586_ = lean_array_uget_borrowed(v_keys_2573_, v_i_2577_);
v_fst_2587_ = lean_ctor_get(v_key_2586_, 0);
v_snd_2588_ = lean_ctor_get(v_key_2586_, 1);
v___x_2589_ = lean_nat_dec_eq(v_fst_2584_, v_fst_2587_);
if (v___x_2589_ == 0)
{
goto v___jp_2578_;
}
else
{
uint8_t v___x_2590_; 
v___x_2590_ = lean_nat_dec_eq(v_snd_2585_, v_snd_2588_);
if (v___x_2590_ == 0)
{
goto v___jp_2578_;
}
else
{
lean_object* v___x_2591_; lean_object* v___x_2592_; 
v___x_2591_ = lean_array_uget_borrowed(v_vals_2574_, v_i_2577_);
lean_inc(v___x_2591_);
v___x_2592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
return v___x_2592_;
}
}
}
v___jp_2578_:
{
size_t v___x_2579_; size_t v___x_2580_; 
v___x_2579_ = ((size_t)1ULL);
v___x_2580_ = lean_usize_add(v_i_2577_, v___x_2579_);
v_i_2577_ = v___x_2580_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2593_, lean_object* v_vals_2594_, lean_object* v_k_2595_, lean_object* v_miss_2596_, lean_object* v_i_2597_){
_start:
{
size_t v_i_boxed_2598_; lean_object* v_res_2599_; 
v_i_boxed_2598_ = lean_unbox_usize(v_i_2597_);
lean_dec(v_i_2597_);
v_res_2599_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_2593_, v_vals_2594_, v_k_2595_, v_miss_2596_, v_i_boxed_2598_);
lean_dec(v_miss_2596_);
lean_dec_ref(v_k_2595_);
lean_dec_ref(v_vals_2594_);
lean_dec_ref(v_keys_2593_);
return v_res_2599_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(lean_object* v_x_2600_, size_t v_x_2601_, lean_object* v_x_2602_){
_start:
{
if (lean_ptr_tag(v_x_2600_) == 0)
{
lean_object* v_es_2603_; lean_object* v___x_2604_; size_t v___x_2605_; size_t v___x_2606_; lean_object* v_j_2607_; lean_object* v___x_2608_; 
v_es_2603_ = lean_ctor_get(v_x_2600_, 0);
v___x_2604_ = lean_box(2);
v___x_2605_ = ((size_t)31ULL);
v___x_2606_ = lean_usize_land(v_x_2601_, v___x_2605_);
v_j_2607_ = lean_usize_to_nat(v___x_2606_);
v___x_2608_ = lean_array_get_borrowed(v___x_2604_, v_es_2603_, v_j_2607_);
lean_dec(v_j_2607_);
switch(lean_obj_tag(v___x_2608_))
{
case 0:
{
lean_object* v_key_2609_; lean_object* v_val_2610_; lean_object* v_fst_2611_; lean_object* v_snd_2612_; lean_object* v_fst_2613_; lean_object* v_snd_2614_; uint8_t v___x_2615_; 
v_key_2609_ = lean_ctor_get(v___x_2608_, 0);
v_val_2610_ = lean_ctor_get(v___x_2608_, 1);
v_fst_2611_ = lean_ctor_get(v_x_2602_, 0);
v_snd_2612_ = lean_ctor_get(v_x_2602_, 1);
v_fst_2613_ = lean_ctor_get(v_key_2609_, 0);
v_snd_2614_ = lean_ctor_get(v_key_2609_, 1);
v___x_2615_ = lean_nat_dec_eq(v_fst_2611_, v_fst_2613_);
if (v___x_2615_ == 0)
{
lean_object* v___x_2616_; 
v___x_2616_ = lean_box(0);
return v___x_2616_;
}
else
{
uint8_t v___x_2617_; 
v___x_2617_ = lean_nat_dec_eq(v_snd_2612_, v_snd_2614_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; 
v___x_2618_ = lean_box(0);
return v___x_2618_;
}
else
{
lean_object* v___x_2619_; 
lean_inc(v_val_2610_);
v___x_2619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2619_, 0, v_val_2610_);
return v___x_2619_;
}
}
}
case 1:
{
lean_object* v_node_2620_; size_t v___x_2621_; size_t v___x_2622_; 
v_node_2620_ = lean_ctor_get(v___x_2608_, 0);
v___x_2621_ = ((size_t)5ULL);
v___x_2622_ = lean_usize_shift_right(v_x_2601_, v___x_2621_);
v_x_2600_ = v_node_2620_;
v_x_2601_ = v___x_2622_;
goto _start;
}
case 2:
{
lean_object* v___x_2624_; 
v___x_2624_ = lean_box(0);
return v___x_2624_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2625_; lean_object* v_vs_2626_; lean_object* v___x_2627_; size_t v_i_2628_; lean_object* v___x_2629_; 
v_ks_2625_ = lean_ctor_get(v_x_2600_, 0);
v_vs_2626_ = lean_ctor_get(v_x_2600_, 1);
v___x_2627_ = lean_box(0);
v_i_2628_ = ((size_t)0ULL);
v___x_2629_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_ks_2625_, v_vs_2626_, v_x_2602_, v___x_2627_, v_i_2628_);
return v___x_2629_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg___boxed(lean_object* v_x_2630_, lean_object* v_x_2631_, lean_object* v_x_2632_){
_start:
{
size_t v_x_3342__boxed_2633_; lean_object* v_res_2634_; 
v_x_3342__boxed_2633_ = lean_unbox_usize(v_x_2631_);
lean_dec(v_x_2631_);
v_res_2634_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_2630_, v_x_3342__boxed_2633_, v_x_2632_);
lean_dec_ref(v_x_2632_);
lean_dec_ref(v_x_2630_);
return v_res_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(lean_object* v_x_2635_, lean_object* v_x_2636_){
_start:
{
lean_object* v_fst_2637_; lean_object* v_snd_2638_; uint64_t v___x_2639_; uint64_t v___x_2640_; uint64_t v___x_2641_; size_t v___x_2642_; lean_object* v___x_2643_; 
v_fst_2637_ = lean_ctor_get(v_x_2636_, 0);
v_snd_2638_ = lean_ctor_get(v_x_2636_, 1);
v___x_2639_ = lean_uint64_of_nat(v_fst_2637_);
v___x_2640_ = lean_uint64_of_nat(v_snd_2638_);
v___x_2641_ = lean_uint64_mix_hash(v___x_2639_, v___x_2640_);
v___x_2642_ = lean_uint64_to_usize(v___x_2641_);
v___x_2643_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_2635_, v___x_2642_, v_x_2636_);
return v___x_2643_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg___boxed(lean_object* v_x_2644_, lean_object* v_x_2645_){
_start:
{
lean_object* v_res_2646_; 
v_res_2646_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_2644_, v_x_2645_);
lean_dec_ref(v_x_2645_);
lean_dec_ref(v_x_2644_);
return v_res_2646_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(lean_object* v_u_2647_, lean_object* v_v_2648_, lean_object* v_k_2649_, lean_object* v_as_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_){
_start:
{
if (!lean_is_scalar(v_as_2650_))
{
lean_object* v_head_2665_; lean_object* v_tail_2666_; lean_object* v_fst_2667_; lean_object* v_snd_2668_; lean_object* v___y_2669_; uint8_t v___y_2670_; 
v_head_2665_ = lean_ctor_get(v_as_2650_, 0);
lean_inc(v_head_2665_);
v_tail_2666_ = lean_ctor_get(v_as_2650_, 1);
lean_inc(v_tail_2666_);
lean_dec_ref_known(v_as_2650_, 2);
v_fst_2667_ = lean_ctor_get(v_head_2665_, 0);
lean_inc(v_fst_2667_);
v_snd_2668_ = lean_ctor_get(v_head_2665_, 1);
lean_inc(v_snd_2668_);
lean_dec(v_head_2665_);
lean_inc(v_v_2648_);
lean_inc(v_u_2647_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_2647_, v_v_2648_, v_k_2649_, v_fst_2667_, v_snd_2668_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_, v___y_2656_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
lean_dec(v___y_2669_);
v_as_2650_ = v_tail_2666_;
goto _start;
}
else
{
lean_dec(v_tail_2666_);
lean_dec(v_v_2648_);
lean_dec(v_u_2647_);
struct lean_results_1 _res = {v___y_2669_, v___y_2670_};
return _res;
}
}
else
{
lean_object* v___x_2663_; uint8_t v_tag_2664_; 
lean_dec(v_v_2648_);
lean_dec(v_u_2647_);
v___x_2663_ = lean_box(0);
v_tag_2664_ = 0;
struct lean_results_1 _res = {v___x_2663_, v_tag_2664_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1___boxed(lean_object* v_u_2673_, lean_object* v_v_2674_, lean_object* v_k_2675_, lean_object* v_as_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
lean_object* v_res_2689_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_2673_, v_v_2674_, v_k_2675_, v_as_2676_, v___y_2677_, v___y_2678_, v___y_2679_, v___y_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_);
v_res_2689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2689_, 0, _res.v0);
}
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
lean_dec(v___y_2685_);
lean_dec_ref(v___y_2684_);
lean_dec(v___y_2683_);
lean_dec_ref(v___y_2682_);
lean_dec(v___y_2681_);
lean_dec_ref(v___y_2680_);
lean_dec(v___y_2679_);
lean_dec(v___y_2678_);
lean_dec(v___y_2677_);
lean_dec_ref(v_k_2675_);
return v_res_2689_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(lean_object* v_u_2690_, lean_object* v_v_2691_, lean_object* v_k_2692_, lean_object* v_as_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_){
_start:
{
if (!lean_is_scalar(v_as_2693_))
{
lean_object* v_head_2708_; lean_object* v_tail_2709_; lean_object* v_fst_2710_; lean_object* v_snd_2711_; lean_object* v___y_2712_; uint8_t v___y_2713_; 
v_head_2708_ = lean_ctor_get(v_as_2693_, 0);
lean_inc(v_head_2708_);
v_tail_2709_ = lean_ctor_get(v_as_2693_, 1);
lean_inc(v_tail_2709_);
lean_dec_ref_known(v_as_2693_, 2);
v_fst_2710_ = lean_ctor_get(v_head_2708_, 0);
lean_inc(v_fst_2710_);
v_snd_2711_ = lean_ctor_get(v_head_2708_, 1);
lean_inc(v_snd_2711_);
lean_dec(v_head_2708_);
lean_inc(v_v_2691_);
lean_inc(v_u_2690_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_2690_, v_v_2691_, v_k_2692_, v_fst_2710_, v_snd_2711_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_);
v___y_2712_ = _res.v0;
v___y_2713_ = _res.v1;
}
if (v___y_2713_ == 0)
{
lean_dec(v___y_2712_);
v_as_2693_ = v_tail_2709_;
goto _start;
}
else
{
lean_dec(v_tail_2709_);
lean_dec(v_v_2691_);
lean_dec(v_u_2690_);
struct lean_results_1 _res = {v___y_2712_, v___y_2713_};
return _res;
}
}
else
{
lean_object* v___x_2706_; uint8_t v_tag_2707_; 
lean_dec(v_v_2691_);
lean_dec(v_u_2690_);
v___x_2706_ = lean_box(0);
v_tag_2707_ = 0;
struct lean_results_1 _res = {v___x_2706_, v_tag_2707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2___boxed(lean_object* v_u_2716_, lean_object* v_v_2717_, lean_object* v_k_2718_, lean_object* v_as_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_){
_start:
{
lean_object* v_res_2732_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_2716_, v_v_2717_, v_k_2718_, v_as_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_);
v_res_2732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2732_, 0, _res.v0);
}
lean_dec(v___y_2730_);
lean_dec_ref(v___y_2729_);
lean_dec(v___y_2728_);
lean_dec_ref(v___y_2727_);
lean_dec(v___y_2726_);
lean_dec_ref(v___y_2725_);
lean_dec(v___y_2724_);
lean_dec_ref(v___y_2723_);
lean_dec(v___y_2722_);
lean_dec(v___y_2721_);
lean_dec(v___y_2720_);
lean_dec_ref(v_k_2718_);
return v_res_2732_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(lean_object* v_u_2733_, lean_object* v_v_2734_, lean_object* v_k_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_){
_start:
{
lean_object* v___y_2762_; uint8_t v___y_2763_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2736_, v_a_2737_, v_a_2745_);
v___y_2762_ = _res.v0;
v___y_2763_ = _res.v1;
}
if (v___y_2763_ == 0)
{
lean_object* v_cnstrsOf_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; 
v_cnstrsOf_2764_ = lean_ctor_get(v___y_2762_, 4);
lean_inc_ref(v_cnstrsOf_2764_);
lean_dec(v___y_2762_);
lean_inc(v_v_2734_);
lean_inc(v_u_2733_);
v___x_2765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2765_, 0, v_u_2733_);
lean_ctor_set(v___x_2765_, 1, v_v_2734_);
v___x_2766_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_2764_, v___x_2765_);
lean_dec_ref_known(v___x_2765_, 2);
lean_dec_ref(v_cnstrsOf_2764_);
if (lean_obj_tag(v___x_2766_) == 1)
{
lean_object* v_val_2767_; lean_object* v___y_2768_; uint8_t v___y_2769_; 
v_val_2767_ = lean_ctor_get(v___x_2766_, 0);
lean_inc(v_val_2767_);
lean_dec_ref_known(v___x_2766_, 1);
lean_inc(v_v_2734_);
lean_inc(v_u_2733_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_2733_, v_v_2734_, v_k_2735_, v_val_2767_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_);
v___y_2768_ = _res.v0;
v___y_2769_ = _res.v1;
}
if (v___y_2769_ == 0)
{
lean_dec(v___y_2768_);
goto v___jp_2748_;
}
else
{
lean_dec(v_v_2734_);
lean_dec(v_u_2733_);
struct lean_results_1 _res = {v___y_2768_, v___y_2769_};
return _res;
}
}
else
{
lean_dec(v___x_2766_);
goto v___jp_2748_;
}
}
else
{
uint8_t v_tag_2770_; 
lean_dec(v_v_2734_);
lean_dec(v_u_2733_);
v_tag_2770_ = 1;
struct lean_results_1 _res = {v___y_2762_, v_tag_2770_};
return _res;
}
v___jp_2748_:
{
lean_object* v___y_2749_; uint8_t v___y_2750_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2736_, v_a_2737_, v_a_2745_);
v___y_2749_ = _res.v0;
v___y_2750_ = _res.v1;
}
if (v___y_2750_ == 0)
{
lean_object* v_cnstrsOf_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; 
v_cnstrsOf_2751_ = lean_ctor_get(v___y_2749_, 4);
lean_inc_ref(v_cnstrsOf_2751_);
lean_dec(v___y_2749_);
lean_inc(v_u_2733_);
lean_inc(v_v_2734_);
v___x_2752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2752_, 0, v_v_2734_);
lean_ctor_set(v___x_2752_, 1, v_u_2733_);
v___x_2753_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_2751_, v___x_2752_);
lean_dec_ref_known(v___x_2752_, 2);
lean_dec_ref(v_cnstrsOf_2751_);
if (lean_obj_tag(v___x_2753_) == 1)
{
lean_object* v_val_2754_; lean_object* v___y_2755_; uint8_t v___y_2756_; 
v_val_2754_ = lean_ctor_get(v___x_2753_, 0);
lean_inc(v_val_2754_);
lean_dec_ref_known(v___x_2753_, 1);
lean_inc(v_v_2734_);
lean_inc(v_u_2733_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_2733_, v_v_2734_, v_k_2735_, v_val_2754_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_);
v___y_2755_ = _res.v0;
v___y_2756_ = _res.v1;
}
if (v___y_2756_ == 0)
{
lean_dec(v___y_2755_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_2733_, v_v_2734_, v_k_2735_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_);
}
else
{
lean_dec(v_v_2734_);
lean_dec(v_u_2733_);
struct lean_results_1 _res = {v___y_2755_, v___y_2756_};
return _res;
}
}
else
{
lean_dec(v___x_2753_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_2733_, v_v_2734_, v_k_2735_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_);
}
}
else
{
uint8_t v_tag_2761_; 
lean_dec(v_v_2734_);
lean_dec(v_u_2733_);
v_tag_2761_ = 1;
struct lean_results_1 _res = {v___y_2749_, v_tag_2761_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate___boxed(lean_object* v_u_2771_, lean_object* v_v_2772_, lean_object* v_k_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_){
_start:
{
lean_object* v_res_2786_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_2771_, v_v_2772_, v_k_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_, v_a_2784_);
v_res_2786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2786_, 0, _res.v0);
}
lean_dec(v_a_2784_);
lean_dec_ref(v_a_2783_);
lean_dec(v_a_2782_);
lean_dec_ref(v_a_2781_);
lean_dec(v_a_2780_);
lean_dec_ref(v_a_2779_);
lean_dec(v_a_2778_);
lean_dec_ref(v_a_2777_);
lean_dec(v_a_2776_);
lean_dec(v_a_2775_);
lean_dec(v_a_2774_);
lean_dec_ref(v_k_2773_);
return v_res_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(lean_object* v_00_u03b2_2787_, lean_object* v_x_2788_, lean_object* v_x_2789_){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_2788_, v_x_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___boxed(lean_object* v_00_u03b2_2791_, lean_object* v_x_2792_, lean_object* v_x_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(v_00_u03b2_2791_, v_x_2792_, v_x_2793_);
lean_dec_ref(v_x_2793_);
lean_dec_ref(v_x_2792_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(lean_object* v_00_u03b2_2795_, lean_object* v_x_2796_, size_t v_x_2797_, lean_object* v_x_2798_){
_start:
{
lean_object* v___x_2799_; 
v___x_2799_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_2796_, v_x_2797_, v_x_2798_);
return v___x_2799_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2800_, lean_object* v_x_2801_, lean_object* v_x_2802_, lean_object* v_x_2803_){
_start:
{
size_t v_x_3610__boxed_2804_; lean_object* v_res_2805_; 
v_x_3610__boxed_2804_ = lean_unbox_usize(v_x_2802_);
lean_dec(v_x_2802_);
v_res_2805_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(v_00_u03b2_2800_, v_x_2801_, v_x_3610__boxed_2804_, v_x_2803_);
lean_dec_ref(v_x_2803_);
lean_dec_ref(v_x_2801_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2806_, lean_object* v_keys_2807_, lean_object* v_vals_2808_, lean_object* v_heq_2809_, lean_object* v_k_2810_, lean_object* v_miss_2811_, size_t v_i_2812_){
_start:
{
lean_object* v___x_2813_; 
v___x_2813_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_2807_, v_vals_2808_, v_k_2810_, v_miss_2811_, v_i_2812_);
return v___x_2813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2814_, lean_object* v_keys_2815_, lean_object* v_vals_2816_, lean_object* v_heq_2817_, lean_object* v_k_2818_, lean_object* v_miss_2819_, lean_object* v_i_2820_){
_start:
{
size_t v_i_boxed_2821_; lean_object* v_res_2822_; 
v_i_boxed_2821_ = lean_unbox_usize(v_i_2820_);
lean_dec(v_i_2820_);
v_res_2822_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(v_00_u03b2_2814_, v_keys_2815_, v_vals_2816_, v_heq_2817_, v_k_2818_, v_miss_2819_, v_i_boxed_2821_);
lean_dec(v_miss_2819_);
lean_dec_ref(v_k_2818_);
lean_dec_ref(v_vals_2816_);
lean_dec_ref(v_keys_2815_);
return v_res_2822_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_x_2823_, lean_object* v_x_2824_, lean_object* v_x_2825_, lean_object* v_x_2826_){
_start:
{
lean_object* v_ks_2827_; lean_object* v_vs_2828_; lean_object* v___x_2830_; uint8_t v_isShared_2831_; uint8_t v_isSharedCheck_2852_; 
v_ks_2827_ = lean_ctor_get(v_x_2823_, 0);
v_vs_2828_ = lean_ctor_get(v_x_2823_, 1);
v_isSharedCheck_2852_ = !lean_is_exclusive(v_x_2823_);
if (v_isSharedCheck_2852_ == 0)
{
v___x_2830_ = v_x_2823_;
v_isShared_2831_ = v_isSharedCheck_2852_;
goto v_resetjp_2829_;
}
else
{
lean_inc(v_vs_2828_);
lean_inc(v_ks_2827_);
lean_dec(v_x_2823_);
v___x_2830_ = lean_box(0);
v_isShared_2831_ = v_isSharedCheck_2852_;
goto v_resetjp_2829_;
}
v_resetjp_2829_:
{
lean_object* v___x_2832_; uint8_t v___x_2833_; 
v___x_2832_ = lean_array_get_size(v_ks_2827_);
v___x_2833_ = lean_nat_dec_lt(v_x_2824_, v___x_2832_);
if (v___x_2833_ == 0)
{
lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2837_; 
lean_dec(v_x_2824_);
v___x_2834_ = lean_array_push(v_ks_2827_, v_x_2825_);
v___x_2835_ = lean_array_push(v_vs_2828_, v_x_2826_);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 1, v___x_2835_);
lean_ctor_set(v___x_2830_, 0, v___x_2834_);
v___x_2837_ = v___x_2830_;
goto v_reusejp_2836_;
}
else
{
lean_object* v_reuseFailAlloc_2838_; 
v_reuseFailAlloc_2838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2838_, 0, v___x_2834_);
lean_ctor_set(v_reuseFailAlloc_2838_, 1, v___x_2835_);
v___x_2837_ = v_reuseFailAlloc_2838_;
goto v_reusejp_2836_;
}
v_reusejp_2836_:
{
return v___x_2837_;
}
}
else
{
lean_object* v_k_x27_2839_; uint8_t v___x_2840_; 
v_k_x27_2839_ = lean_array_fget_borrowed(v_ks_2827_, v_x_2824_);
v___x_2840_ = lean_int_dec_eq(v_x_2825_, v_k_x27_2839_);
if (v___x_2840_ == 0)
{
lean_object* v___x_2842_; 
if (v_isShared_2831_ == 0)
{
v___x_2842_ = v___x_2830_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v_ks_2827_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_vs_2828_);
v___x_2842_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; 
v___x_2843_ = lean_unsigned_to_nat(1u);
v___x_2844_ = lean_nat_add(v_x_2824_, v___x_2843_);
lean_dec(v_x_2824_);
v_x_2823_ = v___x_2842_;
v_x_2824_ = v___x_2844_;
goto _start;
}
}
else
{
lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2850_; 
v___x_2847_ = lean_array_fset(v_ks_2827_, v_x_2824_, v_x_2825_);
v___x_2848_ = lean_array_fset(v_vs_2828_, v_x_2824_, v_x_2826_);
lean_dec(v_x_2824_);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 1, v___x_2848_);
lean_ctor_set(v___x_2830_, 0, v___x_2847_);
v___x_2850_ = v___x_2830_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v___x_2847_);
lean_ctor_set(v_reuseFailAlloc_2851_, 1, v___x_2848_);
v___x_2850_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
return v___x_2850_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(lean_object* v_n_2853_, lean_object* v_k_2854_, lean_object* v_v_2855_){
_start:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2856_ = lean_unsigned_to_nat(0u);
v___x_2857_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_n_2853_, v___x_2856_, v_k_2854_, v_v_2855_);
return v___x_2857_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_2858_; lean_object* v_intZero_2859_; 
v_natZero_2858_ = lean_unsigned_to_nat(0u);
v_intZero_2859_ = lean_nat_to_int(v_natZero_2858_);
return v_intZero_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(lean_object* v_x_2860_, size_t v_x_2861_, size_t v_x_2862_, lean_object* v_x_2863_, lean_object* v_x_2864_){
_start:
{
if (lean_ptr_tag(v_x_2860_) == 0)
{
lean_object* v_es_2865_; size_t v___x_2866_; size_t v___x_2867_; lean_object* v_j_2868_; lean_object* v___x_2869_; uint8_t v___x_2870_; 
v_es_2865_ = lean_ctor_get(v_x_2860_, 0);
v___x_2866_ = ((size_t)31ULL);
v___x_2867_ = lean_usize_land(v_x_2861_, v___x_2866_);
v_j_2868_ = lean_usize_to_nat(v___x_2867_);
v___x_2869_ = lean_array_get_size(v_es_2865_);
v___x_2870_ = lean_nat_dec_lt(v_j_2868_, v___x_2869_);
if (v___x_2870_ == 0)
{
lean_dec(v_j_2868_);
lean_dec(v_x_2864_);
lean_dec(v_x_2863_);
return v_x_2860_;
}
else
{
lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2910_; 
lean_inc_ref(v_es_2865_);
v_isSharedCheck_2910_ = !lean_is_exclusive(v_x_2860_);
if (v_isSharedCheck_2910_ == 0)
{
lean_object* v_unused_2911_; 
v_unused_2911_ = lean_ctor_get(v_x_2860_, 0);
lean_dec(v_unused_2911_);
v___x_2872_ = v_x_2860_;
v_isShared_2873_ = v_isSharedCheck_2910_;
goto v_resetjp_2871_;
}
else
{
lean_dec(v_x_2860_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2910_;
goto v_resetjp_2871_;
}
v_resetjp_2871_:
{
lean_object* v_xs_2874_; lean_object* v_v_2875_; lean_object* v___x_2876_; lean_object* v_xs_x27_2877_; lean_object* v___y_2879_; 
v_xs_2874_ = lean_ensure_exclusive_array(v_es_2865_);
v_v_2875_ = lean_array_fget_borrowed(v_xs_2874_, v_j_2868_);
v___x_2876_ = lean_box(0);
v_xs_x27_2877_ = lean_array_fset_exclusive_no_dec(v_xs_2874_, v_j_2868_, v___x_2876_);
switch(lean_obj_tag(v_v_2875_))
{
case 0:
{
lean_object* v_key_2884_; lean_object* v_val_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2895_; 
v_key_2884_ = lean_ctor_get(v_v_2875_, 0);
v_val_2885_ = lean_ctor_get(v_v_2875_, 1);
v_isSharedCheck_2895_ = !lean_is_exclusive(v_v_2875_);
if (v_isSharedCheck_2895_ == 0)
{
v___x_2887_ = v_v_2875_;
v_isShared_2888_ = v_isSharedCheck_2895_;
goto v_resetjp_2886_;
}
else
{
lean_inc(v_val_2885_);
lean_inc(v_key_2884_);
lean_dec(v_v_2875_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2895_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
uint8_t v___x_2889_; 
v___x_2889_ = lean_int_dec_eq(v_x_2863_, v_key_2884_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; 
lean_del_object(v___x_2887_);
v___x_2890_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2884_, v_val_2885_, v_x_2863_, v_x_2864_);
v___x_2891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2890_);
v___y_2879_ = v___x_2891_;
goto v___jp_2878_;
}
else
{
lean_object* v___x_2893_; 
lean_dec(v_val_2885_);
lean_dec(v_key_2884_);
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 1, v_x_2864_);
lean_ctor_set(v___x_2887_, 0, v_x_2863_);
v___x_2893_ = v___x_2887_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v_x_2863_);
lean_ctor_set(v_reuseFailAlloc_2894_, 1, v_x_2864_);
v___x_2893_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2892_;
}
v_reusejp_2892_:
{
v___y_2879_ = v___x_2893_;
goto v___jp_2878_;
}
}
}
}
case 1:
{
lean_object* v_node_2896_; lean_object* v___x_2898_; uint8_t v_isShared_2899_; uint8_t v_isSharedCheck_2908_; 
v_node_2896_ = lean_ctor_get(v_v_2875_, 0);
v_isSharedCheck_2908_ = !lean_is_exclusive(v_v_2875_);
if (v_isSharedCheck_2908_ == 0)
{
v___x_2898_ = v_v_2875_;
v_isShared_2899_ = v_isSharedCheck_2908_;
goto v_resetjp_2897_;
}
else
{
lean_inc(v_node_2896_);
lean_dec(v_v_2875_);
v___x_2898_ = lean_box(0);
v_isShared_2899_ = v_isSharedCheck_2908_;
goto v_resetjp_2897_;
}
v_resetjp_2897_:
{
size_t v___x_2900_; size_t v___x_2901_; size_t v___x_2902_; size_t v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2906_; 
v___x_2900_ = ((size_t)5ULL);
v___x_2901_ = lean_usize_shift_right(v_x_2861_, v___x_2900_);
v___x_2902_ = ((size_t)1ULL);
v___x_2903_ = lean_usize_add(v_x_2862_, v___x_2902_);
v___x_2904_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_node_2896_, v___x_2901_, v___x_2903_, v_x_2863_, v_x_2864_);
if (v_isShared_2899_ == 0)
{
lean_ctor_set(v___x_2898_, 0, v___x_2904_);
v___x_2906_ = v___x_2898_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v___x_2904_);
v___x_2906_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
v___y_2879_ = v___x_2906_;
goto v___jp_2878_;
}
}
}
case 2:
{
lean_object* v___x_2909_; 
v___x_2909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2909_, 0, v_x_2863_);
lean_ctor_set(v___x_2909_, 1, v_x_2864_);
v___y_2879_ = v___x_2909_;
goto v___jp_2878_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2878_:
{
lean_object* v___x_2880_; lean_object* v___x_2882_; 
v___x_2880_ = lean_array_fset(v_xs_x27_2877_, v_j_2868_, v___y_2879_);
lean_dec(v_j_2868_);
if (v_isShared_2873_ == 0)
{
lean_ctor_set(v___x_2872_, 0, v___x_2880_);
v___x_2882_ = v___x_2872_;
goto v_reusejp_2881_;
}
else
{
lean_object* v_reuseFailAlloc_2883_; 
v_reuseFailAlloc_2883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2883_, 0, v___x_2880_);
v___x_2882_ = v_reuseFailAlloc_2883_;
goto v_reusejp_2881_;
}
v_reusejp_2881_:
{
return v___x_2882_;
}
}
}
}
}
else
{
lean_object* v_ks_2912_; lean_object* v_vs_2913_; lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_2931_; 
v_ks_2912_ = lean_ctor_get(v_x_2860_, 0);
v_vs_2913_ = lean_ctor_get(v_x_2860_, 1);
v_isSharedCheck_2931_ = !lean_is_exclusive(v_x_2860_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2915_ = v_x_2860_;
v_isShared_2916_ = v_isSharedCheck_2931_;
goto v_resetjp_2914_;
}
else
{
lean_inc(v_vs_2913_);
lean_inc(v_ks_2912_);
lean_dec(v_x_2860_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_2931_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
lean_object* v___x_2918_; 
if (v_isShared_2916_ == 0)
{
v___x_2918_ = v___x_2915_;
goto v_reusejp_2917_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v_ks_2912_);
lean_ctor_set(v_reuseFailAlloc_2930_, 1, v_vs_2913_);
v___x_2918_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2917_;
}
v_reusejp_2917_:
{
lean_object* v_newNode_2919_; size_t v___x_2920_; uint8_t v___x_2921_; 
v_newNode_2919_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v___x_2918_, v_x_2863_, v_x_2864_);
v___x_2920_ = ((size_t)7ULL);
v___x_2921_ = lean_usize_dec_le(v___x_2920_, v_x_2862_);
if (v___x_2921_ == 0)
{
lean_object* v___x_2922_; lean_object* v___x_2923_; uint8_t v___x_2924_; 
v___x_2922_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2919_);
v___x_2923_ = lean_unsigned_to_nat(4u);
v___x_2924_ = lean_nat_dec_lt(v___x_2922_, v___x_2923_);
lean_dec(v___x_2922_);
if (v___x_2924_ == 0)
{
lean_object* v_ks_2925_; lean_object* v_vs_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; 
v_ks_2925_ = lean_ctor_get(v_newNode_2919_, 0);
lean_inc_ref(v_ks_2925_);
v_vs_2926_ = lean_ctor_get(v_newNode_2919_, 1);
lean_inc_ref(v_vs_2926_);
lean_dec_ref(v_newNode_2919_);
v___x_2927_ = lean_unsigned_to_nat(0u);
v___x_2928_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0);
v___x_2929_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_x_2862_, v_ks_2925_, v_vs_2926_, v___x_2927_, v___x_2928_);
lean_dec_ref(v_vs_2926_);
lean_dec_ref(v_ks_2925_);
return v___x_2929_;
}
else
{
return v_newNode_2919_;
}
}
else
{
return v_newNode_2919_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(size_t v_depth_2932_, lean_object* v_keys_2933_, lean_object* v_vals_2934_, lean_object* v_i_2935_, lean_object* v_entries_2936_){
_start:
{
lean_object* v___x_2937_; uint8_t v___x_2938_; 
v___x_2937_ = lean_array_get_size(v_keys_2933_);
v___x_2938_ = lean_nat_dec_lt(v_i_2935_, v___x_2937_);
if (v___x_2938_ == 0)
{
lean_dec(v_i_2935_);
return v_entries_2936_;
}
else
{
lean_object* v_k_2939_; lean_object* v_v_2940_; uint64_t v___y_2942_; lean_object* v_intZero_2953_; uint8_t v_isNeg_2954_; 
v_k_2939_ = lean_array_fget_borrowed(v_keys_2933_, v_i_2935_);
v_v_2940_ = lean_array_fget_borrowed(v_vals_2934_, v_i_2935_);
v_intZero_2953_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_2954_ = lean_int_dec_lt(v_k_2939_, v_intZero_2953_);
if (v_isNeg_2954_ == 0)
{
lean_object* v_a_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; uint64_t v___x_2958_; 
v_a_2955_ = lean_nat_abs(v_k_2939_);
v___x_2956_ = lean_unsigned_to_nat(2u);
v___x_2957_ = lean_nat_mul(v___x_2956_, v_a_2955_);
lean_dec(v_a_2955_);
v___x_2958_ = lean_uint64_of_nat(v___x_2957_);
lean_dec(v___x_2957_);
v___y_2942_ = v___x_2958_;
goto v___jp_2941_;
}
else
{
lean_object* v_abs_2959_; lean_object* v_one_2960_; lean_object* v_a_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; uint64_t v___x_2965_; 
v_abs_2959_ = lean_nat_abs(v_k_2939_);
v_one_2960_ = lean_unsigned_to_nat(1u);
v_a_2961_ = lean_nat_sub(v_abs_2959_, v_one_2960_);
lean_dec(v_abs_2959_);
v___x_2962_ = lean_unsigned_to_nat(2u);
v___x_2963_ = lean_nat_mul(v___x_2962_, v_a_2961_);
lean_dec(v_a_2961_);
v___x_2964_ = lean_nat_add(v___x_2963_, v_one_2960_);
lean_dec(v___x_2963_);
v___x_2965_ = lean_uint64_of_nat(v___x_2964_);
lean_dec(v___x_2964_);
v___y_2942_ = v___x_2965_;
goto v___jp_2941_;
}
v___jp_2941_:
{
size_t v_h_2943_; size_t v___x_2944_; lean_object* v___x_2945_; size_t v___x_2946_; size_t v___x_2947_; size_t v___x_2948_; size_t v_h_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; 
v_h_2943_ = lean_uint64_to_usize(v___y_2942_);
v___x_2944_ = ((size_t)5ULL);
v___x_2945_ = lean_unsigned_to_nat(1u);
v___x_2946_ = ((size_t)1ULL);
v___x_2947_ = lean_usize_sub(v_depth_2932_, v___x_2946_);
v___x_2948_ = lean_usize_mul(v___x_2944_, v___x_2947_);
v_h_2949_ = lean_usize_shift_right(v_h_2943_, v___x_2948_);
v___x_2950_ = lean_nat_add(v_i_2935_, v___x_2945_);
lean_dec(v_i_2935_);
lean_inc(v_v_2940_);
lean_inc(v_k_2939_);
v___x_2951_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_entries_2936_, v_h_2949_, v_depth_2932_, v_k_2939_, v_v_2940_);
v_i_2935_ = v___x_2950_;
v_entries_2936_ = v___x_2951_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_2966_, lean_object* v_keys_2967_, lean_object* v_vals_2968_, lean_object* v_i_2969_, lean_object* v_entries_2970_){
_start:
{
size_t v_depth_boxed_2971_; lean_object* v_res_2972_; 
v_depth_boxed_2971_ = lean_unbox_usize(v_depth_2966_);
lean_dec(v_depth_2966_);
v_res_2972_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_boxed_2971_, v_keys_2967_, v_vals_2968_, v_i_2969_, v_entries_2970_);
lean_dec_ref(v_vals_2968_);
lean_dec_ref(v_keys_2967_);
return v_res_2972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg___boxed(lean_object* v_x_2973_, lean_object* v_x_2974_, lean_object* v_x_2975_, lean_object* v_x_2976_, lean_object* v_x_2977_){
_start:
{
size_t v_x_11977__boxed_2978_; size_t v_x_11978__boxed_2979_; lean_object* v_res_2980_; 
v_x_11977__boxed_2978_ = lean_unbox_usize(v_x_2974_);
lean_dec(v_x_2974_);
v_x_11978__boxed_2979_ = lean_unbox_usize(v_x_2975_);
lean_dec(v_x_2975_);
v_res_2980_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_2973_, v_x_11977__boxed_2978_, v_x_11978__boxed_2979_, v_x_2976_, v_x_2977_);
return v_res_2980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(lean_object* v_x_2981_, lean_object* v_x_2982_, lean_object* v_x_2983_){
_start:
{
uint64_t v___y_2985_; lean_object* v_intZero_2989_; uint8_t v_isNeg_2990_; 
v_intZero_2989_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_2990_ = lean_int_dec_lt(v_x_2982_, v_intZero_2989_);
if (v_isNeg_2990_ == 0)
{
lean_object* v_a_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; uint64_t v___x_2994_; 
v_a_2991_ = lean_nat_abs(v_x_2982_);
v___x_2992_ = lean_unsigned_to_nat(2u);
v___x_2993_ = lean_nat_mul(v___x_2992_, v_a_2991_);
lean_dec(v_a_2991_);
v___x_2994_ = lean_uint64_of_nat(v___x_2993_);
lean_dec(v___x_2993_);
v___y_2985_ = v___x_2994_;
goto v___jp_2984_;
}
else
{
lean_object* v_abs_2995_; lean_object* v_one_2996_; lean_object* v_a_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; uint64_t v___x_3001_; 
v_abs_2995_ = lean_nat_abs(v_x_2982_);
v_one_2996_ = lean_unsigned_to_nat(1u);
v_a_2997_ = lean_nat_sub(v_abs_2995_, v_one_2996_);
lean_dec(v_abs_2995_);
v___x_2998_ = lean_unsigned_to_nat(2u);
v___x_2999_ = lean_nat_mul(v___x_2998_, v_a_2997_);
lean_dec(v_a_2997_);
v___x_3000_ = lean_nat_add(v___x_2999_, v_one_2996_);
lean_dec(v___x_2999_);
v___x_3001_ = lean_uint64_of_nat(v___x_3000_);
lean_dec(v___x_3000_);
v___y_2985_ = v___x_3001_;
goto v___jp_2984_;
}
v___jp_2984_:
{
size_t v___x_2986_; size_t v___x_2987_; lean_object* v___x_2988_; 
v___x_2986_ = lean_uint64_to_usize(v___y_2985_);
v___x_2987_ = ((size_t)1ULL);
v___x_2988_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_2981_, v___x_2986_, v___x_2987_, v_x_2982_, v_x_2983_);
return v___x_2988_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0(lean_object* v_u_3002_, lean_object* v___y_3003_, lean_object* v_k_3004_, lean_object* v_s_3005_){
_start:
{
lean_object* v_id_3006_; lean_object* v_nodes_3007_; lean_object* v_nodeMap_3008_; lean_object* v_cnstrs_3009_; lean_object* v_cnstrsOf_3010_; lean_object* v_cnstrPeers_3011_; lean_object* v_zero_x3f_3012_; lean_object* v_fixed_3013_; lean_object* v_sources_3014_; lean_object* v_targets_3015_; lean_object* v_proofs_3016_; lean_object* v_propagate_3017_; lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3026_; 
v_id_3006_ = lean_ctor_get(v_s_3005_, 0);
v_nodes_3007_ = lean_ctor_get(v_s_3005_, 1);
v_nodeMap_3008_ = lean_ctor_get(v_s_3005_, 2);
v_cnstrs_3009_ = lean_ctor_get(v_s_3005_, 3);
v_cnstrsOf_3010_ = lean_ctor_get(v_s_3005_, 4);
v_cnstrPeers_3011_ = lean_ctor_get(v_s_3005_, 5);
v_zero_x3f_3012_ = lean_ctor_get(v_s_3005_, 6);
v_fixed_3013_ = lean_ctor_get(v_s_3005_, 7);
v_sources_3014_ = lean_ctor_get(v_s_3005_, 8);
v_targets_3015_ = lean_ctor_get(v_s_3005_, 9);
v_proofs_3016_ = lean_ctor_get(v_s_3005_, 10);
v_propagate_3017_ = lean_ctor_get(v_s_3005_, 11);
v_isSharedCheck_3026_ = !lean_is_exclusive(v_s_3005_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3019_ = v_s_3005_;
v_isShared_3020_ = v_isSharedCheck_3026_;
goto v_resetjp_3018_;
}
else
{
lean_inc(v_propagate_3017_);
lean_inc(v_proofs_3016_);
lean_inc(v_targets_3015_);
lean_inc(v_sources_3014_);
lean_inc(v_fixed_3013_);
lean_inc(v_zero_x3f_3012_);
lean_inc(v_cnstrPeers_3011_);
lean_inc(v_cnstrsOf_3010_);
lean_inc(v_cnstrs_3009_);
lean_inc(v_nodeMap_3008_);
lean_inc(v_nodes_3007_);
lean_inc(v_id_3006_);
lean_dec(v_s_3005_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3026_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3024_; 
v___x_3021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3021_, 0, v_u_3002_);
lean_ctor_set(v___x_3021_, 1, v___y_3003_);
v___x_3022_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_fixed_3013_, v_k_3004_, v___x_3021_);
if (v_isShared_3020_ == 0)
{
lean_ctor_set(v___x_3019_, 7, v___x_3022_);
v___x_3024_ = v___x_3019_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v_id_3006_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_nodes_3007_);
lean_ctor_set(v_reuseFailAlloc_3025_, 2, v_nodeMap_3008_);
lean_ctor_set(v_reuseFailAlloc_3025_, 3, v_cnstrs_3009_);
lean_ctor_set(v_reuseFailAlloc_3025_, 4, v_cnstrsOf_3010_);
lean_ctor_set(v_reuseFailAlloc_3025_, 5, v_cnstrPeers_3011_);
lean_ctor_set(v_reuseFailAlloc_3025_, 6, v_zero_x3f_3012_);
lean_ctor_set(v_reuseFailAlloc_3025_, 7, v___x_3022_);
lean_ctor_set(v_reuseFailAlloc_3025_, 8, v_sources_3014_);
lean_ctor_set(v_reuseFailAlloc_3025_, 9, v_targets_3015_);
lean_ctor_set(v_reuseFailAlloc_3025_, 10, v_proofs_3016_);
lean_ctor_set(v_reuseFailAlloc_3025_, 11, v_propagate_3017_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(lean_object* v_keys_3027_, lean_object* v_vals_3028_, lean_object* v_k_3029_, lean_object* v_miss_3030_, size_t v_i_3031_){
_start:
{
size_t v___x_3032_; uint8_t v___x_3033_; 
v___x_3032_ = lean_array_size(v_keys_3027_);
v___x_3033_ = lean_usize_dec_lt(v_i_3031_, v___x_3032_);
if (v___x_3033_ == 0)
{
lean_inc(v_miss_3030_);
return v_miss_3030_;
}
else
{
lean_object* v_key_3034_; uint8_t v___x_3035_; 
v_key_3034_ = lean_array_uget_borrowed(v_keys_3027_, v_i_3031_);
v___x_3035_ = lean_int_dec_eq(v_k_3029_, v_key_3034_);
if (v___x_3035_ == 0)
{
size_t v___x_3036_; size_t v___x_3037_; 
v___x_3036_ = ((size_t)1ULL);
v___x_3037_ = lean_usize_add(v_i_3031_, v___x_3036_);
v_i_3031_ = v___x_3037_;
goto _start;
}
else
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3039_ = lean_array_uget_borrowed(v_vals_3028_, v_i_3031_);
lean_inc(v___x_3039_);
v___x_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3039_);
return v___x_3040_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_keys_3041_, lean_object* v_vals_3042_, lean_object* v_k_3043_, lean_object* v_miss_3044_, lean_object* v_i_3045_){
_start:
{
size_t v_i_boxed_3046_; lean_object* v_res_3047_; 
v_i_boxed_3046_ = lean_unbox_usize(v_i_3045_);
lean_dec(v_i_3045_);
v_res_3047_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3041_, v_vals_3042_, v_k_3043_, v_miss_3044_, v_i_boxed_3046_);
lean_dec(v_miss_3044_);
lean_dec(v_k_3043_);
lean_dec_ref(v_vals_3042_);
lean_dec_ref(v_keys_3041_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(lean_object* v_x_3048_, size_t v_x_3049_, lean_object* v_x_3050_){
_start:
{
if (lean_ptr_tag(v_x_3048_) == 0)
{
lean_object* v_es_3051_; lean_object* v___x_3052_; size_t v___x_3053_; size_t v___x_3054_; lean_object* v_j_3055_; lean_object* v___x_3056_; 
v_es_3051_ = lean_ctor_get(v_x_3048_, 0);
v___x_3052_ = lean_box(2);
v___x_3053_ = ((size_t)31ULL);
v___x_3054_ = lean_usize_land(v_x_3049_, v___x_3053_);
v_j_3055_ = lean_usize_to_nat(v___x_3054_);
v___x_3056_ = lean_array_get_borrowed(v___x_3052_, v_es_3051_, v_j_3055_);
lean_dec(v_j_3055_);
switch(lean_obj_tag(v___x_3056_))
{
case 0:
{
lean_object* v_key_3057_; lean_object* v_val_3058_; uint8_t v___x_3059_; 
v_key_3057_ = lean_ctor_get(v___x_3056_, 0);
v_val_3058_ = lean_ctor_get(v___x_3056_, 1);
v___x_3059_ = lean_int_dec_eq(v_x_3050_, v_key_3057_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3060_; 
v___x_3060_ = lean_box(0);
return v___x_3060_;
}
else
{
lean_object* v___x_3061_; 
lean_inc(v_val_3058_);
v___x_3061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3061_, 0, v_val_3058_);
return v___x_3061_;
}
}
case 1:
{
lean_object* v_node_3062_; size_t v___x_3063_; size_t v___x_3064_; 
v_node_3062_ = lean_ctor_get(v___x_3056_, 0);
v___x_3063_ = ((size_t)5ULL);
v___x_3064_ = lean_usize_shift_right(v_x_3049_, v___x_3063_);
v_x_3048_ = v_node_3062_;
v_x_3049_ = v___x_3064_;
goto _start;
}
case 2:
{
lean_object* v___x_3066_; 
v___x_3066_ = lean_box(0);
return v___x_3066_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3067_; lean_object* v_vs_3068_; lean_object* v___x_3069_; size_t v_i_3070_; lean_object* v___x_3071_; 
v_ks_3067_ = lean_ctor_get(v_x_3048_, 0);
v_vs_3068_ = lean_ctor_get(v_x_3048_, 1);
v___x_3069_ = lean_box(0);
v_i_3070_ = ((size_t)0ULL);
v___x_3071_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_ks_3067_, v_vs_3068_, v_x_3050_, v___x_3069_, v_i_3070_);
return v___x_3071_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg___boxed(lean_object* v_x_3072_, lean_object* v_x_3073_, lean_object* v_x_3074_){
_start:
{
size_t v_x_12210__boxed_3075_; lean_object* v_res_3076_; 
v_x_12210__boxed_3075_ = lean_unbox_usize(v_x_3073_);
lean_dec(v_x_3073_);
v_res_3076_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3072_, v_x_12210__boxed_3075_, v_x_3074_);
lean_dec(v_x_3074_);
lean_dec_ref(v_x_3072_);
return v_res_3076_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(lean_object* v_x_3077_, lean_object* v_x_3078_){
_start:
{
uint64_t v___y_3080_; lean_object* v_intZero_3083_; uint8_t v_isNeg_3084_; 
v_intZero_3083_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3084_ = lean_int_dec_lt(v_x_3078_, v_intZero_3083_);
if (v_isNeg_3084_ == 0)
{
lean_object* v_a_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; uint64_t v___x_3088_; 
v_a_3085_ = lean_nat_abs(v_x_3078_);
v___x_3086_ = lean_unsigned_to_nat(2u);
v___x_3087_ = lean_nat_mul(v___x_3086_, v_a_3085_);
lean_dec(v_a_3085_);
v___x_3088_ = lean_uint64_of_nat(v___x_3087_);
lean_dec(v___x_3087_);
v___y_3080_ = v___x_3088_;
goto v___jp_3079_;
}
else
{
lean_object* v_abs_3089_; lean_object* v_one_3090_; lean_object* v_a_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; uint64_t v___x_3095_; 
v_abs_3089_ = lean_nat_abs(v_x_3078_);
v_one_3090_ = lean_unsigned_to_nat(1u);
v_a_3091_ = lean_nat_sub(v_abs_3089_, v_one_3090_);
lean_dec(v_abs_3089_);
v___x_3092_ = lean_unsigned_to_nat(2u);
v___x_3093_ = lean_nat_mul(v___x_3092_, v_a_3091_);
lean_dec(v_a_3091_);
v___x_3094_ = lean_nat_add(v___x_3093_, v_one_3090_);
lean_dec(v___x_3093_);
v___x_3095_ = lean_uint64_of_nat(v___x_3094_);
lean_dec(v___x_3094_);
v___y_3080_ = v___x_3095_;
goto v___jp_3079_;
}
v___jp_3079_:
{
size_t v___x_3081_; lean_object* v___x_3082_; 
v___x_3081_ = lean_uint64_to_usize(v___y_3080_);
v___x_3082_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3077_, v___x_3081_, v_x_3078_);
return v___x_3082_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg___boxed(lean_object* v_x_3096_, lean_object* v_x_3097_){
_start:
{
lean_object* v_res_3098_; 
v_res_3098_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3096_, v_x_3097_);
lean_dec(v_x_3097_);
lean_dec_ref(v_x_3096_);
return v_res_3098_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(lean_object* v_u_3099_, lean_object* v_as_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_){
_start:
{
if (!lean_is_scalar(v_as_3100_))
{
lean_object* v_head_3115_; lean_object* v_tail_3116_; lean_object* v___y_3117_; uint8_t v___y_3118_; 
v_head_3115_ = lean_ctor_get(v_as_3100_, 0);
lean_inc(v_head_3115_);
v_tail_3116_ = lean_ctor_get(v_as_3100_, 1);
lean_inc(v_tail_3116_);
lean_dec_ref_known(v_as_3100_, 2);
lean_inc(v_u_3099_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3099_, v_head_3115_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_);
v___y_3117_ = _res.v0;
v___y_3118_ = _res.v1;
}
if (v___y_3118_ == 0)
{
lean_dec(v___y_3117_);
v_as_3100_ = v_tail_3116_;
goto _start;
}
else
{
lean_dec(v_tail_3116_);
lean_dec(v_u_3099_);
struct lean_results_1 _res = {v___y_3117_, v___y_3118_};
return _res;
}
}
else
{
lean_object* v___x_3113_; uint8_t v_tag_3114_; 
lean_dec(v_u_3099_);
v___x_3113_ = lean_box(0);
v_tag_3114_ = 0;
struct lean_results_1 _res = {v___x_3113_, v_tag_3114_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1___boxed(lean_object* v_u_3121_, lean_object* v_as_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_){
_start:
{
lean_object* v_res_3135_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3121_, v_as_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_);
v_res_3135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3135_, 0, _res.v0);
}
lean_dec(v___y_3133_);
lean_dec_ref(v___y_3132_);
lean_dec(v___y_3131_);
lean_dec_ref(v___y_3130_);
lean_dec(v___y_3129_);
lean_dec_ref(v___y_3128_);
lean_dec(v___y_3127_);
lean_dec_ref(v___y_3126_);
lean_dec(v___y_3125_);
lean_dec(v___y_3124_);
lean_dec(v___y_3123_);
return v_res_3135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(lean_object* v_u_3136_, lean_object* v_z_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_){
_start:
{
lean_object* v___y_3150_; uint8_t v___y_3151_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_3138_, v_a_3139_, v_a_3140_, v_a_3141_, v_a_3142_, v_a_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
v___y_3150_ = _res.v0;
v___y_3151_ = _res.v1;
}
if (v___y_3151_ == 0)
{
uint8_t v___x_3152_; 
v___x_3152_ = lean_unbox(v___y_3150_);
lean_dec(v___y_3150_);
if (v___x_3152_ == 0)
{
lean_object* v___x_3153_; uint8_t v_tag_3154_; 
lean_dec(v_u_3136_);
v___x_3153_ = lean_box(0);
v_tag_3154_ = 0;
struct lean_results_1 _res = {v___x_3153_, v_tag_3154_};
return _res;
}
else
{
lean_object* v___y_3155_; uint8_t v___y_3156_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_3136_, v_z_3137_, v_a_3138_, v_a_3139_, v_a_3147_);
v___y_3155_ = _res.v0;
v___y_3156_ = _res.v1;
}
if (v___y_3156_ == 0)
{
if (lean_obj_tag(v___y_3155_) == 1)
{
lean_object* v_val_3157_; lean_object* v___y_3158_; uint8_t v___y_3159_; 
v_val_3157_ = lean_ctor_get(v___y_3155_, 0);
lean_inc(v_val_3157_);
lean_dec_ref_known(v___y_3155_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_z_3137_, v_u_3136_, v_a_3138_, v_a_3139_, v_a_3147_);
v___y_3158_ = _res.v0;
v___y_3159_ = _res.v1;
}
if (v___y_3159_ == 0)
{
if (lean_obj_tag(v___y_3158_) == 1)
{
lean_object* v_val_3160_; lean_object* v___x_3161_; uint8_t v___x_3162_; 
v_val_3160_ = lean_ctor_get(v___y_3158_, 0);
lean_inc(v_val_3160_);
lean_dec_ref_known(v___y_3158_, 1);
v___x_3161_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_3157_, v_val_3160_);
v___x_3162_ = l_Lean_Meta_Grind_Order_Weight_isZero(v___x_3161_);
lean_dec_ref(v___x_3161_);
if (v___x_3162_ == 0)
{
lean_object* v___x_3163_; uint8_t v_tag_3164_; 
lean_dec(v_val_3157_);
lean_dec(v_u_3136_);
v___x_3163_ = lean_box(0);
v_tag_3164_ = 0;
struct lean_results_1 _res = {v___x_3163_, v_tag_3164_};
return _res;
}
else
{
lean_object* v___y_3165_; uint8_t v___y_3166_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3138_, v_a_3139_, v_a_3147_);
v___y_3165_ = _res.v0;
v___y_3166_ = _res.v1;
}
if (v___y_3166_ == 0)
{
lean_object* v_fixed_3167_; lean_object* v_k_3168_; lean_object* v___y_3170_; lean_object* v___x_3176_; 
v_fixed_3167_ = lean_ctor_get(v___y_3165_, 7);
lean_inc_ref(v_fixed_3167_);
lean_dec(v___y_3165_);
v_k_3168_ = lean_ctor_get(v_val_3157_, 0);
lean_inc(v_k_3168_);
lean_dec(v_val_3157_);
v___x_3176_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_fixed_3167_, v_k_3168_);
lean_dec_ref(v_fixed_3167_);
if (!lean_is_scalar(v___x_3176_))
{
lean_object* v_val_3178_; 
v_val_3178_ = lean_ctor_get(v___x_3176_, 0);
lean_inc(v_val_3178_);
lean_dec_ref_known(v___x_3176_, 1);
v___y_3170_ = v_val_3178_;
goto v___jp_3169_;
}
else
{
lean_object* v___x_3177_; 
v___x_3177_ = lean_box(0);
v___y_3170_ = v___x_3177_;
goto v___jp_3169_;
}
v___jp_3169_:
{
lean_object* v___f_3171_; lean_object* v___y_3172_; uint8_t v___y_3173_; 
lean_inc(v___y_3170_);
lean_inc(v_u_3136_);
v___f_3171_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0), 4, 3);
lean_closure_set(v___f_3171_, 0, v_u_3136_);
lean_closure_set(v___f_3171_, 1, v___y_3170_);
lean_closure_set(v___f_3171_, 2, v_k_3168_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3136_, v___y_3170_, v_a_3138_, v_a_3139_, v_a_3140_, v_a_3141_, v_a_3142_, v_a_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
v___y_3172_ = _res.v0;
v___y_3173_ = _res.v1;
}
if (v___y_3173_ == 0)
{
lean_dec(v___y_3172_);
return l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_3171_, v_a_3138_, v_a_3139_);
}
else
{
lean_dec_ref(v___f_3171_);
struct lean_results_1 _res = {v___y_3172_, v___y_3173_};
return _res;
}
}
}
else
{
uint8_t v_tag_3179_; 
lean_dec(v_val_3157_);
lean_dec(v_u_3136_);
v_tag_3179_ = 1;
struct lean_results_1 _res = {v___y_3165_, v_tag_3179_};
return _res;
}
}
}
else
{
lean_object* v___x_3180_; uint8_t v_tag_3181_; 
lean_dec(v___y_3158_);
lean_dec(v_val_3157_);
lean_dec(v_u_3136_);
v___x_3180_ = lean_box(0);
v_tag_3181_ = 0;
struct lean_results_1 _res = {v___x_3180_, v_tag_3181_};
return _res;
}
}
else
{
uint8_t v_tag_3182_; 
lean_dec(v_val_3157_);
lean_dec(v_u_3136_);
v_tag_3182_ = 1;
struct lean_results_1 _res = {v___y_3158_, v_tag_3182_};
return _res;
}
}
else
{
lean_object* v___x_3183_; uint8_t v_tag_3184_; 
lean_dec(v___y_3155_);
lean_dec(v_u_3136_);
v___x_3183_ = lean_box(0);
v_tag_3184_ = 0;
struct lean_results_1 _res = {v___x_3183_, v_tag_3184_};
return _res;
}
}
else
{
uint8_t v_tag_3185_; 
lean_dec(v_u_3136_);
v_tag_3185_ = 1;
struct lean_results_1 _res = {v___y_3155_, v_tag_3185_};
return _res;
}
}
}
else
{
uint8_t v_tag_3186_; 
lean_dec(v_u_3136_);
v_tag_3186_ = 1;
struct lean_results_1 _res = {v___y_3150_, v_tag_3186_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___boxed(lean_object* v_u_3187_, lean_object* v_z_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_){
_start:
{
lean_object* v_res_3201_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_3187_, v_z_3188_, v_a_3189_, v_a_3190_, v_a_3191_, v_a_3192_, v_a_3193_, v_a_3194_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_);
v_res_3201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3201_, 0, _res.v0);
}
lean_dec(v_a_3199_);
lean_dec_ref(v_a_3198_);
lean_dec(v_a_3197_);
lean_dec_ref(v_a_3196_);
lean_dec(v_a_3195_);
lean_dec_ref(v_a_3194_);
lean_dec(v_a_3193_);
lean_dec_ref(v_a_3192_);
lean_dec(v_a_3191_);
lean_dec(v_a_3190_);
lean_dec(v_a_3189_);
lean_dec(v_z_3188_);
return v_res_3201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0(lean_object* v_00_u03b2_3202_, lean_object* v_x_3203_, lean_object* v_x_3204_, lean_object* v_x_3205_){
_start:
{
lean_object* v___x_3206_; 
v___x_3206_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_x_3203_, v_x_3204_, v_x_3205_);
return v___x_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(lean_object* v_00_u03b2_3207_, lean_object* v_x_3208_, lean_object* v_x_3209_){
_start:
{
lean_object* v___x_3210_; 
v___x_3210_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3208_, v_x_3209_);
return v___x_3210_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___boxed(lean_object* v_00_u03b2_3211_, lean_object* v_x_3212_, lean_object* v_x_3213_){
_start:
{
lean_object* v_res_3214_; 
v_res_3214_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(v_00_u03b2_3211_, v_x_3212_, v_x_3213_);
lean_dec(v_x_3213_);
lean_dec_ref(v_x_3212_);
return v_res_3214_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(lean_object* v_00_u03b2_3215_, lean_object* v_x_3216_, size_t v_x_3217_, size_t v_x_3218_, lean_object* v_x_3219_, lean_object* v_x_3220_){
_start:
{
lean_object* v___x_3221_; 
v___x_3221_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3216_, v_x_3217_, v_x_3218_, v_x_3219_, v_x_3220_);
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3222_, lean_object* v_x_3223_, lean_object* v_x_3224_, lean_object* v_x_3225_, lean_object* v_x_3226_, lean_object* v_x_3227_){
_start:
{
size_t v_x_12455__boxed_3228_; size_t v_x_12456__boxed_3229_; lean_object* v_res_3230_; 
v_x_12455__boxed_3228_ = lean_unbox_usize(v_x_3224_);
lean_dec(v_x_3224_);
v_x_12456__boxed_3229_ = lean_unbox_usize(v_x_3225_);
lean_dec(v_x_3225_);
v_res_3230_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(v_00_u03b2_3222_, v_x_3223_, v_x_12455__boxed_3228_, v_x_12456__boxed_3229_, v_x_3226_, v_x_3227_);
return v_res_3230_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(lean_object* v_00_u03b2_3231_, lean_object* v_x_3232_, size_t v_x_3233_, lean_object* v_x_3234_){
_start:
{
lean_object* v___x_3235_; 
v___x_3235_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3232_, v_x_3233_, v_x_3234_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___boxed(lean_object* v_00_u03b2_3236_, lean_object* v_x_3237_, lean_object* v_x_3238_, lean_object* v_x_3239_){
_start:
{
size_t v_x_12472__boxed_3240_; lean_object* v_res_3241_; 
v_x_12472__boxed_3240_ = lean_unbox_usize(v_x_3238_);
lean_dec(v_x_3238_);
v_res_3241_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(v_00_u03b2_3236_, v_x_3237_, v_x_12472__boxed_3240_, v_x_3239_);
lean_dec(v_x_3239_);
lean_dec_ref(v_x_3237_);
return v_res_3241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3242_, lean_object* v_n_3243_, lean_object* v_k_3244_, lean_object* v_v_3245_){
_start:
{
lean_object* v___x_3246_; 
v___x_3246_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v_n_3243_, v_k_3244_, v_v_3245_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3247_, size_t v_depth_3248_, lean_object* v_keys_3249_, lean_object* v_vals_3250_, lean_object* v_heq_3251_, lean_object* v_i_3252_, lean_object* v_entries_3253_){
_start:
{
lean_object* v___x_3254_; 
v___x_3254_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_3248_, v_keys_3249_, v_vals_3250_, v_i_3252_, v_entries_3253_);
return v___x_3254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3255_, lean_object* v_depth_3256_, lean_object* v_keys_3257_, lean_object* v_vals_3258_, lean_object* v_heq_3259_, lean_object* v_i_3260_, lean_object* v_entries_3261_){
_start:
{
size_t v_depth_boxed_3262_; lean_object* v_res_3263_; 
v_depth_boxed_3262_ = lean_unbox_usize(v_depth_3256_);
lean_dec(v_depth_3256_);
v_res_3263_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(v_00_u03b2_3255_, v_depth_boxed_3262_, v_keys_3257_, v_vals_3258_, v_heq_3259_, v_i_3260_, v_entries_3261_);
lean_dec_ref(v_vals_3258_);
lean_dec_ref(v_keys_3257_);
return v_res_3263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_3264_, lean_object* v_keys_3265_, lean_object* v_vals_3266_, lean_object* v_heq_3267_, lean_object* v_k_3268_, lean_object* v_miss_3269_, size_t v_i_3270_){
_start:
{
lean_object* v___x_3271_; 
v___x_3271_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3265_, v_vals_3266_, v_k_3268_, v_miss_3269_, v_i_3270_);
return v___x_3271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3272_, lean_object* v_keys_3273_, lean_object* v_vals_3274_, lean_object* v_heq_3275_, lean_object* v_k_3276_, lean_object* v_miss_3277_, lean_object* v_i_3278_){
_start:
{
size_t v_i_boxed_3279_; lean_object* v_res_3280_; 
v_i_boxed_3279_ = lean_unbox_usize(v_i_3278_);
lean_dec(v_i_3278_);
v_res_3280_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(v_00_u03b2_3272_, v_keys_3273_, v_vals_3274_, v_heq_3275_, v_k_3276_, v_miss_3277_, v_i_boxed_3279_);
lean_dec(v_miss_3277_);
lean_dec(v_k_3276_);
lean_dec_ref(v_vals_3274_);
lean_dec_ref(v_keys_3273_);
return v_res_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3281_, lean_object* v_x_3282_, lean_object* v_x_3283_, lean_object* v_x_3284_, lean_object* v_x_3285_){
_start:
{
lean_object* v___x_3286_; 
v___x_3286_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_x_3282_, v_x_3283_, v_x_3284_, v_x_3285_);
return v___x_3286_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(lean_object* v_val_3287_, lean_object* v_k_3288_, lean_object* v_u_3289_, lean_object* v_as_x27_3290_, lean_object* v_b_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_){
_start:
{
if (!lean_is_scalar(v_as_x27_3290_))
{
lean_object* v_head_3305_; lean_object* v_tail_3306_; lean_object* v___x_3307_; uint8_t v___x_3308_; 
v_head_3305_ = lean_ctor_get(v_as_x27_3290_, 0);
v_tail_3306_ = lean_ctor_get(v_as_x27_3290_, 1);
v___x_3307_ = lean_box(0);
v___x_3308_ = lean_nat_dec_eq(v_head_3305_, v_val_3287_);
if (v___x_3308_ == 0)
{
lean_object* v___y_3309_; uint8_t v___y_3310_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_val_3287_, v_head_3305_, v___y_3292_, v___y_3293_, v___y_3301_);
v___y_3309_ = _res.v0;
v___y_3310_ = _res.v1;
}
if (v___y_3310_ == 0)
{
if (lean_obj_tag(v___y_3309_) == 1)
{
lean_object* v_val_3311_; lean_object* v___x_3312_; lean_object* v___y_3313_; uint8_t v___y_3314_; 
v_val_3311_ = lean_ctor_get(v___y_3309_, 0);
lean_inc(v_val_3311_);
lean_dec_ref_known(v___y_3309_, 1);
v___x_3312_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_3288_, v_val_3311_);
lean_inc(v_head_3305_);
lean_inc(v_u_3289_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3289_, v_head_3305_, v___x_3312_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_);
v___y_3313_ = _res.v0;
v___y_3314_ = _res.v1;
}
lean_dec_ref(v___x_3312_);
if (v___y_3314_ == 0)
{
lean_dec(v___y_3313_);
v_as_x27_3290_ = v_tail_3306_;
v_b_3291_ = v___x_3307_;
goto _start;
}
else
{
lean_dec(v_u_3289_);
struct lean_results_1 _res = {v___y_3313_, v___y_3314_};
return _res;
}
}
else
{
lean_dec(v___y_3309_);
v_as_x27_3290_ = v_tail_3306_;
v_b_3291_ = v___x_3307_;
goto _start;
}
}
else
{
uint8_t v_tag_3319_; 
lean_dec(v_u_3289_);
v_tag_3319_ = 1;
struct lean_results_1 _res = {v___y_3309_, v_tag_3319_};
return _res;
}
}
else
{
v_as_x27_3290_ = v_tail_3306_;
v_b_3291_ = v___x_3307_;
goto _start;
}
}
else
{
uint8_t v_tag_3304_; 
lean_dec(v_u_3289_);
v_tag_3304_ = 0;
struct lean_results_1 _res = {v_b_3291_, v_tag_3304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_val_3322_ = _args[0];
lean_object* v_k_3323_ = _args[1];
lean_object* v_u_3324_ = _args[2];
lean_object* v_as_x27_3325_ = _args[3];
lean_object* v_b_3326_ = _args[4];
lean_object* v___y_3327_ = _args[5];
lean_object* v___y_3328_ = _args[6];
lean_object* v___y_3329_ = _args[7];
lean_object* v___y_3330_ = _args[8];
lean_object* v___y_3331_ = _args[9];
lean_object* v___y_3332_ = _args[10];
lean_object* v___y_3333_ = _args[11];
lean_object* v___y_3334_ = _args[12];
lean_object* v___y_3335_ = _args[13];
lean_object* v___y_3336_ = _args[14];
lean_object* v___y_3337_ = _args[15];
lean_object* v___y_3338_ = _args[16];
_start:
{
lean_object* v_res_3339_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_3322_, v_k_3323_, v_u_3324_, v_as_x27_3325_, v_b_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_);
v_res_3339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3339_, 0, _res.v0);
}
lean_dec(v___y_3337_);
lean_dec_ref(v___y_3336_);
lean_dec(v___y_3335_);
lean_dec_ref(v___y_3334_);
lean_dec(v___y_3333_);
lean_dec_ref(v___y_3332_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec(v___y_3328_);
lean_dec(v___y_3327_);
lean_dec(v_as_x27_3325_);
lean_dec_ref(v_k_3323_);
lean_dec(v_val_3322_);
return v_res_3339_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(lean_object* v_val_3340_, lean_object* v_k_3341_, lean_object* v_v_3342_, lean_object* v_as_x27_3343_, lean_object* v_b_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_){
_start:
{
if (!lean_is_scalar(v_as_x27_3343_))
{
lean_object* v_head_3358_; lean_object* v_tail_3359_; lean_object* v___x_3360_; uint8_t v___x_3361_; 
v_head_3358_ = lean_ctor_get(v_as_x27_3343_, 0);
v_tail_3359_ = lean_ctor_get(v_as_x27_3343_, 1);
v___x_3360_ = lean_box(0);
v___x_3361_ = lean_nat_dec_eq(v_head_3358_, v_val_3340_);
if (v___x_3361_ == 0)
{
lean_object* v___y_3362_; uint8_t v___y_3363_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_head_3358_, v_val_3340_, v___y_3345_, v___y_3346_, v___y_3354_);
v___y_3362_ = _res.v0;
v___y_3363_ = _res.v1;
}
if (v___y_3363_ == 0)
{
if (lean_obj_tag(v___y_3362_) == 1)
{
lean_object* v_val_3364_; lean_object* v___x_3365_; lean_object* v___y_3366_; uint8_t v___y_3367_; 
v_val_3364_ = lean_ctor_get(v___y_3362_, 0);
lean_inc(v_val_3364_);
lean_dec_ref_known(v___y_3362_, 1);
lean_inc_ref(v_k_3341_);
v___x_3365_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_3364_, v_k_3341_);
lean_dec(v_val_3364_);
lean_inc(v_v_3342_);
lean_inc(v_head_3358_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_head_3358_, v_v_3342_, v___x_3365_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_, v___y_3355_);
v___y_3366_ = _res.v0;
v___y_3367_ = _res.v1;
}
lean_dec_ref(v___x_3365_);
if (v___y_3367_ == 0)
{
lean_dec(v___y_3366_);
v_as_x27_3343_ = v_tail_3359_;
v_b_3344_ = v___x_3360_;
goto _start;
}
else
{
lean_dec(v_v_3342_);
lean_dec_ref(v_k_3341_);
struct lean_results_1 _res = {v___y_3366_, v___y_3367_};
return _res;
}
}
else
{
lean_dec(v___y_3362_);
v_as_x27_3343_ = v_tail_3359_;
v_b_3344_ = v___x_3360_;
goto _start;
}
}
else
{
uint8_t v_tag_3372_; 
lean_dec(v_v_3342_);
lean_dec_ref(v_k_3341_);
v_tag_3372_ = 1;
struct lean_results_1 _res = {v___y_3362_, v_tag_3372_};
return _res;
}
}
else
{
v_as_x27_3343_ = v_tail_3359_;
v_b_3344_ = v___x_3360_;
goto _start;
}
}
else
{
uint8_t v_tag_3357_; 
lean_dec(v_v_3342_);
lean_dec_ref(v_k_3341_);
v_tag_3357_ = 0;
struct lean_results_1 _res = {v_b_3344_, v_tag_3357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_val_3375_ = _args[0];
lean_object* v_k_3376_ = _args[1];
lean_object* v_v_3377_ = _args[2];
lean_object* v_as_x27_3378_ = _args[3];
lean_object* v_b_3379_ = _args[4];
lean_object* v___y_3380_ = _args[5];
lean_object* v___y_3381_ = _args[6];
lean_object* v___y_3382_ = _args[7];
lean_object* v___y_3383_ = _args[8];
lean_object* v___y_3384_ = _args[9];
lean_object* v___y_3385_ = _args[10];
lean_object* v___y_3386_ = _args[11];
lean_object* v___y_3387_ = _args[12];
lean_object* v___y_3388_ = _args[13];
lean_object* v___y_3389_ = _args[14];
lean_object* v___y_3390_ = _args[15];
lean_object* v___y_3391_ = _args[16];
_start:
{
lean_object* v_res_3392_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_3375_, v_k_3376_, v_v_3377_, v_as_x27_3378_, v_b_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_);
v_res_3392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3392_, 0, _res.v0);
}
lean_dec(v___y_3390_);
lean_dec_ref(v___y_3389_);
lean_dec(v___y_3388_);
lean_dec_ref(v___y_3387_);
lean_dec(v___y_3386_);
lean_dec_ref(v___y_3385_);
lean_dec(v___y_3384_);
lean_dec_ref(v___y_3383_);
lean_dec(v___y_3382_);
lean_dec(v___y_3381_);
lean_dec(v___y_3380_);
lean_dec(v_as_x27_3378_);
lean_dec(v_val_3375_);
return v_res_3392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(lean_object* v_u_3393_, lean_object* v_v_3394_, lean_object* v_k_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_){
_start:
{
lean_object* v___x_3408_; lean_object* v___y_3409_; uint8_t v___y_3410_; 
v___x_3408_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3396_, v_a_3397_, v_a_3405_);
v___y_3409_ = _res.v0;
v___y_3410_ = _res.v1;
}
if (v___y_3410_ == 0)
{
lean_object* v_zero_x3f_3411_; 
v_zero_x3f_3411_ = lean_ctor_get(v___y_3409_, 6);
lean_inc(v_zero_x3f_3411_);
if (lean_obj_tag(v_zero_x3f_3411_) == 1)
{
lean_object* v_cnstrPeers_3412_; lean_object* v_val_3413_; lean_object* v___y_3415_; lean_object* v___y_3422_; uint8_t v___x_3428_; 
v_cnstrPeers_3412_ = lean_ctor_get(v___y_3409_, 5);
lean_inc_ref(v_cnstrPeers_3412_);
lean_dec(v___y_3409_);
v_val_3413_ = lean_ctor_get(v_zero_x3f_3411_, 0);
lean_inc(v_val_3413_);
lean_dec_ref_known(v_zero_x3f_3411_, 1);
v___x_3428_ = lean_nat_dec_eq(v_u_3393_, v_v_3394_);
if (v___x_3428_ == 0)
{
uint8_t v___x_3429_; 
v___x_3429_ = lean_nat_dec_eq(v_v_3394_, v_val_3413_);
if (v___x_3429_ == 0)
{
uint8_t v___x_3430_; 
v___x_3430_ = lean_nat_dec_eq(v_u_3393_, v_val_3413_);
lean_dec(v_u_3393_);
if (v___x_3430_ == 0)
{
lean_object* v___x_3431_; uint8_t v_tag_3432_; 
lean_dec(v_val_3413_);
lean_dec_ref(v_cnstrPeers_3412_);
lean_dec_ref(v_k_3395_);
lean_dec(v_v_3394_);
v___x_3431_ = lean_box(0);
v_tag_3432_ = 0;
struct lean_results_1 _res = {v___x_3431_, v_tag_3432_};
return _res;
}
else
{
lean_object* v_size_3433_; uint8_t v___x_3434_; 
v_size_3433_ = lean_ctor_get(v_cnstrPeers_3412_, 2);
v___x_3434_ = lean_nat_dec_lt(v_v_3394_, v_size_3433_);
if (v___x_3434_ == 0)
{
lean_object* v___x_3435_; 
lean_dec_ref(v_cnstrPeers_3412_);
v___x_3435_ = l_outOfBounds___redArg(v___x_3408_);
v___y_3422_ = v___x_3435_;
goto v___jp_3421_;
}
else
{
lean_object* v___x_3436_; 
v___x_3436_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3408_, v_cnstrPeers_3412_, v_v_3394_);
lean_dec_ref(v_cnstrPeers_3412_);
v___y_3422_ = v___x_3436_;
goto v___jp_3421_;
}
}
}
else
{
lean_object* v_size_3437_; uint8_t v___x_3438_; 
lean_dec(v_v_3394_);
v_size_3437_ = lean_ctor_get(v_cnstrPeers_3412_, 2);
v___x_3438_ = lean_nat_dec_lt(v_u_3393_, v_size_3437_);
if (v___x_3438_ == 0)
{
lean_object* v___x_3439_; 
lean_dec_ref(v_cnstrPeers_3412_);
v___x_3439_ = l_outOfBounds___redArg(v___x_3408_);
v___y_3415_ = v___x_3439_;
goto v___jp_3414_;
}
else
{
lean_object* v___x_3440_; 
v___x_3440_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3408_, v_cnstrPeers_3412_, v_u_3393_);
lean_dec_ref(v_cnstrPeers_3412_);
v___y_3415_ = v___x_3440_;
goto v___jp_3414_;
}
}
}
else
{
lean_object* v___x_3441_; uint8_t v_tag_3442_; 
lean_dec(v_val_3413_);
lean_dec_ref(v_cnstrPeers_3412_);
lean_dec_ref(v_k_3395_);
lean_dec(v_v_3394_);
lean_dec(v_u_3393_);
v___x_3441_ = lean_box(0);
v_tag_3442_ = 0;
struct lean_results_1 _res = {v___x_3441_, v_tag_3442_};
return _res;
}
v___jp_3414_:
{
lean_object* v___x_3416_; lean_object* v___y_3417_; uint8_t v___y_3418_; 
v___x_3416_ = lean_box(0);
lean_inc(v_u_3393_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_3413_, v_k_3395_, v_u_3393_, v___y_3415_, v___x_3416_, v_a_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_);
v___y_3417_ = _res.v0;
v___y_3418_ = _res.v1;
}
lean_dec(v___y_3415_);
lean_dec_ref(v_k_3395_);
if (v___y_3418_ == 0)
{
lean_object* v___y_3419_; uint8_t v___y_3420_; 
lean_dec(v___y_3417_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_3393_, v_val_3413_, v_a_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_);
v___y_3419_ = _res.v0;
v___y_3420_ = _res.v1;
}
lean_dec(v_val_3413_);
struct lean_results_1 _res = {v___y_3419_, v___y_3420_};
return _res;
}
else
{
lean_dec(v_val_3413_);
lean_dec(v_u_3393_);
struct lean_results_1 _res = {v___y_3417_, v___y_3418_};
return _res;
}
}
v___jp_3421_:
{
lean_object* v___x_3423_; lean_object* v___y_3424_; uint8_t v___y_3425_; 
v___x_3423_ = lean_box(0);
lean_inc(v_v_3394_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_3413_, v_k_3395_, v_v_3394_, v___y_3422_, v___x_3423_, v_a_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_);
v___y_3424_ = _res.v0;
v___y_3425_ = _res.v1;
}
lean_dec(v___y_3422_);
if (v___y_3425_ == 0)
{
lean_object* v___y_3426_; uint8_t v___y_3427_; 
lean_dec(v___y_3424_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_v_3394_, v_val_3413_, v_a_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_);
v___y_3426_ = _res.v0;
v___y_3427_ = _res.v1;
}
lean_dec(v_val_3413_);
struct lean_results_1 _res = {v___y_3426_, v___y_3427_};
return _res;
}
else
{
lean_dec(v_val_3413_);
lean_dec(v_v_3394_);
struct lean_results_1 _res = {v___y_3424_, v___y_3425_};
return _res;
}
}
}
else
{
lean_object* v___x_3443_; uint8_t v_tag_3444_; 
lean_dec(v_zero_x3f_3411_);
lean_dec(v___y_3409_);
lean_dec_ref(v_k_3395_);
lean_dec(v_v_3394_);
lean_dec(v_u_3393_);
v___x_3443_ = lean_box(0);
v_tag_3444_ = 0;
struct lean_results_1 _res = {v___x_3443_, v_tag_3444_};
return _res;
}
}
else
{
uint8_t v_tag_3445_; 
lean_dec_ref(v_k_3395_);
lean_dec(v_v_3394_);
lean_dec(v_u_3393_);
v_tag_3445_ = 1;
struct lean_results_1 _res = {v___y_3409_, v_tag_3445_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero___boxed(lean_object* v_u_3446_, lean_object* v_v_3447_, lean_object* v_k_3448_, lean_object* v_a_3449_, lean_object* v_a_3450_, lean_object* v_a_3451_, lean_object* v_a_3452_, lean_object* v_a_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_, lean_object* v_a_3460_){
_start:
{
lean_object* v_res_3461_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_3446_, v_v_3447_, v_k_3448_, v_a_3449_, v_a_3450_, v_a_3451_, v_a_3452_, v_a_3453_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_, v_a_3459_);
v_res_3461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3461_, 0, _res.v0);
}
lean_dec(v_a_3459_);
lean_dec_ref(v_a_3458_);
lean_dec(v_a_3457_);
lean_dec_ref(v_a_3456_);
lean_dec(v_a_3455_);
lean_dec_ref(v_a_3454_);
lean_dec(v_a_3453_);
lean_dec_ref(v_a_3452_);
lean_dec(v_a_3451_);
lean_dec(v_a_3450_);
lean_dec(v_a_3449_);
return v_res_3461_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(lean_object* v_val_3462_, lean_object* v_k_3463_, lean_object* v_u_3464_, lean_object* v_as_3465_, lean_object* v_as_x27_3466_, lean_object* v_b_3467_, lean_object* v_a_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_3462_, v_k_3463_, v_u_3464_, v_as_x27_3466_, v_b_3467_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___boxed(lean_object** _args){
lean_object* v_val_3483_ = _args[0];
lean_object* v_k_3484_ = _args[1];
lean_object* v_u_3485_ = _args[2];
lean_object* v_as_3486_ = _args[3];
lean_object* v_as_x27_3487_ = _args[4];
lean_object* v_b_3488_ = _args[5];
lean_object* v_a_3489_ = _args[6];
lean_object* v___y_3490_ = _args[7];
lean_object* v___y_3491_ = _args[8];
lean_object* v___y_3492_ = _args[9];
lean_object* v___y_3493_ = _args[10];
lean_object* v___y_3494_ = _args[11];
lean_object* v___y_3495_ = _args[12];
lean_object* v___y_3496_ = _args[13];
lean_object* v___y_3497_ = _args[14];
lean_object* v___y_3498_ = _args[15];
lean_object* v___y_3499_ = _args[16];
lean_object* v___y_3500_ = _args[17];
lean_object* v___y_3501_ = _args[18];
_start:
{
lean_object* v_res_3502_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(v_val_3483_, v_k_3484_, v_u_3485_, v_as_3486_, v_as_x27_3487_, v_b_3488_, v_a_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_);
v_res_3502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3502_, 0, _res.v0);
}
lean_dec(v___y_3500_);
lean_dec_ref(v___y_3499_);
lean_dec(v___y_3498_);
lean_dec_ref(v___y_3497_);
lean_dec(v___y_3496_);
lean_dec_ref(v___y_3495_);
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec(v_as_x27_3487_);
lean_dec(v_as_3486_);
lean_dec_ref(v_k_3484_);
lean_dec(v_val_3483_);
return v_res_3502_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(lean_object* v_val_3503_, lean_object* v_k_3504_, lean_object* v_v_3505_, lean_object* v_as_3506_, lean_object* v_as_x27_3507_, lean_object* v_b_3508_, lean_object* v_a_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_3503_, v_k_3504_, v_v_3505_, v_as_x27_3507_, v_b_3508_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_, v___y_3519_, v___y_3520_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___boxed(lean_object** _args){
lean_object* v_val_3524_ = _args[0];
lean_object* v_k_3525_ = _args[1];
lean_object* v_v_3526_ = _args[2];
lean_object* v_as_3527_ = _args[3];
lean_object* v_as_x27_3528_ = _args[4];
lean_object* v_b_3529_ = _args[5];
lean_object* v_a_3530_ = _args[6];
lean_object* v___y_3531_ = _args[7];
lean_object* v___y_3532_ = _args[8];
lean_object* v___y_3533_ = _args[9];
lean_object* v___y_3534_ = _args[10];
lean_object* v___y_3535_ = _args[11];
lean_object* v___y_3536_ = _args[12];
lean_object* v___y_3537_ = _args[13];
lean_object* v___y_3538_ = _args[14];
lean_object* v___y_3539_ = _args[15];
lean_object* v___y_3540_ = _args[16];
lean_object* v___y_3541_ = _args[17];
lean_object* v___y_3542_ = _args[18];
_start:
{
lean_object* v_res_3543_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(v_val_3524_, v_k_3525_, v_v_3526_, v_as_3527_, v_as_x27_3528_, v_b_3529_, v_a_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_);
v_res_3543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3543_, 0, _res.v0);
}
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3540_);
lean_dec(v___y_3539_);
lean_dec_ref(v___y_3538_);
lean_dec(v___y_3537_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3534_);
lean_dec(v___y_3533_);
lean_dec(v___y_3532_);
lean_dec(v___y_3531_);
lean_dec(v_as_x27_3528_);
lean_dec(v_as_3527_);
lean_dec(v_val_3524_);
return v_res_3543_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(lean_object* v_u_3544_, lean_object* v_v_3545_, lean_object* v_k_3546_, lean_object* v_w_3547_, lean_object* v_a_3548_, lean_object* v_a_3549_, lean_object* v_a_3550_, lean_object* v_a_3551_, lean_object* v_a_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_){
_start:
{
lean_object* v___y_3560_; uint8_t v___y_3561_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_3544_, v_v_3545_, v_k_3546_, v_a_3548_, v_a_3549_, v_a_3557_);
v___y_3560_ = _res.v0;
v___y_3561_ = _res.v1;
}
if (v___y_3561_ == 0)
{
uint8_t v___x_3562_; 
v___x_3562_ = lean_unbox(v___y_3560_);
lean_dec(v___y_3560_);
if (v___x_3562_ == 0)
{
lean_object* v___x_3563_; uint8_t v_tag_3564_; 
lean_dec_ref(v_k_3546_);
lean_dec(v_v_3545_);
lean_dec(v_u_3544_);
v___x_3563_ = lean_box(0);
v_tag_3564_ = 0;
struct lean_results_1 _res = {v___x_3563_, v_tag_3564_};
return _res;
}
else
{
lean_object* v___y_3565_; uint8_t v___y_3566_; 
lean_inc_ref(v_k_3546_);
lean_inc(v_v_3545_);
lean_inc(v_u_3544_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_3544_, v_v_3545_, v_k_3546_, v_a_3548_, v_a_3549_);
v___y_3565_ = _res.v0;
v___y_3566_ = _res.v1;
}
if (v___y_3566_ == 0)
{
lean_object* v___y_3567_; uint8_t v___y_3568_; 
lean_dec(v___y_3565_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getProof___redArg(v_w_3547_, v_v_3545_, v_a_3548_, v_a_3549_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_);
v___y_3567_ = _res.v0;
v___y_3568_ = _res.v1;
}
if (v___y_3568_ == 0)
{
lean_object* v___y_3569_; uint8_t v___y_3570_; 
lean_inc(v_v_3545_);
lean_inc(v_u_3544_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_3544_, v_v_3545_, v___y_3567_, v_a_3548_, v_a_3549_);
v___y_3569_ = _res.v0;
v___y_3570_ = _res.v1;
}
if (v___y_3570_ == 0)
{
lean_object* v___y_3571_; uint8_t v___y_3572_; 
lean_dec(v___y_3569_);
lean_inc(v_v_3545_);
lean_inc(v_u_3544_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3544_, v_v_3545_, v_k_3546_, v_a_3548_, v_a_3549_, v_a_3550_, v_a_3551_, v_a_3552_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_);
v___y_3571_ = _res.v0;
v___y_3572_ = _res.v1;
}
if (v___y_3572_ == 0)
{
lean_dec(v___y_3571_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_3544_, v_v_3545_, v_k_3546_, v_a_3548_, v_a_3549_, v_a_3550_, v_a_3551_, v_a_3552_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_);
}
else
{
lean_dec_ref(v_k_3546_);
lean_dec(v_v_3545_);
lean_dec(v_u_3544_);
struct lean_results_1 _res = {v___y_3571_, v___y_3572_};
return _res;
}
}
else
{
lean_dec_ref(v_k_3546_);
lean_dec(v_v_3545_);
lean_dec(v_u_3544_);
struct lean_results_1 _res = {v___y_3569_, v___y_3570_};
return _res;
}
}
else
{
uint8_t v_tag_3575_; 
lean_dec_ref(v_k_3546_);
lean_dec(v_v_3545_);
lean_dec(v_u_3544_);
v_tag_3575_ = 1;
struct lean_results_1 _res = {v___y_3567_, v_tag_3575_};
return _res;
}
}
else
{
lean_dec_ref(v_k_3546_);
lean_dec(v_v_3545_);
lean_dec(v_u_3544_);
struct lean_results_1 _res = {v___y_3565_, v___y_3566_};
return _res;
}
}
}
else
{
uint8_t v_tag_3576_; 
lean_dec_ref(v_k_3546_);
lean_dec(v_v_3545_);
lean_dec(v_u_3544_);
v_tag_3576_ = 1;
struct lean_results_1 _res = {v___y_3560_, v_tag_3576_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter___boxed(lean_object* v_u_3577_, lean_object* v_v_3578_, lean_object* v_k_3579_, lean_object* v_w_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_){
_start:
{
lean_object* v_res_3593_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_u_3577_, v_v_3578_, v_k_3579_, v_w_3580_, v_a_3581_, v_a_3582_, v_a_3583_, v_a_3584_, v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_, v_a_3591_);
v_res_3593_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3593_, 0, _res.v0);
}
lean_dec(v_a_3591_);
lean_dec_ref(v_a_3590_);
lean_dec(v_a_3589_);
lean_dec_ref(v_a_3588_);
lean_dec(v_a_3587_);
lean_dec_ref(v_a_3586_);
lean_dec(v_a_3585_);
lean_dec_ref(v_a_3584_);
lean_dec(v_a_3583_);
lean_dec(v_a_3582_);
lean_dec(v_a_3581_);
lean_dec(v_w_3580_);
return v_res_3593_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(lean_object* v_x_3594_, lean_object* v_x_3595_){
_start:
{
if (!lean_is_scalar(v_x_3594_))
{
if (!lean_is_scalar(v_x_3595_))
{
lean_object* v_val_3599_; lean_object* v_val_3600_; uint8_t v___x_3601_; 
v_val_3599_ = lean_ctor_get(v_x_3594_, 0);
v_val_3600_ = lean_ctor_get(v_x_3595_, 0);
v___x_3601_ = lean_nat_dec_eq(v_val_3599_, v_val_3600_);
return v___x_3601_;
}
else
{
uint8_t v___x_3598_; 
v___x_3598_ = 0;
return v___x_3598_;
}
}
else
{
if (!lean_is_scalar(v_x_3595_))
{
uint8_t v___x_3597_; 
v___x_3597_ = 0;
return v___x_3597_;
}
else
{
uint8_t v___x_3596_; 
v___x_3596_ = 1;
return v___x_3596_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2___boxed(lean_object* v_x_3602_, lean_object* v_x_3603_){
_start:
{
uint8_t v_res_3604_; lean_object* v_r_3605_; 
v_res_3604_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_x_3602_, v_x_3603_);
lean_dec(v_x_3603_);
lean_dec(v_x_3602_);
v_r_3605_ = lean_box(v_res_3604_);
return v_r_3605_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(lean_object* v_k_3606_, lean_object* v_v_3607_, lean_object* v_x_3608_, lean_object* v_____s_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_){
_start:
{
lean_object* v_fst_3622_; lean_object* v_snd_3623_; lean_object* v___x_3624_; lean_object* v___y_3625_; uint8_t v___y_3626_; 
v_fst_3622_ = lean_ctor_get(v_x_3608_, 0);
v_snd_3623_ = lean_ctor_get(v_x_3608_, 1);
v___x_3624_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_3623_, v_k_3606_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_fst_3622_, v_v_3607_, v___x_3624_, v___y_3610_, v___y_3611_, v___y_3619_);
v___y_3625_ = _res.v0;
v___y_3626_ = _res.v1;
}
lean_dec_ref(v___x_3624_);
if (v___y_3626_ == 0)
{
uint8_t v___x_3627_; 
v___x_3627_ = lean_unbox(v___y_3625_);
lean_dec(v___y_3625_);
if (v___x_3627_ == 0)
{
lean_object* v___x_3628_; uint8_t v_tag_3629_; 
lean_dec_ref(v_x_3608_);
v___x_3628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3628_, 0, v_____s_3609_);
v_tag_3629_ = 0;
struct lean_results_1 _res = {v___x_3628_, v_tag_3629_};
return _res;
}
else
{
lean_object* v___x_3630_; lean_object* v___x_3631_; uint8_t v_tag_3632_; 
v___x_3630_ = lean_array_push(v_____s_3609_, v_x_3608_);
v___x_3631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3631_, 0, v___x_3630_);
v_tag_3632_ = 0;
struct lean_results_1 _res = {v___x_3631_, v_tag_3632_};
return _res;
}
}
else
{
uint8_t v_tag_3633_; 
lean_dec_ref(v_____s_3609_);
lean_dec_ref(v_x_3608_);
v_tag_3633_ = 1;
struct lean_results_1 _res = {v___y_3625_, v_tag_3633_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed(lean_object* v_k_3634_, lean_object* v_v_3635_, lean_object* v_x_3636_, lean_object* v_____s_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_){
_start:
{
lean_object* v_res_3650_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(v_k_3634_, v_v_3635_, v_x_3636_, v_____s_3637_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_);
v_res_3650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3650_, 0, _res.v0);
}
lean_dec(v___y_3648_);
lean_dec_ref(v___y_3647_);
lean_dec(v___y_3646_);
lean_dec_ref(v___y_3645_);
lean_dec(v___y_3644_);
lean_dec_ref(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec(v___y_3640_);
lean_dec(v___y_3639_);
lean_dec(v___y_3638_);
lean_dec(v_v_3635_);
return v_res_3650_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(lean_object* v_k_3651_, lean_object* v_u_3652_, lean_object* v_x_3653_, lean_object* v_____s_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_){
_start:
{
lean_object* v_fst_3667_; lean_object* v_snd_3668_; lean_object* v___x_3669_; lean_object* v___y_3670_; uint8_t v___y_3671_; 
v_fst_3667_ = lean_ctor_get(v_x_3653_, 0);
v_snd_3668_ = lean_ctor_get(v_x_3653_, 1);
lean_inc(v_snd_3668_);
v___x_3669_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_3651_, v_snd_3668_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_3652_, v_fst_3667_, v___x_3669_, v___y_3655_, v___y_3656_, v___y_3664_);
v___y_3670_ = _res.v0;
v___y_3671_ = _res.v1;
}
lean_dec_ref(v___x_3669_);
if (v___y_3671_ == 0)
{
uint8_t v___x_3672_; 
v___x_3672_ = lean_unbox(v___y_3670_);
lean_dec(v___y_3670_);
if (v___x_3672_ == 0)
{
lean_object* v___x_3673_; uint8_t v_tag_3674_; 
lean_dec_ref(v_x_3653_);
v___x_3673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3673_, 0, v_____s_3654_);
v_tag_3674_ = 0;
struct lean_results_1 _res = {v___x_3673_, v_tag_3674_};
return _res;
}
else
{
lean_object* v___x_3675_; lean_object* v___x_3676_; uint8_t v_tag_3677_; 
v___x_3675_ = lean_array_push(v_____s_3654_, v_x_3653_);
v___x_3676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3676_, 0, v___x_3675_);
v_tag_3677_ = 0;
struct lean_results_1 _res = {v___x_3676_, v_tag_3677_};
return _res;
}
}
else
{
uint8_t v_tag_3678_; 
lean_dec_ref(v_____s_3654_);
lean_dec_ref(v_x_3653_);
v_tag_3678_ = 1;
struct lean_results_1 _res = {v___y_3670_, v_tag_3678_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed(lean_object* v_k_3679_, lean_object* v_u_3680_, lean_object* v_x_3681_, lean_object* v_____s_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_){
_start:
{
lean_object* v_res_3695_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(v_k_3679_, v_u_3680_, v_x_3681_, v_____s_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
v_res_3695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3695_, 0, _res.v0);
}
lean_dec(v___y_3693_);
lean_dec_ref(v___y_3692_);
lean_dec(v___y_3691_);
lean_dec_ref(v___y_3690_);
lean_dec(v___y_3689_);
lean_dec_ref(v___y_3688_);
lean_dec(v___y_3687_);
lean_dec_ref(v___y_3686_);
lean_dec(v___y_3685_);
lean_dec(v___y_3684_);
lean_dec(v___y_3683_);
lean_dec(v_u_3680_);
lean_dec_ref(v_k_3679_);
return v_res_3695_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(lean_object* v___x_3696_, lean_object* v_fst_3697_, lean_object* v_v_3698_, lean_object* v_as_3699_, size_t v_sz_3700_, size_t v_i_3701_, lean_object* v_b_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_){
_start:
{
uint8_t v___x_3715_; 
v___x_3715_ = lean_usize_dec_lt(v_i_3701_, v_sz_3700_);
if (v___x_3715_ == 0)
{
uint8_t v_tag_3716_; 
lean_dec(v_fst_3697_);
v_tag_3716_ = 0;
struct lean_results_1 _res = {v_b_3702_, v_tag_3716_};
return _res;
}
else
{
lean_object* v_a_3717_; lean_object* v_fst_3718_; lean_object* v_snd_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___y_3722_; uint8_t v___y_3723_; 
v_a_3717_ = lean_array_uget_borrowed(v_as_3699_, v_i_3701_);
v_fst_3718_ = lean_ctor_get(v_a_3717_, 0);
v_snd_3719_ = lean_ctor_get(v_a_3717_, 1);
v___x_3720_ = lean_box(0);
lean_inc(v_snd_3719_);
v___x_3721_ = l_Lean_Meta_Grind_Order_Weight_add(v___x_3696_, v_snd_3719_);
lean_inc(v_fst_3718_);
lean_inc(v_fst_3697_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_3697_, v_fst_3718_, v___x_3721_, v_v_3698_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_);
v___y_3722_ = _res.v0;
v___y_3723_ = _res.v1;
}
if (v___y_3723_ == 0)
{
size_t v___x_3724_; size_t v___x_3725_; 
lean_dec(v___y_3722_);
v___x_3724_ = ((size_t)1ULL);
v___x_3725_ = lean_usize_add(v_i_3701_, v___x_3724_);
v_i_3701_ = v___x_3725_;
v_b_3702_ = v___x_3720_;
goto _start;
}
else
{
lean_dec(v_fst_3697_);
struct lean_results_1 _res = {v___y_3722_, v___y_3723_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0___boxed(lean_object** _args){
lean_object* v___x_3728_ = _args[0];
lean_object* v_fst_3729_ = _args[1];
lean_object* v_v_3730_ = _args[2];
lean_object* v_as_3731_ = _args[3];
lean_object* v_sz_3732_ = _args[4];
lean_object* v_i_3733_ = _args[5];
lean_object* v_b_3734_ = _args[6];
lean_object* v___y_3735_ = _args[7];
lean_object* v___y_3736_ = _args[8];
lean_object* v___y_3737_ = _args[9];
lean_object* v___y_3738_ = _args[10];
lean_object* v___y_3739_ = _args[11];
lean_object* v___y_3740_ = _args[12];
lean_object* v___y_3741_ = _args[13];
lean_object* v___y_3742_ = _args[14];
lean_object* v___y_3743_ = _args[15];
lean_object* v___y_3744_ = _args[16];
lean_object* v___y_3745_ = _args[17];
lean_object* v___y_3746_ = _args[18];
_start:
{
size_t v_sz_boxed_3747_; size_t v_i_boxed_3748_; lean_object* v_res_3749_; 
v_sz_boxed_3747_ = lean_unbox_usize(v_sz_3732_);
lean_dec(v_sz_3732_);
v_i_boxed_3748_ = lean_unbox_usize(v_i_3733_);
lean_dec(v_i_3733_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_3728_, v_fst_3729_, v_v_3730_, v_as_3731_, v_sz_boxed_3747_, v_i_boxed_3748_, v_b_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
v_res_3749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3749_, 0, _res.v0);
}
lean_dec(v___y_3745_);
lean_dec_ref(v___y_3744_);
lean_dec(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec(v___y_3741_);
lean_dec_ref(v___y_3740_);
lean_dec(v___y_3739_);
lean_dec_ref(v___y_3738_);
lean_dec(v___y_3737_);
lean_dec(v___y_3736_);
lean_dec(v___y_3735_);
lean_dec_ref(v_as_3731_);
lean_dec(v_v_3730_);
lean_dec_ref(v___x_3728_);
return v_res_3749_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(lean_object* v_k_3750_, lean_object* v_v_3751_, lean_object* v_u_3752_, lean_object* v_ts_3753_, lean_object* v_as_3754_, size_t v_sz_3755_, size_t v_i_3756_, lean_object* v_b_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_){
_start:
{
uint8_t v___x_3770_; 
v___x_3770_ = lean_usize_dec_lt(v_i_3756_, v_sz_3755_);
if (v___x_3770_ == 0)
{
uint8_t v_tag_3771_; 
lean_dec(v_v_3751_);
lean_dec_ref(v_k_3750_);
v_tag_3771_ = 0;
struct lean_results_1 _res = {v_b_3757_, v_tag_3771_};
return _res;
}
else
{
lean_object* v_a_3772_; lean_object* v_fst_3773_; lean_object* v_snd_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___y_3777_; uint8_t v___y_3778_; 
v_a_3772_ = lean_array_uget_borrowed(v_as_3754_, v_i_3756_);
v_fst_3773_ = lean_ctor_get(v_a_3772_, 0);
v_snd_3774_ = lean_ctor_get(v_a_3772_, 1);
v___x_3775_ = lean_box(0);
lean_inc_ref(v_k_3750_);
v___x_3776_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_3774_, v_k_3750_);
lean_inc_ref(v___x_3776_);
lean_inc(v_v_3751_);
lean_inc(v_fst_3773_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_3773_, v_v_3751_, v___x_3776_, v_u_3752_, v___y_3758_, v___y_3759_, v___y_3760_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_, v___y_3767_, v___y_3768_);
v___y_3777_ = _res.v0;
v___y_3778_ = _res.v1;
}
if (v___y_3778_ == 0)
{
size_t v_sz_3779_; size_t v___x_3780_; lean_object* v___y_3781_; uint8_t v___y_3782_; 
lean_dec(v___y_3777_);
v_sz_3779_ = lean_array_size(v_ts_3753_);
v___x_3780_ = ((size_t)0ULL);
lean_inc(v_fst_3773_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_3776_, v_fst_3773_, v_v_3751_, v_ts_3753_, v_sz_3779_, v___x_3780_, v___x_3775_, v___y_3758_, v___y_3759_, v___y_3760_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_, v___y_3767_, v___y_3768_);
v___y_3781_ = _res.v0;
v___y_3782_ = _res.v1;
}
lean_dec_ref(v___x_3776_);
if (v___y_3782_ == 0)
{
size_t v___x_3783_; size_t v___x_3784_; 
lean_dec(v___y_3781_);
v___x_3783_ = ((size_t)1ULL);
v___x_3784_ = lean_usize_add(v_i_3756_, v___x_3783_);
v_i_3756_ = v___x_3784_;
v_b_3757_ = v___x_3775_;
goto _start;
}
else
{
lean_dec(v_v_3751_);
lean_dec_ref(v_k_3750_);
struct lean_results_1 _res = {v___y_3781_, v___y_3782_};
return _res;
}
}
else
{
lean_dec_ref(v___x_3776_);
lean_dec(v_v_3751_);
lean_dec_ref(v_k_3750_);
struct lean_results_1 _res = {v___y_3777_, v___y_3778_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1___boxed(lean_object** _args){
lean_object* v_k_3787_ = _args[0];
lean_object* v_v_3788_ = _args[1];
lean_object* v_u_3789_ = _args[2];
lean_object* v_ts_3790_ = _args[3];
lean_object* v_as_3791_ = _args[4];
lean_object* v_sz_3792_ = _args[5];
lean_object* v_i_3793_ = _args[6];
lean_object* v_b_3794_ = _args[7];
lean_object* v___y_3795_ = _args[8];
lean_object* v___y_3796_ = _args[9];
lean_object* v___y_3797_ = _args[10];
lean_object* v___y_3798_ = _args[11];
lean_object* v___y_3799_ = _args[12];
lean_object* v___y_3800_ = _args[13];
lean_object* v___y_3801_ = _args[14];
lean_object* v___y_3802_ = _args[15];
lean_object* v___y_3803_ = _args[16];
lean_object* v___y_3804_ = _args[17];
lean_object* v___y_3805_ = _args[18];
lean_object* v___y_3806_ = _args[19];
_start:
{
size_t v_sz_boxed_3807_; size_t v_i_boxed_3808_; lean_object* v_res_3809_; 
v_sz_boxed_3807_ = lean_unbox_usize(v_sz_3792_);
lean_dec(v_sz_3792_);
v_i_boxed_3808_ = lean_unbox_usize(v_i_3793_);
lean_dec(v_i_3793_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_3787_, v_v_3788_, v_u_3789_, v_ts_3790_, v_as_3791_, v_sz_boxed_3807_, v_i_boxed_3808_, v_b_3794_, v___y_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_);
v_res_3809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3809_, 0, _res.v0);
}
lean_dec(v___y_3805_);
lean_dec_ref(v___y_3804_);
lean_dec(v___y_3803_);
lean_dec_ref(v___y_3802_);
lean_dec(v___y_3801_);
lean_dec_ref(v___y_3800_);
lean_dec(v___y_3799_);
lean_dec_ref(v___y_3798_);
lean_dec(v___y_3797_);
lean_dec(v___y_3796_);
lean_dec(v___y_3795_);
lean_dec_ref(v_as_3791_);
lean_dec_ref(v_ts_3790_);
lean_dec(v_u_3789_);
return v_res_3809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(lean_object* v_f_3810_, lean_object* v_keys_3811_, lean_object* v_vals_3812_, lean_object* v_i_3813_, lean_object* v_acc_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_){
_start:
{
lean_object* v___x_3827_; uint8_t v___x_3828_; 
v___x_3827_ = lean_array_get_size(v_keys_3811_);
v___x_3828_ = lean_nat_dec_lt(v_i_3813_, v___x_3827_);
if (v___x_3828_ == 0)
{
lean_object* v___x_3829_; uint8_t v_tag_3830_; 
lean_dec(v_i_3813_);
lean_dec_ref(v_f_3810_);
v___x_3829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3829_, 0, v_acc_3814_);
v_tag_3830_ = 0;
struct lean_results_1 _res = {v___x_3829_, v_tag_3830_};
return _res;
}
else
{
lean_object* v_k_3831_; lean_object* v_v_3832_; lean_object* v___x_3833_; 
v_k_3831_ = lean_array_fget_borrowed(v_keys_3811_, v_i_3813_);
v_v_3832_ = lean_array_fget_borrowed(v_vals_3812_, v_i_3813_);
lean_inc_ref(v_f_3810_);
lean_inc(v___y_3825_);
lean_inc_ref(v___y_3824_);
lean_inc(v___y_3823_);
lean_inc_ref(v___y_3822_);
lean_inc(v___y_3821_);
lean_inc_ref(v___y_3820_);
lean_inc(v___y_3819_);
lean_inc_ref(v___y_3818_);
lean_inc(v___y_3817_);
lean_inc(v___y_3816_);
lean_inc(v___y_3815_);
lean_inc(v_v_3832_);
lean_inc(v_k_3831_);
v___x_3833_ = lean_apply_15(v_f_3810_, v_acc_3814_, v_k_3831_, v_v_3832_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_, v___y_3825_, lean_box(0));
if (lean_ptr_tag(v___x_3833_) == 0)
{
lean_object* v_a_3834_; 
v_a_3834_ = lean_ctor_get(v___x_3833_, 0);
lean_inc(v_a_3834_);
if (lean_obj_tag(v_a_3834_) == 0)
{
lean_dec_ref_known(v_a_3834_, 1);
lean_dec(v_i_3813_);
lean_dec_ref(v_f_3810_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3833_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3833_);
lean_dec_ref(v___x_3833_);
return _res;
}
else
{
lean_object* v_a_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
lean_dec_ref_known(v___x_3833_, 1);
v_a_3835_ = lean_ctor_get(v_a_3834_, 0);
lean_inc(v_a_3835_);
lean_dec_ref_known(v_a_3834_, 1);
v___x_3836_ = lean_unsigned_to_nat(1u);
v___x_3837_ = lean_nat_add(v_i_3813_, v___x_3836_);
lean_dec(v_i_3813_);
v_i_3813_ = v___x_3837_;
v_acc_3814_ = v_a_3835_;
goto _start;
}
}
else
{
lean_dec(v_i_3813_);
lean_dec_ref(v_f_3810_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3833_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3833_);
lean_dec_ref(v___x_3833_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object** _args){
lean_object* v_f_3840_ = _args[0];
lean_object* v_keys_3841_ = _args[1];
lean_object* v_vals_3842_ = _args[2];
lean_object* v_i_3843_ = _args[3];
lean_object* v_acc_3844_ = _args[4];
lean_object* v___y_3845_ = _args[5];
lean_object* v___y_3846_ = _args[6];
lean_object* v___y_3847_ = _args[7];
lean_object* v___y_3848_ = _args[8];
lean_object* v___y_3849_ = _args[9];
lean_object* v___y_3850_ = _args[10];
lean_object* v___y_3851_ = _args[11];
lean_object* v___y_3852_ = _args[12];
lean_object* v___y_3853_ = _args[13];
lean_object* v___y_3854_ = _args[14];
lean_object* v___y_3855_ = _args[15];
lean_object* v___y_3856_ = _args[16];
_start:
{
lean_object* v_res_3857_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_3840_, v_keys_3841_, v_vals_3842_, v_i_3843_, v_acc_3844_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_);
v_res_3857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3857_, 0, _res.v0);
}
lean_dec(v___y_3855_);
lean_dec_ref(v___y_3854_);
lean_dec(v___y_3853_);
lean_dec_ref(v___y_3852_);
lean_dec(v___y_3851_);
lean_dec_ref(v___y_3850_);
lean_dec(v___y_3849_);
lean_dec_ref(v___y_3848_);
lean_dec(v___y_3847_);
lean_dec(v___y_3846_);
lean_dec(v___y_3845_);
lean_dec_ref(v_vals_3842_);
lean_dec_ref(v_keys_3841_);
return v_res_3857_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(lean_object* v_f_3858_, lean_object* v_as_3859_, size_t v_i_3860_, size_t v_stop_3861_, lean_object* v_b_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_){
_start:
{
lean_object* v_a_3876_; lean_object* v___y_3882_; uint8_t v___x_3885_; 
v___x_3885_ = lean_usize_dec_eq(v_i_3860_, v_stop_3861_);
if (v___x_3885_ == 0)
{
lean_object* v___x_3886_; 
v___x_3886_ = lean_array_uget_borrowed(v_as_3859_, v_i_3860_);
switch(lean_obj_tag(v___x_3886_))
{
case 0:
{
lean_object* v_key_3887_; lean_object* v_val_3888_; lean_object* v___x_3889_; 
v_key_3887_ = lean_ctor_get(v___x_3886_, 0);
v_val_3888_ = lean_ctor_get(v___x_3886_, 1);
lean_inc_ref(v_f_3858_);
lean_inc(v___y_3873_);
lean_inc_ref(v___y_3872_);
lean_inc(v___y_3871_);
lean_inc_ref(v___y_3870_);
lean_inc(v___y_3869_);
lean_inc_ref(v___y_3868_);
lean_inc(v___y_3867_);
lean_inc_ref(v___y_3866_);
lean_inc(v___y_3865_);
lean_inc(v___y_3864_);
lean_inc(v___y_3863_);
lean_inc(v_val_3888_);
lean_inc(v_key_3887_);
v___x_3889_ = lean_apply_15(v_f_3858_, v_b_3862_, v_key_3887_, v_val_3888_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_, lean_box(0));
v___y_3882_ = v___x_3889_;
goto v___jp_3881_;
}
case 1:
{
lean_object* v_node_3890_; lean_object* v___x_3891_; 
v_node_3890_ = lean_ctor_get(v___x_3886_, 0);
lean_inc(v_node_3890_);
lean_inc_ref(v_f_3858_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_3858_, v_node_3890_, v_b_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_);
v___x_3891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3891_, 0, _res.v0);
}
v___y_3882_ = v___x_3891_;
goto v___jp_3881_;
}
case 2:
{
v_a_3876_ = v_b_3862_;
goto v___jp_3875_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_3892_; uint8_t v_tag_3893_; 
lean_dec_ref(v_f_3858_);
v___x_3892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3892_, 0, v_b_3862_);
v_tag_3893_ = 0;
struct lean_results_1 _res = {v___x_3892_, v_tag_3893_};
return _res;
}
v___jp_3875_:
{
size_t v___x_3877_; size_t v___x_3878_; 
v___x_3877_ = ((size_t)1ULL);
v___x_3878_ = lean_usize_add(v_i_3860_, v___x_3877_);
v_i_3860_ = v___x_3878_;
v_b_3862_ = v_a_3876_;
goto _start;
}
v___jp_3881_:
{
if (lean_ptr_tag(v___y_3882_) == 0)
{
lean_object* v_a_3883_; 
v_a_3883_ = lean_ctor_get(v___y_3882_, 0);
if (lean_obj_tag(v_a_3883_) == 0)
{
lean_dec_ref(v_f_3858_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3882_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3882_);
lean_dec_ref(v___y_3882_);
return _res;
}
else
{
lean_object* v_a_3884_; 
lean_inc_ref(v_a_3883_);
lean_dec_ref_known(v___y_3882_, 1);
v_a_3884_ = lean_ctor_get(v_a_3883_, 0);
lean_inc(v_a_3884_);
lean_dec_ref_known(v_a_3883_, 1);
v_a_3876_ = v_a_3884_;
goto v___jp_3875_;
}
}
else
{
lean_dec_ref(v_f_3858_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3882_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3882_);
lean_dec_ref(v___y_3882_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(lean_object* v_f_3894_, lean_object* v_x_3895_, lean_object* v_x_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_){
_start:
{
if (lean_ptr_tag(v_x_3895_) == 0)
{
lean_object* v_es_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3924_; 
v_es_3909_ = lean_ctor_get(v_x_3895_, 0);
v_isSharedCheck_3924_ = !lean_is_exclusive(v_x_3895_);
if (v_isSharedCheck_3924_ == 0)
{
v___x_3911_ = v_x_3895_;
v_isShared_3912_ = v_isSharedCheck_3924_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_es_3909_);
lean_dec(v_x_3895_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3924_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
lean_object* v___x_3913_; lean_object* v___x_3914_; uint8_t v___x_3915_; 
v___x_3913_ = lean_unsigned_to_nat(0u);
v___x_3914_ = lean_array_get_size(v_es_3909_);
v___x_3915_ = lean_nat_dec_lt(v___x_3913_, v___x_3914_);
if (v___x_3915_ == 0)
{
lean_object* v___x_3917_; 
lean_dec_ref(v_es_3909_);
lean_dec_ref(v_f_3894_);
if (v_isShared_3912_ == 0)
{
lean_ctor_set_tag(v___x_3911_, 1);
lean_ctor_set(v___x_3911_, 0, v_x_3896_);
v___x_3917_ = v___x_3911_;
goto v_reusejp_3916_;
}
else
{
lean_object* v_reuseFailAlloc_3919_; 
v_reuseFailAlloc_3919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3919_, 0, v_x_3896_);
v___x_3917_ = v_reuseFailAlloc_3919_;
goto v_reusejp_3916_;
}
v_reusejp_3916_:
{
uint8_t v_tag_3918_; 
v_tag_3918_ = 0;
struct lean_results_1 _res = {v___x_3917_, v_tag_3918_};
return _res;
}
}
else
{
size_t v___x_3920_; size_t v___x_3921_; lean_object* v___y_3922_; uint8_t v___y_3923_; 
lean_del_object(v___x_3911_);
v___x_3920_ = ((size_t)0ULL);
v___x_3921_ = lean_usize_of_nat(v___x_3914_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_3894_, v_es_3909_, v___x_3920_, v___x_3921_, v_x_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_, v___y_3907_);
v___y_3922_ = _res.v0;
v___y_3923_ = _res.v1;
}
lean_dec_ref(v_es_3909_);
struct lean_results_1 _res = {v___y_3922_, v___y_3923_};
return _res;
}
}
}
else
{
lean_object* v_ks_3925_; lean_object* v_vs_3926_; lean_object* v___x_3927_; lean_object* v___y_3928_; uint8_t v___y_3929_; 
v_ks_3925_ = lean_ctor_get(v_x_3895_, 0);
lean_inc_ref(v_ks_3925_);
v_vs_3926_ = lean_ctor_get(v_x_3895_, 1);
lean_inc_ref(v_vs_3926_);
lean_dec_ref_known(v_x_3895_, 2);
v___x_3927_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_3894_, v_ks_3925_, v_vs_3926_, v___x_3927_, v_x_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_, v___y_3907_);
v___y_3928_ = _res.v0;
v___y_3929_ = _res.v1;
}
lean_dec_ref(v_vs_3926_);
lean_dec_ref(v_ks_3925_);
struct lean_results_1 _res = {v___y_3928_, v___y_3929_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_f_3930_, lean_object* v_x_3931_, lean_object* v_x_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_){
_start:
{
lean_object* v_res_3945_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_3930_, v_x_3931_, v_x_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_);
v_res_3945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3945_, 0, _res.v0);
}
lean_dec(v___y_3943_);
lean_dec_ref(v___y_3942_);
lean_dec(v___y_3941_);
lean_dec_ref(v___y_3940_);
lean_dec(v___y_3939_);
lean_dec_ref(v___y_3938_);
lean_dec(v___y_3937_);
lean_dec_ref(v___y_3936_);
lean_dec(v___y_3935_);
lean_dec(v___y_3934_);
lean_dec(v___y_3933_);
return v_res_3945_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object** _args){
lean_object* v_f_3946_ = _args[0];
lean_object* v_as_3947_ = _args[1];
lean_object* v_i_3948_ = _args[2];
lean_object* v_stop_3949_ = _args[3];
lean_object* v_b_3950_ = _args[4];
lean_object* v___y_3951_ = _args[5];
lean_object* v___y_3952_ = _args[6];
lean_object* v___y_3953_ = _args[7];
lean_object* v___y_3954_ = _args[8];
lean_object* v___y_3955_ = _args[9];
lean_object* v___y_3956_ = _args[10];
lean_object* v___y_3957_ = _args[11];
lean_object* v___y_3958_ = _args[12];
lean_object* v___y_3959_ = _args[13];
lean_object* v___y_3960_ = _args[14];
lean_object* v___y_3961_ = _args[15];
lean_object* v___y_3962_ = _args[16];
_start:
{
size_t v_i_boxed_3963_; size_t v_stop_boxed_3964_; lean_object* v_res_3965_; 
v_i_boxed_3963_ = lean_unbox_usize(v_i_3948_);
lean_dec(v_i_3948_);
v_stop_boxed_3964_ = lean_unbox_usize(v_stop_3949_);
lean_dec(v_stop_3949_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_3946_, v_as_3947_, v_i_boxed_3963_, v_stop_boxed_3964_, v_b_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_, v___y_3959_, v___y_3960_, v___y_3961_);
v_res_3965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3965_, 0, _res.v0);
}
lean_dec(v___y_3961_);
lean_dec_ref(v___y_3960_);
lean_dec(v___y_3959_);
lean_dec_ref(v___y_3958_);
lean_dec(v___y_3957_);
lean_dec_ref(v___y_3956_);
lean_dec(v___y_3955_);
lean_dec_ref(v___y_3954_);
lean_dec(v___y_3953_);
lean_dec(v___y_3952_);
lean_dec(v___y_3951_);
lean_dec_ref(v_as_3947_);
return v_res_3965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(lean_object* v_f_3966_, lean_object* v_s_3967_, lean_object* v_a_3968_, lean_object* v_b_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_){
_start:
{
lean_object* v___x_3982_; lean_object* v___x_3983_; 
v___x_3982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3982_, 0, v_a_3968_);
lean_ctor_set(v___x_3982_, 1, v_b_3969_);
lean_inc(v___y_3980_);
lean_inc_ref(v___y_3979_);
lean_inc(v___y_3978_);
lean_inc_ref(v___y_3977_);
lean_inc(v___y_3976_);
lean_inc_ref(v___y_3975_);
lean_inc(v___y_3974_);
lean_inc_ref(v___y_3973_);
lean_inc(v___y_3972_);
lean_inc(v___y_3971_);
lean_inc(v___y_3970_);
v___x_3983_ = lean_apply_14(v_f_3966_, v___x_3982_, v_s_3967_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, lean_box(0));
if (lean_ptr_tag(v___x_3983_) == 0)
{
lean_object* v_a_3984_; 
v_a_3984_ = lean_ctor_get(v___x_3983_, 0);
lean_inc(v_a_3984_);
lean_dec_ref_known(v___x_3983_, 1);
if (lean_obj_tag(v_a_3984_) == 0)
{
lean_object* v_a_3985_; lean_object* v___x_3987_; uint8_t v_isShared_3988_; uint8_t v_isSharedCheck_3993_; 
v_a_3985_ = lean_ctor_get(v_a_3984_, 0);
v_isSharedCheck_3993_ = !lean_is_exclusive(v_a_3984_);
if (v_isSharedCheck_3993_ == 0)
{
v___x_3987_ = v_a_3984_;
v_isShared_3988_ = v_isSharedCheck_3993_;
goto v_resetjp_3986_;
}
else
{
lean_inc(v_a_3985_);
lean_dec(v_a_3984_);
v___x_3987_ = lean_box(0);
v_isShared_3988_ = v_isSharedCheck_3993_;
goto v_resetjp_3986_;
}
v_resetjp_3986_:
{
lean_object* v___x_3990_; 
if (v_isShared_3988_ == 0)
{
v___x_3990_ = v___x_3987_;
goto v_reusejp_3989_;
}
else
{
lean_object* v_reuseFailAlloc_3992_; 
v_reuseFailAlloc_3992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3992_, 0, v_a_3985_);
v___x_3990_ = v_reuseFailAlloc_3992_;
goto v_reusejp_3989_;
}
v_reusejp_3989_:
{
uint8_t v_tag_3991_; 
v_tag_3991_ = 0;
struct lean_results_1 _res = {v___x_3990_, v_tag_3991_};
return _res;
}
}
}
else
{
lean_object* v_a_3994_; lean_object* v___x_3996_; uint8_t v_isShared_3997_; uint8_t v_isSharedCheck_4002_; 
v_a_3994_ = lean_ctor_get(v_a_3984_, 0);
v_isSharedCheck_4002_ = !lean_is_exclusive(v_a_3984_);
if (v_isSharedCheck_4002_ == 0)
{
v___x_3996_ = v_a_3984_;
v_isShared_3997_ = v_isSharedCheck_4002_;
goto v_resetjp_3995_;
}
else
{
lean_inc(v_a_3994_);
lean_dec(v_a_3984_);
v___x_3996_ = lean_box(0);
v_isShared_3997_ = v_isSharedCheck_4002_;
goto v_resetjp_3995_;
}
v_resetjp_3995_:
{
lean_object* v___x_3999_; 
if (v_isShared_3997_ == 0)
{
v___x_3999_ = v___x_3996_;
goto v_reusejp_3998_;
}
else
{
lean_object* v_reuseFailAlloc_4001_; 
v_reuseFailAlloc_4001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4001_, 0, v_a_3994_);
v___x_3999_ = v_reuseFailAlloc_4001_;
goto v_reusejp_3998_;
}
v_reusejp_3998_:
{
uint8_t v_tag_4000_; 
v_tag_4000_ = 0;
struct lean_results_1 _res = {v___x_3999_, v_tag_4000_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4003_; uint8_t v_tag_4004_; 
v_a_4003_ = lean_ctor_get(v___x_3983_, 0);
lean_inc(v_a_4003_);
lean_dec_ref_known(v___x_3983_, 1);
v_tag_4004_ = 1;
struct lean_results_1 _res = {v_a_4003_, v_tag_4004_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed(lean_object* v_f_4005_, lean_object* v_s_4006_, lean_object* v_a_4007_, lean_object* v_b_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_){
_start:
{
lean_object* v_res_4021_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(v_f_4005_, v_s_4006_, v_a_4007_, v_b_4008_, v___y_4009_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_);
v_res_4021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4021_, 0, _res.v0);
}
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v___y_4017_);
lean_dec_ref(v___y_4016_);
lean_dec(v___y_4015_);
lean_dec_ref(v___y_4014_);
lean_dec(v___y_4013_);
lean_dec_ref(v___y_4012_);
lean_dec(v___y_4011_);
lean_dec(v___y_4010_);
lean_dec(v___y_4009_);
return v_res_4021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(lean_object* v_map_4022_, lean_object* v_init_4023_, lean_object* v_f_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_){
_start:
{
lean_object* v___f_4037_; lean_object* v___y_4038_; uint8_t v___y_4039_; 
v___f_4037_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed), 16, 1);
lean_closure_set(v___f_4037_, 0, v_f_4024_);
lean_inc_ref(v_map_4022_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v___f_4037_, v_map_4022_, v_init_4023_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_);
v___y_4038_ = _res.v0;
v___y_4039_ = _res.v1;
}
if (v___y_4039_ == 0)
{
lean_object* v_a_4040_; uint8_t v_tag_4041_; 
v_a_4040_ = lean_ctor_get(v___y_4038_, 0);
lean_inc(v_a_4040_);
lean_dec(v___y_4038_);
v_tag_4041_ = 0;
struct lean_results_1 _res = {v_a_4040_, v_tag_4041_};
return _res;
}
else
{
uint8_t v_tag_4042_; 
v_tag_4042_ = 1;
struct lean_results_1 _res = {v___y_4038_, v_tag_4042_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___boxed(lean_object* v_map_4043_, lean_object* v_init_4044_, lean_object* v_f_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_){
_start:
{
lean_object* v_res_4058_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4043_, v_init_4044_, v_f_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_);
v_res_4058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4058_, 0, _res.v0);
}
lean_dec(v___y_4056_);
lean_dec_ref(v___y_4055_);
lean_dec(v___y_4054_);
lean_dec_ref(v___y_4053_);
lean_dec(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec(v___y_4050_);
lean_dec_ref(v___y_4049_);
lean_dec(v___y_4048_);
lean_dec(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec_ref(v_map_4043_);
return v_res_4058_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1(void){
_start:
{
lean_object* v___x_4061_; 
v___x_4061_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_4061_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(lean_object* v_u_4062_, lean_object* v_v_4063_, lean_object* v_k_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_a_4070_, lean_object* v_a_4071_, lean_object* v_a_4072_, lean_object* v_a_4073_, lean_object* v_a_4074_, lean_object* v_a_4075_){
_start:
{
lean_object* v___y_4078_; lean_object* v_ss_4079_; lean_object* v___y_4080_; lean_object* v___y_4081_; lean_object* v___y_4082_; lean_object* v___y_4083_; lean_object* v___y_4084_; lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___y_4089_; lean_object* v___y_4090_; lean_object* v___f_4100_; lean_object* v___f_4101_; lean_object* v___y_4102_; uint8_t v___y_4103_; 
lean_inc(v_v_4063_);
lean_inc_ref_n(v_k_4064_, 2);
v___f_4100_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed), 16, 2);
lean_closure_set(v___f_4100_, 0, v_k_4064_);
lean_closure_set(v___f_4100_, 1, v_v_4063_);
lean_inc(v_u_4062_);
v___f_4101_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed), 16, 2);
lean_closure_set(v___f_4101_, 0, v_k_4064_);
lean_closure_set(v___f_4101_, 1, v_u_4062_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4065_, v_a_4066_, v_a_4074_);
v___y_4102_ = _res.v0;
v___y_4103_ = _res.v1;
}
if (v___y_4103_ == 0)
{
lean_object* v_zero_x3f_4104_; lean_object* v___x_4105_; lean_object* v___y_4107_; lean_object* v___y_4108_; lean_object* v___y_4109_; lean_object* v___y_4110_; lean_object* v___y_4111_; lean_object* v___y_4112_; lean_object* v___y_4113_; lean_object* v___y_4114_; lean_object* v___y_4115_; lean_object* v___y_4116_; lean_object* v___y_4117_; lean_object* v___y_4118_; lean_object* v___y_4119_; lean_object* v_ts_4124_; lean_object* v___y_4125_; lean_object* v___y_4126_; lean_object* v___y_4127_; lean_object* v___y_4128_; lean_object* v___y_4129_; lean_object* v___y_4130_; lean_object* v___y_4131_; lean_object* v___y_4132_; lean_object* v___y_4133_; lean_object* v___y_4134_; lean_object* v___y_4135_; lean_object* v___x_4147_; uint8_t v___x_4148_; 
v_zero_x3f_4104_ = lean_ctor_get(v___y_4102_, 6);
lean_inc(v_zero_x3f_4104_);
lean_dec(v___y_4102_);
v___x_4105_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0));
lean_inc(v_v_4063_);
v___x_4147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4147_, 0, v_v_4063_);
v___x_4148_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4104_, v___x_4147_);
lean_dec_ref_known(v___x_4147_, 1);
if (v___x_4148_ == 0)
{
lean_object* v___x_4149_; lean_object* v___y_4150_; uint8_t v___y_4151_; 
v___x_4149_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4065_, v_a_4066_, v_a_4074_);
v___y_4150_ = _res.v0;
v___y_4151_ = _res.v1;
}
if (v___y_4151_ == 0)
{
lean_object* v___y_4153_; lean_object* v_targets_4157_; lean_object* v_size_4158_; uint8_t v___x_4159_; 
v_targets_4157_ = lean_ctor_get(v___y_4150_, 9);
lean_inc_ref(v_targets_4157_);
lean_dec(v___y_4150_);
v_size_4158_ = lean_ctor_get(v_targets_4157_, 2);
v___x_4159_ = lean_nat_dec_lt(v_v_4063_, v_size_4158_);
if (v___x_4159_ == 0)
{
lean_object* v___x_4160_; 
lean_dec_ref(v_targets_4157_);
v___x_4160_ = l_outOfBounds___redArg(v___x_4149_);
v___y_4153_ = v___x_4160_;
goto v___jp_4152_;
}
else
{
lean_object* v___x_4161_; 
v___x_4161_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4149_, v_targets_4157_, v_v_4063_);
lean_dec_ref(v_targets_4157_);
v___y_4153_ = v___x_4161_;
goto v___jp_4152_;
}
v___jp_4152_:
{
lean_object* v___y_4154_; uint8_t v___y_4155_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4153_, v___x_4105_, v___f_4101_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_, v_a_4069_, v_a_4070_, v_a_4071_, v_a_4072_, v_a_4073_, v_a_4074_, v_a_4075_);
v___y_4154_ = _res.v0;
v___y_4155_ = _res.v1;
}
lean_dec_ref(v___y_4153_);
if (v___y_4155_ == 0)
{
v_ts_4124_ = v___y_4154_;
v___y_4125_ = v_a_4065_;
v___y_4126_ = v_a_4066_;
v___y_4127_ = v_a_4067_;
v___y_4128_ = v_a_4068_;
v___y_4129_ = v_a_4069_;
v___y_4130_ = v_a_4070_;
v___y_4131_ = v_a_4071_;
v___y_4132_ = v_a_4072_;
v___y_4133_ = v_a_4073_;
v___y_4134_ = v_a_4074_;
v___y_4135_ = v_a_4075_;
goto v___jp_4123_;
}
else
{
uint8_t v_tag_4156_; 
lean_dec(v_zero_x3f_4104_);
lean_dec_ref(v___f_4100_);
lean_dec_ref(v_k_4064_);
lean_dec(v_v_4063_);
lean_dec(v_u_4062_);
v_tag_4156_ = 1;
struct lean_results_1 _res = {v___y_4154_, v_tag_4156_};
return _res;
}
}
}
else
{
uint8_t v_tag_4162_; 
lean_dec(v_zero_x3f_4104_);
lean_dec_ref(v___f_4101_);
lean_dec_ref(v___f_4100_);
lean_dec_ref(v_k_4064_);
lean_dec(v_v_4063_);
lean_dec(v_u_4062_);
v_tag_4162_ = 1;
struct lean_results_1 _res = {v___y_4150_, v_tag_4162_};
return _res;
}
}
else
{
lean_dec_ref(v___f_4101_);
v_ts_4124_ = v___x_4105_;
v___y_4125_ = v_a_4065_;
v___y_4126_ = v_a_4066_;
v___y_4127_ = v_a_4067_;
v___y_4128_ = v_a_4068_;
v___y_4129_ = v_a_4069_;
v___y_4130_ = v_a_4070_;
v___y_4131_ = v_a_4071_;
v___y_4132_ = v_a_4072_;
v___y_4133_ = v_a_4073_;
v___y_4134_ = v_a_4074_;
v___y_4135_ = v_a_4075_;
goto v___jp_4123_;
}
v___jp_4106_:
{
lean_object* v___y_4120_; uint8_t v___y_4121_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4119_, v___x_4105_, v___f_4100_, v___y_4112_, v___y_4117_, v___y_4115_, v___y_4116_, v___y_4111_, v___y_4118_, v___y_4107_, v___y_4109_, v___y_4113_, v___y_4108_, v___y_4110_);
v___y_4120_ = _res.v0;
v___y_4121_ = _res.v1;
}
lean_dec_ref(v___y_4119_);
if (v___y_4121_ == 0)
{
v___y_4078_ = v___y_4114_;
v_ss_4079_ = v___y_4120_;
v___y_4080_ = v___y_4112_;
v___y_4081_ = v___y_4117_;
v___y_4082_ = v___y_4115_;
v___y_4083_ = v___y_4116_;
v___y_4084_ = v___y_4111_;
v___y_4085_ = v___y_4118_;
v___y_4086_ = v___y_4107_;
v___y_4087_ = v___y_4109_;
v___y_4088_ = v___y_4113_;
v___y_4089_ = v___y_4108_;
v___y_4090_ = v___y_4110_;
goto v___jp_4077_;
}
else
{
uint8_t v_tag_4122_; 
lean_dec_ref(v___y_4114_);
lean_dec_ref(v_k_4064_);
lean_dec(v_v_4063_);
lean_dec(v_u_4062_);
v_tag_4122_ = 1;
struct lean_results_1 _res = {v___y_4120_, v_tag_4122_};
return _res;
}
}
v___jp_4123_:
{
lean_object* v___x_4136_; uint8_t v___x_4137_; 
lean_inc(v_u_4062_);
v___x_4136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4136_, 0, v_u_4062_);
v___x_4137_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4104_, v___x_4136_);
lean_dec_ref_known(v___x_4136_, 1);
lean_dec(v_zero_x3f_4104_);
if (v___x_4137_ == 0)
{
lean_object* v___x_4138_; lean_object* v___y_4139_; uint8_t v___y_4140_; 
v___x_4138_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v___y_4125_, v___y_4126_, v___y_4134_);
v___y_4139_ = _res.v0;
v___y_4140_ = _res.v1;
}
if (v___y_4140_ == 0)
{
lean_object* v_sources_4141_; lean_object* v_size_4142_; uint8_t v___x_4143_; 
v_sources_4141_ = lean_ctor_get(v___y_4139_, 8);
lean_inc_ref(v_sources_4141_);
lean_dec(v___y_4139_);
v_size_4142_ = lean_ctor_get(v_sources_4141_, 2);
v___x_4143_ = lean_nat_dec_lt(v_u_4062_, v_size_4142_);
if (v___x_4143_ == 0)
{
lean_object* v___x_4144_; 
lean_dec_ref(v_sources_4141_);
v___x_4144_ = l_outOfBounds___redArg(v___x_4138_);
v___y_4107_ = v___y_4131_;
v___y_4108_ = v___y_4134_;
v___y_4109_ = v___y_4132_;
v___y_4110_ = v___y_4135_;
v___y_4111_ = v___y_4129_;
v___y_4112_ = v___y_4125_;
v___y_4113_ = v___y_4133_;
v___y_4114_ = v_ts_4124_;
v___y_4115_ = v___y_4127_;
v___y_4116_ = v___y_4128_;
v___y_4117_ = v___y_4126_;
v___y_4118_ = v___y_4130_;
v___y_4119_ = v___x_4144_;
goto v___jp_4106_;
}
else
{
lean_object* v___x_4145_; 
v___x_4145_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4138_, v_sources_4141_, v_u_4062_);
lean_dec_ref(v_sources_4141_);
v___y_4107_ = v___y_4131_;
v___y_4108_ = v___y_4134_;
v___y_4109_ = v___y_4132_;
v___y_4110_ = v___y_4135_;
v___y_4111_ = v___y_4129_;
v___y_4112_ = v___y_4125_;
v___y_4113_ = v___y_4133_;
v___y_4114_ = v_ts_4124_;
v___y_4115_ = v___y_4127_;
v___y_4116_ = v___y_4128_;
v___y_4117_ = v___y_4126_;
v___y_4118_ = v___y_4130_;
v___y_4119_ = v___x_4145_;
goto v___jp_4106_;
}
}
else
{
uint8_t v_tag_4146_; 
lean_dec_ref(v_ts_4124_);
lean_dec_ref(v___f_4100_);
lean_dec_ref(v_k_4064_);
lean_dec(v_v_4063_);
lean_dec(v_u_4062_);
v_tag_4146_ = 1;
struct lean_results_1 _res = {v___y_4139_, v_tag_4146_};
return _res;
}
}
else
{
lean_dec_ref(v___f_4100_);
v___y_4078_ = v_ts_4124_;
v_ss_4079_ = v___x_4105_;
v___y_4080_ = v___y_4125_;
v___y_4081_ = v___y_4126_;
v___y_4082_ = v___y_4127_;
v___y_4083_ = v___y_4128_;
v___y_4084_ = v___y_4129_;
v___y_4085_ = v___y_4130_;
v___y_4086_ = v___y_4131_;
v___y_4087_ = v___y_4132_;
v___y_4088_ = v___y_4133_;
v___y_4089_ = v___y_4134_;
v___y_4090_ = v___y_4135_;
goto v___jp_4077_;
}
}
}
else
{
uint8_t v_tag_4163_; 
lean_dec_ref(v___f_4101_);
lean_dec_ref(v___f_4100_);
lean_dec_ref(v_k_4064_);
lean_dec(v_v_4063_);
lean_dec(v_u_4062_);
v_tag_4163_ = 1;
struct lean_results_1 _res = {v___y_4102_, v_tag_4163_};
return _res;
}
v___jp_4077_:
{
lean_object* v___x_4091_; size_t v_sz_4092_; size_t v___x_4093_; lean_object* v___y_4094_; uint8_t v___y_4095_; 
v___x_4091_ = lean_box(0);
v_sz_4092_ = lean_array_size(v___y_4078_);
v___x_4093_ = ((size_t)0ULL);
lean_inc(v_u_4062_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v_k_4064_, v_u_4062_, v_v_4063_, v___y_4078_, v_sz_4092_, v___x_4093_, v___x_4091_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_);
v___y_4094_ = _res.v0;
v___y_4095_ = _res.v1;
}
if (v___y_4095_ == 0)
{
size_t v_sz_4096_; lean_object* v___y_4097_; uint8_t v___y_4098_; 
lean_dec(v___y_4094_);
v_sz_4096_ = lean_array_size(v_ss_4079_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_4064_, v_v_4063_, v_u_4062_, v___y_4078_, v_ss_4079_, v_sz_4096_, v___x_4093_, v___x_4091_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_);
v___y_4097_ = _res.v0;
v___y_4098_ = _res.v1;
}
lean_dec_ref(v_ss_4079_);
lean_dec_ref(v___y_4078_);
lean_dec(v_u_4062_);
if (v___y_4098_ == 0)
{
uint8_t v_tag_4099_; 
lean_dec(v___y_4097_);
v_tag_4099_ = 0;
struct lean_results_1 _res = {v___x_4091_, v_tag_4099_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4097_, v___y_4098_};
return _res;
}
}
else
{
lean_dec_ref(v_ss_4079_);
lean_dec_ref(v___y_4078_);
lean_dec_ref(v_k_4064_);
lean_dec(v_v_4063_);
lean_dec(v_u_4062_);
struct lean_results_1 _res = {v___y_4094_, v___y_4095_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___boxed(lean_object* v_u_4164_, lean_object* v_v_4165_, lean_object* v_k_4166_, lean_object* v_a_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_, lean_object* v_a_4174_, lean_object* v_a_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_, lean_object* v_a_4178_){
_start:
{
lean_object* v_res_4179_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_4164_, v_v_4165_, v_k_4166_, v_a_4167_, v_a_4168_, v_a_4169_, v_a_4170_, v_a_4171_, v_a_4172_, v_a_4173_, v_a_4174_, v_a_4175_, v_a_4176_, v_a_4177_);
v_res_4179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4179_, 0, _res.v0);
}
lean_dec(v_a_4177_);
lean_dec_ref(v_a_4176_);
lean_dec(v_a_4175_);
lean_dec_ref(v_a_4174_);
lean_dec(v_a_4173_);
lean_dec_ref(v_a_4172_);
lean_dec(v_a_4171_);
lean_dec_ref(v_a_4170_);
lean_dec(v_a_4169_);
lean_dec(v_a_4168_);
lean_dec(v_a_4167_);
return v_res_4179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(lean_object* v_00_u03c3_4180_, lean_object* v_00_u03b2_4181_, lean_object* v_map_4182_, lean_object* v_init_4183_, lean_object* v_f_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_){
_start:
{
return l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4182_, v_init_4183_, v_f_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_, v___y_4195_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_4199_ = _args[0];
lean_object* v_00_u03b2_4200_ = _args[1];
lean_object* v_map_4201_ = _args[2];
lean_object* v_init_4202_ = _args[3];
lean_object* v_f_4203_ = _args[4];
lean_object* v___y_4204_ = _args[5];
lean_object* v___y_4205_ = _args[6];
lean_object* v___y_4206_ = _args[7];
lean_object* v___y_4207_ = _args[8];
lean_object* v___y_4208_ = _args[9];
lean_object* v___y_4209_ = _args[10];
lean_object* v___y_4210_ = _args[11];
lean_object* v___y_4211_ = _args[12];
lean_object* v___y_4212_ = _args[13];
lean_object* v___y_4213_ = _args[14];
lean_object* v___y_4214_ = _args[15];
lean_object* v___y_4215_ = _args[16];
_start:
{
lean_object* v_res_4216_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(v_00_u03c3_4199_, v_00_u03b2_4200_, v_map_4201_, v_init_4202_, v_f_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_);
v_res_4216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4216_, 0, _res.v0);
}
lean_dec(v___y_4214_);
lean_dec_ref(v___y_4213_);
lean_dec(v___y_4212_);
lean_dec_ref(v___y_4211_);
lean_dec(v___y_4210_);
lean_dec_ref(v___y_4209_);
lean_dec(v___y_4208_);
lean_dec_ref(v___y_4207_);
lean_dec(v___y_4206_);
lean_dec(v___y_4205_);
lean_dec(v___y_4204_);
lean_dec_ref(v_map_4201_);
return v_res_4216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(lean_object* v_map_4217_, lean_object* v_f_4218_, lean_object* v_init_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_, lean_object* v___y_4225_, lean_object* v___y_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4218_, v_map_4217_, v_init_4219_, v___y_4220_, v___y_4221_, v___y_4222_, v___y_4223_, v___y_4224_, v___y_4225_, v___y_4226_, v___y_4227_, v___y_4228_, v___y_4229_, v___y_4230_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg___boxed(lean_object* v_map_4234_, lean_object* v_f_4235_, lean_object* v_init_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_){
_start:
{
lean_object* v_res_4249_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(v_map_4234_, v_f_4235_, v_init_4236_, v___y_4237_, v___y_4238_, v___y_4239_, v___y_4240_, v___y_4241_, v___y_4242_, v___y_4243_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_);
v_res_4249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4249_, 0, _res.v0);
}
lean_dec(v___y_4247_);
lean_dec_ref(v___y_4246_);
lean_dec(v___y_4245_);
lean_dec_ref(v___y_4244_);
lean_dec(v___y_4243_);
lean_dec_ref(v___y_4242_);
lean_dec(v___y_4241_);
lean_dec_ref(v___y_4240_);
lean_dec(v___y_4239_);
lean_dec(v___y_4238_);
lean_dec(v___y_4237_);
return v_res_4249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(lean_object* v_00_u03c3_4250_, lean_object* v_00_u03c3_4251_, lean_object* v_00_u03b2_4252_, lean_object* v_map_4253_, lean_object* v_f_4254_, lean_object* v_init_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4254_, v_map_4253_, v_init_4255_, v___y_4256_, v___y_4257_, v___y_4258_, v___y_4259_, v___y_4260_, v___y_4261_, v___y_4262_, v___y_4263_, v___y_4264_, v___y_4265_, v___y_4266_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_4270_ = _args[0];
lean_object* v_00_u03c3_4271_ = _args[1];
lean_object* v_00_u03b2_4272_ = _args[2];
lean_object* v_map_4273_ = _args[3];
lean_object* v_f_4274_ = _args[4];
lean_object* v_init_4275_ = _args[5];
lean_object* v___y_4276_ = _args[6];
lean_object* v___y_4277_ = _args[7];
lean_object* v___y_4278_ = _args[8];
lean_object* v___y_4279_ = _args[9];
lean_object* v___y_4280_ = _args[10];
lean_object* v___y_4281_ = _args[11];
lean_object* v___y_4282_ = _args[12];
lean_object* v___y_4283_ = _args[13];
lean_object* v___y_4284_ = _args[14];
lean_object* v___y_4285_ = _args[15];
lean_object* v___y_4286_ = _args[16];
lean_object* v___y_4287_ = _args[17];
_start:
{
lean_object* v_res_4288_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(v_00_u03c3_4270_, v_00_u03c3_4271_, v_00_u03b2_4272_, v_map_4273_, v_f_4274_, v_init_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_);
v_res_4288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4288_, 0, _res.v0);
}
lean_dec(v___y_4286_);
lean_dec_ref(v___y_4285_);
lean_dec(v___y_4284_);
lean_dec_ref(v___y_4283_);
lean_dec(v___y_4282_);
lean_dec_ref(v___y_4281_);
lean_dec(v___y_4280_);
lean_dec_ref(v___y_4279_);
lean_dec(v___y_4278_);
lean_dec(v___y_4277_);
lean_dec(v___y_4276_);
return v_res_4288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(lean_object* v_00_u03c3_4289_, lean_object* v_00_u03c3_4290_, lean_object* v_00_u03b1_4291_, lean_object* v_00_u03b2_4292_, lean_object* v_f_4293_, lean_object* v_x_4294_, lean_object* v_x_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4293_, v_x_4294_, v_x_4295_, v___y_4296_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_, v___y_4305_, v___y_4306_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_00_u03c3_4310_ = _args[0];
lean_object* v_00_u03c3_4311_ = _args[1];
lean_object* v_00_u03b1_4312_ = _args[2];
lean_object* v_00_u03b2_4313_ = _args[3];
lean_object* v_f_4314_ = _args[4];
lean_object* v_x_4315_ = _args[5];
lean_object* v_x_4316_ = _args[6];
lean_object* v___y_4317_ = _args[7];
lean_object* v___y_4318_ = _args[8];
lean_object* v___y_4319_ = _args[9];
lean_object* v___y_4320_ = _args[10];
lean_object* v___y_4321_ = _args[11];
lean_object* v___y_4322_ = _args[12];
lean_object* v___y_4323_ = _args[13];
lean_object* v___y_4324_ = _args[14];
lean_object* v___y_4325_ = _args[15];
lean_object* v___y_4326_ = _args[16];
lean_object* v___y_4327_ = _args[17];
lean_object* v___y_4328_ = _args[18];
_start:
{
lean_object* v_res_4329_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(v_00_u03c3_4310_, v_00_u03c3_4311_, v_00_u03b1_4312_, v_00_u03b2_4313_, v_f_4314_, v_x_4315_, v_x_4316_, v___y_4317_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_, v___y_4322_, v___y_4323_, v___y_4324_, v___y_4325_, v___y_4326_, v___y_4327_);
v_res_4329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4329_, 0, _res.v0);
}
lean_dec(v___y_4327_);
lean_dec_ref(v___y_4326_);
lean_dec(v___y_4325_);
lean_dec_ref(v___y_4324_);
lean_dec(v___y_4323_);
lean_dec_ref(v___y_4322_);
lean_dec(v___y_4321_);
lean_dec_ref(v___y_4320_);
lean_dec(v___y_4319_);
lean_dec(v___y_4318_);
lean_dec(v___y_4317_);
return v_res_4329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(lean_object* v_00_u03b1_4330_, lean_object* v_00_u03b2_4331_, lean_object* v_00_u03c3_4332_, lean_object* v_00_u03c3_4333_, lean_object* v_f_4334_, lean_object* v_as_4335_, size_t v_i_4336_, size_t v_stop_4337_, lean_object* v_b_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_, lean_object* v___y_4349_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4334_, v_as_4335_, v_i_4336_, v_stop_4337_, v_b_4338_, v___y_4339_, v___y_4340_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_, v___y_4345_, v___y_4346_, v___y_4347_, v___y_4348_, v___y_4349_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___boxed(lean_object** _args){
lean_object* v_00_u03b1_4353_ = _args[0];
lean_object* v_00_u03b2_4354_ = _args[1];
lean_object* v_00_u03c3_4355_ = _args[2];
lean_object* v_00_u03c3_4356_ = _args[3];
lean_object* v_f_4357_ = _args[4];
lean_object* v_as_4358_ = _args[5];
lean_object* v_i_4359_ = _args[6];
lean_object* v_stop_4360_ = _args[7];
lean_object* v_b_4361_ = _args[8];
lean_object* v___y_4362_ = _args[9];
lean_object* v___y_4363_ = _args[10];
lean_object* v___y_4364_ = _args[11];
lean_object* v___y_4365_ = _args[12];
lean_object* v___y_4366_ = _args[13];
lean_object* v___y_4367_ = _args[14];
lean_object* v___y_4368_ = _args[15];
lean_object* v___y_4369_ = _args[16];
lean_object* v___y_4370_ = _args[17];
lean_object* v___y_4371_ = _args[18];
lean_object* v___y_4372_ = _args[19];
lean_object* v___y_4373_ = _args[20];
_start:
{
size_t v_i_boxed_4374_; size_t v_stop_boxed_4375_; lean_object* v_res_4376_; 
v_i_boxed_4374_ = lean_unbox_usize(v_i_4359_);
lean_dec(v_i_4359_);
v_stop_boxed_4375_ = lean_unbox_usize(v_stop_4360_);
lean_dec(v_stop_4360_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(v_00_u03b1_4353_, v_00_u03b2_4354_, v_00_u03c3_4355_, v_00_u03c3_4356_, v_f_4357_, v_as_4358_, v_i_boxed_4374_, v_stop_boxed_4375_, v_b_4361_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_, v___y_4366_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_);
v_res_4376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4376_, 0, _res.v0);
}
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
lean_dec(v___y_4370_);
lean_dec_ref(v___y_4369_);
lean_dec(v___y_4368_);
lean_dec_ref(v___y_4367_);
lean_dec(v___y_4366_);
lean_dec_ref(v___y_4365_);
lean_dec(v___y_4364_);
lean_dec(v___y_4363_);
lean_dec(v___y_4362_);
lean_dec_ref(v_as_4358_);
return v_res_4376_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(lean_object* v_00_u03c3_4377_, lean_object* v_00_u03c3_4378_, lean_object* v_00_u03b1_4379_, lean_object* v_00_u03b2_4380_, lean_object* v_f_4381_, lean_object* v_keys_4382_, lean_object* v_vals_4383_, lean_object* v_heq_4384_, lean_object* v_i_4385_, lean_object* v_acc_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_, lean_object* v___y_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4381_, v_keys_4382_, v_vals_4383_, v_i_4385_, v_acc_4386_, v___y_4387_, v___y_4388_, v___y_4389_, v___y_4390_, v___y_4391_, v___y_4392_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_, v___y_4397_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___boxed(lean_object** _args){
lean_object* v_00_u03c3_4401_ = _args[0];
lean_object* v_00_u03c3_4402_ = _args[1];
lean_object* v_00_u03b1_4403_ = _args[2];
lean_object* v_00_u03b2_4404_ = _args[3];
lean_object* v_f_4405_ = _args[4];
lean_object* v_keys_4406_ = _args[5];
lean_object* v_vals_4407_ = _args[6];
lean_object* v_heq_4408_ = _args[7];
lean_object* v_i_4409_ = _args[8];
lean_object* v_acc_4410_ = _args[9];
lean_object* v___y_4411_ = _args[10];
lean_object* v___y_4412_ = _args[11];
lean_object* v___y_4413_ = _args[12];
lean_object* v___y_4414_ = _args[13];
lean_object* v___y_4415_ = _args[14];
lean_object* v___y_4416_ = _args[15];
lean_object* v___y_4417_ = _args[16];
lean_object* v___y_4418_ = _args[17];
lean_object* v___y_4419_ = _args[18];
lean_object* v___y_4420_ = _args[19];
lean_object* v___y_4421_ = _args[20];
lean_object* v___y_4422_ = _args[21];
_start:
{
lean_object* v_res_4423_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(v_00_u03c3_4401_, v_00_u03c3_4402_, v_00_u03b1_4403_, v_00_u03b2_4404_, v_f_4405_, v_keys_4406_, v_vals_4407_, v_heq_4408_, v_i_4409_, v_acc_4410_, v___y_4411_, v___y_4412_, v___y_4413_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_);
v_res_4423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4423_, 0, _res.v0);
}
lean_dec(v___y_4421_);
lean_dec_ref(v___y_4420_);
lean_dec(v___y_4419_);
lean_dec_ref(v___y_4418_);
lean_dec(v___y_4417_);
lean_dec_ref(v___y_4416_);
lean_dec(v___y_4415_);
lean_dec_ref(v___y_4414_);
lean_dec(v___y_4413_);
lean_dec(v___y_4412_);
lean_dec(v___y_4411_);
lean_dec_ref(v_vals_4407_);
lean_dec_ref(v_keys_4406_);
return v_res_4423_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_addEdge___closed__2(void){
_start:
{
lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; 
v___x_4430_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_4431_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_4432_ = l_Lean_Name_append(v___x_4431_, v___x_4430_);
return v___x_4432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_addEdge(lean_object* v_u_4433_, lean_object* v_v_4434_, lean_object* v_k_4435_, lean_object* v_h_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_, lean_object* v_a_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_, lean_object* v_a_4442_, lean_object* v_a_4443_, lean_object* v_a_4444_, lean_object* v_a_4445_, lean_object* v_a_4446_, lean_object* v_a_4447_){
_start:
{
lean_object* v___y_4450_; lean_object* v___y_4451_; lean_object* v___y_4452_; lean_object* v___y_4453_; lean_object* v___y_4454_; lean_object* v___y_4455_; lean_object* v___y_4456_; lean_object* v___y_4457_; lean_object* v___y_4458_; lean_object* v___y_4459_; lean_object* v___y_4460_; lean_object* v___y_4481_; lean_object* v___y_4482_; lean_object* v___y_4483_; lean_object* v___y_4484_; lean_object* v___y_4485_; lean_object* v___y_4486_; lean_object* v___y_4487_; lean_object* v___y_4488_; lean_object* v___y_4489_; lean_object* v___y_4490_; lean_object* v___y_4491_; lean_object* v___y_4505_; uint8_t v___y_4506_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_4438_);
v___y_4505_ = _res.v0;
v___y_4506_ = _res.v1;
}
if (v___y_4506_ == 0)
{
uint8_t v___x_4507_; 
v___x_4507_ = lean_unbox(v___y_4505_);
lean_dec(v___y_4505_);
if (v___x_4507_ == 0)
{
uint8_t v___x_4508_; 
v___x_4508_ = lean_nat_dec_eq(v_u_4433_, v_v_4434_);
if (v___x_4508_ == 0)
{
lean_object* v_toCold_4509_; lean_object* v_options_4510_; uint8_t v_hasTrace_4511_; 
v_toCold_4509_ = lean_ctor_get(v_a_4446_, 0);
v_options_4510_ = lean_ctor_get(v_toCold_4509_, 2);
v_hasTrace_4511_ = lean_ctor_get_uint8(v_options_4510_, sizeof(void*)*1);
if (v_hasTrace_4511_ == 0)
{
v___y_4481_ = v_a_4437_;
v___y_4482_ = v_a_4438_;
v___y_4483_ = v_a_4439_;
v___y_4484_ = v_a_4440_;
v___y_4485_ = v_a_4441_;
v___y_4486_ = v_a_4442_;
v___y_4487_ = v_a_4443_;
v___y_4488_ = v_a_4444_;
v___y_4489_ = v_a_4445_;
v___y_4490_ = v_a_4446_;
v___y_4491_ = v_a_4447_;
goto v___jp_4480_;
}
else
{
lean_object* v_inheritedTraceOptions_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; uint8_t v___x_4515_; 
v_inheritedTraceOptions_4512_ = lean_ctor_get(v_toCold_4509_, 11);
v___x_4513_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_4514_ = lean_obj_once(&l_Lean_Meta_Grind_Order_addEdge___closed__2, &l_Lean_Meta_Grind_Order_addEdge___closed__2_once, _init_l_Lean_Meta_Grind_Order_addEdge___closed__2);
v___x_4515_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4512_, v_options_4510_, v___x_4514_);
if (v___x_4515_ == 0)
{
v___y_4481_ = v_a_4437_;
v___y_4482_ = v_a_4438_;
v___y_4483_ = v_a_4439_;
v___y_4484_ = v_a_4440_;
v___y_4485_ = v_a_4441_;
v___y_4486_ = v_a_4442_;
v___y_4487_ = v_a_4443_;
v___y_4488_ = v_a_4444_;
v___y_4489_ = v_a_4445_;
v___y_4490_ = v_a_4446_;
v___y_4491_ = v_a_4447_;
goto v___jp_4480_;
}
else
{
lean_object* v___y_4516_; uint8_t v___y_4517_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_4433_, v_a_4437_, v_a_4438_, v_a_4446_);
v___y_4516_ = _res.v0;
v___y_4517_ = _res.v1;
}
if (v___y_4517_ == 0)
{
lean_object* v___y_4518_; uint8_t v___y_4519_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_4434_, v_a_4437_, v_a_4438_, v_a_4446_);
v___y_4518_ = _res.v0;
v___y_4519_ = _res.v1;
}
if (v___y_4519_ == 0)
{
lean_object* v_k_4520_; uint8_t v_strict_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; lean_object* v___x_4526_; lean_object* v___x_4527_; lean_object* v___y_4529_; 
v_k_4520_ = lean_ctor_get(v_k_4435_, 0);
v_strict_4521_ = lean_ctor_get_uint8(v_k_4435_, sizeof(void*)*1);
v___x_4522_ = l_Lean_MessageData_ofExpr(v___y_4516_);
v___x_4523_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_4524_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4524_, 0, v___x_4522_);
lean_ctor_set(v___x_4524_, 1, v___x_4523_);
v___x_4525_ = l_Lean_MessageData_ofExpr(v___y_4518_);
v___x_4526_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4526_, 0, v___x_4524_);
lean_ctor_set(v___x_4526_, 1, v___x_4525_);
v___x_4527_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4527_, 0, v___x_4526_);
lean_ctor_set(v___x_4527_, 1, v___x_4523_);
if (v_strict_4521_ == 0)
{
lean_object* v___x_4535_; 
v___x_4535_ = l_Int_repr(v_k_4520_);
v___y_4529_ = v___x_4535_;
goto v___jp_4528_;
}
else
{
lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; 
v___x_4536_ = l_Int_repr(v_k_4520_);
v___x_4537_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_4538_ = lean_string_append(v___x_4536_, v___x_4537_);
v___y_4529_ = v___x_4538_;
goto v___jp_4528_;
}
v___jp_4528_:
{
lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___y_4533_; uint8_t v___y_4534_; 
v___x_4530_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4530_, 0, v___y_4529_);
v___x_4531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4531_, 0, v___x_4530_);
v___x_4532_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4532_, 0, v___x_4527_);
lean_ctor_set(v___x_4532_, 1, v___x_4531_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_4513_, v___x_4532_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
v___y_4533_ = _res.v0;
v___y_4534_ = _res.v1;
}
if (v___y_4534_ == 0)
{
lean_dec(v___y_4533_);
v___y_4481_ = v_a_4437_;
v___y_4482_ = v_a_4438_;
v___y_4483_ = v_a_4439_;
v___y_4484_ = v_a_4440_;
v___y_4485_ = v_a_4441_;
v___y_4486_ = v_a_4442_;
v___y_4487_ = v_a_4443_;
v___y_4488_ = v_a_4444_;
v___y_4489_ = v_a_4445_;
v___y_4490_ = v_a_4446_;
v___y_4491_ = v_a_4447_;
goto v___jp_4480_;
}
else
{
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
struct lean_results_1 _res = {v___y_4533_, v___y_4534_};
return _res;
}
}
}
else
{
uint8_t v_tag_4539_; 
lean_dec(v___y_4516_);
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
v_tag_4539_ = 1;
struct lean_results_1 _res = {v___y_4518_, v_tag_4539_};
return _res;
}
}
else
{
uint8_t v_tag_4540_; 
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
v_tag_4540_ = 1;
struct lean_results_1 _res = {v___y_4516_, v_tag_4540_};
return _res;
}
}
}
}
else
{
uint8_t v___x_4541_; 
lean_dec(v_v_4434_);
v___x_4541_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v_k_4435_);
if (v___x_4541_ == 0)
{
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_u_4433_);
goto v___jp_4502_;
}
else
{
lean_object* v___y_4542_; uint8_t v___y_4543_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_4433_, v_a_4437_, v_a_4438_, v_a_4446_);
v___y_4542_ = _res.v0;
v___y_4543_ = _res.v1;
}
lean_dec(v_u_4433_);
if (v___y_4543_ == 0)
{
lean_object* v___y_4544_; uint8_t v___y_4545_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkSelfUnsatProof(v___y_4542_, v_k_4435_, v_h_4436_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_, v_a_4441_, v_a_4442_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
v___y_4544_ = _res.v0;
v___y_4545_ = _res.v1;
}
lean_dec_ref(v_k_4435_);
if (v___y_4545_ == 0)
{
lean_object* v___y_4546_; uint8_t v___y_4547_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_closeGoal(v___y_4544_, v_a_4438_, v_a_4439_, v_a_4440_, v_a_4441_, v_a_4442_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
v___y_4546_ = _res.v0;
v___y_4547_ = _res.v1;
}
if (v___y_4547_ == 0)
{
lean_dec(v___y_4546_);
goto v___jp_4502_;
}
else
{
struct lean_results_1 _res = {v___y_4546_, v___y_4547_};
return _res;
}
}
else
{
uint8_t v_tag_4548_; 
v_tag_4548_ = 1;
struct lean_results_1 _res = {v___y_4544_, v_tag_4548_};
return _res;
}
}
else
{
uint8_t v_tag_4549_; 
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
v_tag_4549_ = 1;
struct lean_results_1 _res = {v___y_4542_, v_tag_4549_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4550_; uint8_t v_tag_4551_; 
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
v___x_4550_ = lean_box(0);
v_tag_4551_ = 0;
struct lean_results_1 _res = {v___x_4550_, v_tag_4551_};
return _res;
}
}
else
{
uint8_t v_tag_4552_; 
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
v_tag_4552_ = 1;
struct lean_results_1 _res = {v___y_4505_, v_tag_4552_};
return _res;
}
v___jp_4449_:
{
lean_object* v___y_4461_; uint8_t v___y_4462_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_4433_, v_v_4434_, v_k_4435_, v___y_4450_, v___y_4451_, v___y_4459_);
v___y_4461_ = _res.v0;
v___y_4462_ = _res.v1;
}
if (v___y_4462_ == 0)
{
uint8_t v___x_4463_; 
v___x_4463_ = lean_unbox(v___y_4461_);
lean_dec(v___y_4461_);
if (v___x_4463_ == 0)
{
lean_object* v___x_4464_; uint8_t v_tag_4465_; 
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
v___x_4464_ = lean_box(0);
v_tag_4465_ = 0;
struct lean_results_1 _res = {v___x_4464_, v_tag_4465_};
return _res;
}
else
{
lean_object* v___y_4466_; uint8_t v___y_4467_; 
lean_inc_ref(v_k_4435_);
lean_inc(v_v_4434_);
lean_inc(v_u_4433_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_4433_, v_v_4434_, v_k_4435_, v___y_4450_, v___y_4451_);
v___y_4466_ = _res.v0;
v___y_4467_ = _res.v1;
}
if (v___y_4467_ == 0)
{
lean_object* v___x_4468_; lean_object* v___y_4469_; uint8_t v___y_4470_; 
lean_dec(v___y_4466_);
lean_inc_ref(v_k_4435_);
lean_inc_n(v_u_4433_, 2);
v___x_4468_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4468_, 0, v_u_4433_);
lean_ctor_set(v___x_4468_, 1, v_k_4435_);
lean_ctor_set(v___x_4468_, 2, v_h_4436_);
lean_inc(v_v_4434_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_4433_, v_v_4434_, v___x_4468_, v___y_4450_, v___y_4451_);
v___y_4469_ = _res.v0;
v___y_4470_ = _res.v1;
}
if (v___y_4470_ == 0)
{
lean_object* v___y_4471_; uint8_t v___y_4472_; 
lean_dec(v___y_4469_);
lean_inc(v_v_4434_);
lean_inc(v_u_4433_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_4433_, v_v_4434_, v_k_4435_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_, v___y_4460_);
v___y_4471_ = _res.v0;
v___y_4472_ = _res.v1;
}
if (v___y_4472_ == 0)
{
lean_object* v___y_4473_; uint8_t v___y_4474_; 
lean_dec(v___y_4471_);
lean_inc_ref(v_k_4435_);
lean_inc(v_v_4434_);
lean_inc(v_u_4433_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_4433_, v_v_4434_, v_k_4435_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_, v___y_4460_);
v___y_4473_ = _res.v0;
v___y_4474_ = _res.v1;
}
if (v___y_4474_ == 0)
{
lean_object* v___y_4475_; uint8_t v___y_4476_; 
lean_dec(v___y_4473_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_4433_, v_v_4434_, v_k_4435_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_, v___y_4460_);
v___y_4475_ = _res.v0;
v___y_4476_ = _res.v1;
}
if (v___y_4476_ == 0)
{
lean_dec(v___y_4475_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_, v___y_4460_);
}
else
{
struct lean_results_1 _res = {v___y_4475_, v___y_4476_};
return _res;
}
}
else
{
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
struct lean_results_1 _res = {v___y_4473_, v___y_4474_};
return _res;
}
}
else
{
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
struct lean_results_1 _res = {v___y_4471_, v___y_4472_};
return _res;
}
}
else
{
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
struct lean_results_1 _res = {v___y_4469_, v___y_4470_};
return _res;
}
}
else
{
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
struct lean_results_1 _res = {v___y_4466_, v___y_4467_};
return _res;
}
}
}
else
{
uint8_t v_tag_4479_; 
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
v_tag_4479_ = 1;
struct lean_results_1 _res = {v___y_4461_, v_tag_4479_};
return _res;
}
}
v___jp_4480_:
{
lean_object* v___y_4492_; uint8_t v___y_4493_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_4434_, v_u_4433_, v___y_4481_, v___y_4482_, v___y_4490_);
v___y_4492_ = _res.v0;
v___y_4493_ = _res.v1;
}
if (v___y_4493_ == 0)
{
if (lean_obj_tag(v___y_4492_) == 1)
{
lean_object* v_val_4494_; lean_object* v___x_4495_; uint8_t v___x_4496_; 
v_val_4494_ = lean_ctor_get(v___y_4492_, 0);
lean_inc_n(v_val_4494_, 2);
lean_dec_ref_known(v___y_4492_, 1);
v___x_4495_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_4435_, v_val_4494_);
v___x_4496_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_4495_);
lean_dec_ref(v___x_4495_);
if (v___x_4496_ == 0)
{
lean_dec(v_val_4494_);
v___y_4450_ = v___y_4481_;
v___y_4451_ = v___y_4482_;
v___y_4452_ = v___y_4483_;
v___y_4453_ = v___y_4484_;
v___y_4454_ = v___y_4485_;
v___y_4455_ = v___y_4486_;
v___y_4456_ = v___y_4487_;
v___y_4457_ = v___y_4488_;
v___y_4458_ = v___y_4489_;
v___y_4459_ = v___y_4490_;
v___y_4460_ = v___y_4491_;
goto v___jp_4449_;
}
else
{
lean_object* v___y_4497_; uint8_t v___y_4498_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(v_u_4433_, v_v_4434_, v_k_4435_, v_h_4436_, v_val_4494_, v___y_4481_, v___y_4482_, v___y_4483_, v___y_4484_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_, v___y_4489_, v___y_4490_, v___y_4491_);
v___y_4497_ = _res.v0;
v___y_4498_ = _res.v1;
}
lean_dec(v_val_4494_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
if (v___y_4498_ == 0)
{
lean_object* v___x_4499_; uint8_t v_tag_4500_; 
lean_dec(v___y_4497_);
v___x_4499_ = lean_box(0);
v_tag_4500_ = 0;
struct lean_results_1 _res = {v___x_4499_, v_tag_4500_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4497_, v___y_4498_};
return _res;
}
}
}
else
{
lean_dec(v___y_4492_);
v___y_4450_ = v___y_4481_;
v___y_4451_ = v___y_4482_;
v___y_4452_ = v___y_4483_;
v___y_4453_ = v___y_4484_;
v___y_4454_ = v___y_4485_;
v___y_4455_ = v___y_4486_;
v___y_4456_ = v___y_4487_;
v___y_4457_ = v___y_4488_;
v___y_4458_ = v___y_4489_;
v___y_4459_ = v___y_4490_;
v___y_4460_ = v___y_4491_;
goto v___jp_4449_;
}
}
else
{
uint8_t v_tag_4501_; 
lean_dec_ref(v_h_4436_);
lean_dec_ref(v_k_4435_);
lean_dec(v_v_4434_);
lean_dec(v_u_4433_);
v_tag_4501_ = 1;
struct lean_results_1 _res = {v___y_4492_, v_tag_4501_};
return _res;
}
}
v___jp_4502_:
{
lean_object* v___x_4503_; uint8_t v_tag_4504_; 
v___x_4503_ = lean_box(0);
v_tag_4504_ = 0;
struct lean_results_1 _res = {v___x_4503_, v_tag_4504_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge___boxed(lean_object* v_u_4553_, lean_object* v_v_4554_, lean_object* v_k_4555_, lean_object* v_h_4556_, lean_object* v_a_4557_, lean_object* v_a_4558_, lean_object* v_a_4559_, lean_object* v_a_4560_, lean_object* v_a_4561_, lean_object* v_a_4562_, lean_object* v_a_4563_, lean_object* v_a_4564_, lean_object* v_a_4565_, lean_object* v_a_4566_, lean_object* v_a_4567_, lean_object* v_a_4568_){
_start:
{
lean_object* v_res_4569_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_addEdge(v_u_4553_, v_v_4554_, v_k_4555_, v_h_4556_, v_a_4557_, v_a_4558_, v_a_4559_, v_a_4560_, v_a_4561_, v_a_4562_, v_a_4563_, v_a_4564_, v_a_4565_, v_a_4566_, v_a_4567_);
v_res_4569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4569_, 0, _res.v0);
}
lean_dec(v_a_4567_);
lean_dec_ref(v_a_4566_);
lean_dec(v_a_4565_);
lean_dec_ref(v_a_4564_);
lean_dec(v_a_4563_);
lean_dec_ref(v_a_4562_);
lean_dec(v_a_4561_);
lean_dec_ref(v_a_4560_);
lean_dec(v_a_4559_);
lean_dec(v_a_4558_);
lean_dec(v_a_4557_);
return v_res_4569_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2(void){
_start:
{
lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; 
v___x_4576_ = lean_box(0);
v___x_4577_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1));
v___x_4578_ = l_Lean_mkConst(v___x_4577_, v___x_4576_);
return v___x_4578_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5(void){
_start:
{
lean_object* v_cls_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; 
v_cls_4584_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_4585_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_4586_ = l_Lean_Name_append(v___x_4585_, v_cls_4584_);
return v___x_4586_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(lean_object* v_c_4587_, lean_object* v_e_4588_, lean_object* v_he_4589_, lean_object* v_a_4590_, lean_object* v_a_4591_, lean_object* v_a_4592_, lean_object* v_a_4593_, lean_object* v_a_4594_, lean_object* v_a_4595_, lean_object* v_a_4596_, lean_object* v_a_4597_, lean_object* v_a_4598_, lean_object* v_a_4599_, lean_object* v_a_4600_){
_start:
{
lean_object* v___y_4603_; lean_object* v___y_4604_; lean_object* v___y_4605_; lean_object* v___y_4606_; lean_object* v___y_4607_; lean_object* v___y_4608_; lean_object* v___y_4609_; lean_object* v___y_4610_; lean_object* v___y_4611_; lean_object* v___y_4612_; lean_object* v___y_4613_; lean_object* v___y_4614_; lean_object* v___y_4615_; lean_object* v___y_4616_; lean_object* v___y_4617_; uint8_t v___y_4618_; lean_object* v_h_4623_; lean_object* v___y_4624_; lean_object* v___y_4625_; lean_object* v___y_4626_; lean_object* v___y_4627_; lean_object* v___y_4628_; lean_object* v___y_4629_; lean_object* v___y_4630_; lean_object* v___y_4631_; lean_object* v___y_4632_; lean_object* v___y_4633_; lean_object* v___y_4634_; lean_object* v___y_4645_; lean_object* v___y_4646_; lean_object* v___y_4647_; lean_object* v___y_4648_; lean_object* v___y_4649_; lean_object* v___y_4650_; lean_object* v___y_4651_; lean_object* v___y_4652_; lean_object* v___y_4653_; lean_object* v___y_4654_; lean_object* v___y_4655_; lean_object* v_toCold_4663_; lean_object* v_options_4664_; uint8_t v_hasTrace_4665_; 
v_toCold_4663_ = lean_ctor_get(v_a_4599_, 0);
v_options_4664_ = lean_ctor_get(v_toCold_4663_, 2);
v_hasTrace_4665_ = lean_ctor_get_uint8(v_options_4664_, sizeof(void*)*1);
if (v_hasTrace_4665_ == 0)
{
v___y_4645_ = v_a_4590_;
v___y_4646_ = v_a_4591_;
v___y_4647_ = v_a_4592_;
v___y_4648_ = v_a_4593_;
v___y_4649_ = v_a_4594_;
v___y_4650_ = v_a_4595_;
v___y_4651_ = v_a_4596_;
v___y_4652_ = v_a_4597_;
v___y_4653_ = v_a_4598_;
v___y_4654_ = v_a_4599_;
v___y_4655_ = v_a_4600_;
goto v___jp_4644_;
}
else
{
lean_object* v_inheritedTraceOptions_4666_; lean_object* v_cls_4667_; lean_object* v___x_4668_; uint8_t v___x_4669_; 
v_inheritedTraceOptions_4666_ = lean_ctor_get(v_toCold_4663_, 11);
v_cls_4667_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_4668_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_4669_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4666_, v_options_4664_, v___x_4668_);
if (v___x_4669_ == 0)
{
v___y_4645_ = v_a_4590_;
v___y_4646_ = v_a_4591_;
v___y_4647_ = v_a_4592_;
v___y_4648_ = v_a_4593_;
v___y_4649_ = v_a_4594_;
v___y_4650_ = v_a_4595_;
v___y_4651_ = v_a_4596_;
v___y_4652_ = v_a_4597_;
v___y_4653_ = v_a_4598_;
v___y_4654_ = v_a_4599_;
v___y_4655_ = v_a_4600_;
goto v___jp_4644_;
}
else
{
lean_object* v___y_4670_; uint8_t v___y_4671_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_4587_, v_a_4590_, v_a_4591_, v_a_4599_);
v___y_4670_ = _res.v0;
v___y_4671_ = _res.v1;
}
if (v___y_4671_ == 0)
{
lean_object* v___y_4672_; uint8_t v___y_4673_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_4667_, v___y_4670_, v_a_4597_, v_a_4598_, v_a_4599_, v_a_4600_);
v___y_4672_ = _res.v0;
v___y_4673_ = _res.v1;
}
if (v___y_4673_ == 0)
{
lean_dec(v___y_4672_);
v___y_4645_ = v_a_4590_;
v___y_4646_ = v_a_4591_;
v___y_4647_ = v_a_4592_;
v___y_4648_ = v_a_4593_;
v___y_4649_ = v_a_4594_;
v___y_4650_ = v_a_4595_;
v___y_4651_ = v_a_4596_;
v___y_4652_ = v_a_4597_;
v___y_4653_ = v_a_4598_;
v___y_4654_ = v_a_4599_;
v___y_4655_ = v_a_4600_;
goto v___jp_4644_;
}
else
{
lean_dec_ref(v_he_4589_);
lean_dec_ref(v_e_4588_);
lean_dec_ref(v_c_4587_);
struct lean_results_1 _res = {v___y_4672_, v___y_4673_};
return _res;
}
}
else
{
uint8_t v_tag_4674_; 
lean_dec_ref(v_he_4589_);
lean_dec_ref(v_e_4588_);
lean_dec_ref(v_c_4587_);
v_tag_4674_ = 1;
struct lean_results_1 _res = {v___y_4670_, v_tag_4674_};
return _res;
}
}
}
v___jp_4602_:
{
lean_object* v___x_4619_; 
v___x_4619_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4619_, 0, v___y_4606_);
lean_ctor_set_uint8(v___x_4619_, sizeof(void*)*1, v___y_4618_);
return l_Lean_Meta_Grind_Order_addEdge(v___y_4613_, v___y_4604_, v___x_4619_, v___y_4603_, v___y_4610_, v___y_4615_, v___y_4608_, v___y_4609_, v___y_4614_, v___y_4611_, v___y_4607_, v___y_4616_, v___y_4617_, v___y_4612_, v___y_4605_);
}
v___jp_4622_:
{
uint8_t v_kind_4635_; 
v_kind_4635_ = lean_ctor_get_uint8(v_c_4587_, sizeof(void*)*5);
if (v_kind_4635_ == 1)
{
lean_object* v_u_4636_; lean_object* v_v_4637_; lean_object* v_k_4638_; uint8_t v___x_4639_; 
v_u_4636_ = lean_ctor_get(v_c_4587_, 0);
lean_inc(v_u_4636_);
v_v_4637_ = lean_ctor_get(v_c_4587_, 1);
lean_inc(v_v_4637_);
v_k_4638_ = lean_ctor_get(v_c_4587_, 2);
lean_inc(v_k_4638_);
lean_dec_ref(v_c_4587_);
v___x_4639_ = 1;
v___y_4603_ = v_h_4623_;
v___y_4604_ = v_v_4637_;
v___y_4605_ = v___y_4634_;
v___y_4606_ = v_k_4638_;
v___y_4607_ = v___y_4630_;
v___y_4608_ = v___y_4626_;
v___y_4609_ = v___y_4627_;
v___y_4610_ = v___y_4624_;
v___y_4611_ = v___y_4629_;
v___y_4612_ = v___y_4633_;
v___y_4613_ = v_u_4636_;
v___y_4614_ = v___y_4628_;
v___y_4615_ = v___y_4625_;
v___y_4616_ = v___y_4631_;
v___y_4617_ = v___y_4632_;
v___y_4618_ = v___x_4639_;
goto v___jp_4602_;
}
else
{
lean_object* v_u_4640_; lean_object* v_v_4641_; lean_object* v_k_4642_; uint8_t v___x_4643_; 
v_u_4640_ = lean_ctor_get(v_c_4587_, 0);
lean_inc(v_u_4640_);
v_v_4641_ = lean_ctor_get(v_c_4587_, 1);
lean_inc(v_v_4641_);
v_k_4642_ = lean_ctor_get(v_c_4587_, 2);
lean_inc(v_k_4642_);
lean_dec_ref(v_c_4587_);
v___x_4643_ = 0;
v___y_4603_ = v_h_4623_;
v___y_4604_ = v_v_4641_;
v___y_4605_ = v___y_4634_;
v___y_4606_ = v_k_4642_;
v___y_4607_ = v___y_4630_;
v___y_4608_ = v___y_4626_;
v___y_4609_ = v___y_4627_;
v___y_4610_ = v___y_4624_;
v___y_4611_ = v___y_4629_;
v___y_4612_ = v___y_4633_;
v___y_4613_ = v_u_4640_;
v___y_4614_ = v___y_4628_;
v___y_4615_ = v___y_4625_;
v___y_4616_ = v___y_4631_;
v___y_4617_ = v___y_4632_;
v___y_4618_ = v___x_4643_;
goto v___jp_4602_;
}
}
v___jp_4644_:
{
lean_object* v_h_x3f_4656_; 
v_h_x3f_4656_ = lean_ctor_get(v_c_4587_, 4);
if (lean_obj_tag(v_h_x3f_4656_) == 1)
{
lean_object* v_e_4657_; lean_object* v_val_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; 
v_e_4657_ = lean_ctor_get(v_c_4587_, 3);
v_val_4658_ = lean_ctor_get(v_h_x3f_4656_, 0);
v___x_4659_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2);
lean_inc_ref(v_e_4588_);
v___x_4660_ = l_Lean_Meta_mkOfEqTrueCore(v_e_4588_, v_he_4589_);
lean_inc(v_val_4658_);
lean_inc_ref(v_e_4657_);
v___x_4661_ = l_Lean_mkApp4(v___x_4659_, v_e_4588_, v_e_4657_, v_val_4658_, v___x_4660_);
v_h_4623_ = v___x_4661_;
v___y_4624_ = v___y_4645_;
v___y_4625_ = v___y_4646_;
v___y_4626_ = v___y_4647_;
v___y_4627_ = v___y_4648_;
v___y_4628_ = v___y_4649_;
v___y_4629_ = v___y_4650_;
v___y_4630_ = v___y_4651_;
v___y_4631_ = v___y_4652_;
v___y_4632_ = v___y_4653_;
v___y_4633_ = v___y_4654_;
v___y_4634_ = v___y_4655_;
goto v___jp_4622_;
}
else
{
lean_object* v___x_4662_; 
v___x_4662_ = l_Lean_Meta_mkOfEqTrueCore(v_e_4588_, v_he_4589_);
v_h_4623_ = v___x_4662_;
v___y_4624_ = v___y_4645_;
v___y_4625_ = v___y_4646_;
v___y_4626_ = v___y_4647_;
v___y_4627_ = v___y_4648_;
v___y_4628_ = v___y_4649_;
v___y_4629_ = v___y_4650_;
v___y_4630_ = v___y_4651_;
v___y_4631_ = v___y_4652_;
v___y_4632_ = v___y_4653_;
v___y_4633_ = v___y_4654_;
v___y_4634_ = v___y_4655_;
goto v___jp_4622_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___boxed(lean_object* v_c_4675_, lean_object* v_e_4676_, lean_object* v_he_4677_, lean_object* v_a_4678_, lean_object* v_a_4679_, lean_object* v_a_4680_, lean_object* v_a_4681_, lean_object* v_a_4682_, lean_object* v_a_4683_, lean_object* v_a_4684_, lean_object* v_a_4685_, lean_object* v_a_4686_, lean_object* v_a_4687_, lean_object* v_a_4688_, lean_object* v_a_4689_){
_start:
{
lean_object* v_res_4690_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_c_4675_, v_e_4676_, v_he_4677_, v_a_4678_, v_a_4679_, v_a_4680_, v_a_4681_, v_a_4682_, v_a_4683_, v_a_4684_, v_a_4685_, v_a_4686_, v_a_4687_, v_a_4688_);
v_res_4690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4690_, 0, _res.v0);
}
lean_dec(v_a_4688_);
lean_dec_ref(v_a_4687_);
lean_dec(v_a_4686_);
lean_dec_ref(v_a_4685_);
lean_dec(v_a_4684_);
lean_dec_ref(v_a_4683_);
lean_dec(v_a_4682_);
lean_dec_ref(v_a_4681_);
lean_dec(v_a_4680_);
lean_dec(v_a_4679_);
lean_dec(v_a_4678_);
return v_res_4690_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2(void){
_start:
{
lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; 
v___x_4697_ = lean_box(0);
v___x_4698_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1));
v___x_4699_ = l_Lean_mkConst(v___x_4698_, v___x_4697_);
return v___x_4699_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3(void){
_start:
{
lean_object* v___x_4700_; lean_object* v___x_4701_; 
v___x_4700_ = lean_unsigned_to_nat(1u);
v___x_4701_ = lean_nat_to_int(v___x_4700_);
return v___x_4701_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7(void){
_start:
{
lean_object* v___x_4707_; lean_object* v___x_4708_; 
v___x_4707_ = lean_unsigned_to_nat(0u);
v___x_4708_ = l_Lean_Level_ofNat(v___x_4707_);
return v___x_4708_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8(void){
_start:
{
lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; 
v___x_4709_ = lean_box(0);
v___x_4710_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7);
v___x_4711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4711_, 0, v___x_4710_);
lean_ctor_set(v___x_4711_, 1, v___x_4709_);
return v___x_4711_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9(void){
_start:
{
lean_object* v___x_4712_; lean_object* v___x_4713_; lean_object* v___x_4714_; 
v___x_4712_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8);
v___x_4713_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6));
v___x_4714_ = l_Lean_Expr_const___override(v___x_4713_, v___x_4712_);
return v___x_4714_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12(void){
_start:
{
lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; 
v___x_4718_ = lean_box(0);
v___x_4719_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__11));
v___x_4720_ = l_Lean_Expr_const___override(v___x_4719_, v___x_4718_);
return v___x_4720_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15(void){
_start:
{
lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; 
v___x_4725_ = lean_box(0);
v___x_4726_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14));
v___x_4727_ = l_Lean_Expr_const___override(v___x_4726_, v___x_4725_);
return v___x_4727_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28(void){
_start:
{
lean_object* v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; 
v___x_4764_ = lean_box(0);
v___x_4765_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27));
v___x_4766_ = l_Lean_mkConst(v___x_4765_, v___x_4764_);
return v___x_4766_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30(void){
_start:
{
lean_object* v___x_4768_; lean_object* v___x_4769_; 
v___x_4768_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__29));
v___x_4769_ = l_Lean_stringToMessageData(v___x_4768_);
return v___x_4769_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(lean_object* v_c_4770_, lean_object* v_e_4771_, lean_object* v_he_4772_, lean_object* v_a_4773_, lean_object* v_a_4774_, lean_object* v_a_4775_, lean_object* v_a_4776_, lean_object* v_a_4777_, lean_object* v_a_4778_, lean_object* v_a_4779_, lean_object* v_a_4780_, lean_object* v_a_4781_, lean_object* v_a_4782_, lean_object* v_a_4783_){
_start:
{
lean_object* v___y_4786_; lean_object* v___y_4787_; lean_object* v_k_x27_4788_; lean_object* v_h_4789_; uint8_t v_strict_4790_; lean_object* v___y_4791_; lean_object* v___y_4792_; lean_object* v___y_4793_; lean_object* v___y_4794_; lean_object* v___y_4795_; lean_object* v___y_4796_; lean_object* v___y_4797_; lean_object* v___y_4798_; lean_object* v___y_4799_; lean_object* v___y_4800_; lean_object* v___y_4801_; lean_object* v___y_4806_; lean_object* v___y_4807_; lean_object* v___y_4808_; lean_object* v___y_4809_; lean_object* v___y_4810_; lean_object* v___y_4811_; lean_object* v___y_4812_; lean_object* v___y_4813_; lean_object* v___y_4814_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v___y_4817_; lean_object* v___y_4818_; lean_object* v___y_4819_; lean_object* v___y_4820_; lean_object* v___y_4821_; lean_object* v___y_4822_; lean_object* v___y_4823_; lean_object* v___y_4824_; lean_object* v___y_4825_; lean_object* v___y_4826_; lean_object* v___y_4830_; lean_object* v___y_4831_; lean_object* v___y_4832_; lean_object* v___y_4833_; lean_object* v___y_4834_; lean_object* v___y_4835_; lean_object* v___y_4836_; lean_object* v___y_4837_; lean_object* v___y_4838_; lean_object* v___y_4839_; lean_object* v___y_4840_; lean_object* v___y_4841_; lean_object* v___y_4842_; lean_object* v___y_4843_; lean_object* v___y_4844_; lean_object* v___y_4845_; lean_object* v___y_4846_; uint8_t v___y_4847_; lean_object* v___y_4872_; uint8_t v___y_4873_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isLinearPreorder(v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_, v_a_4779_, v_a_4780_, v_a_4781_, v_a_4782_, v_a_4783_);
v___y_4872_ = _res.v0;
v___y_4873_ = _res.v1;
}
if (v___y_4873_ == 0)
{
lean_object* v___y_4875_; lean_object* v___y_4876_; lean_object* v___y_4877_; lean_object* v___y_4878_; lean_object* v___y_4879_; lean_object* v___y_4880_; lean_object* v___y_4881_; lean_object* v___y_4882_; lean_object* v___y_4883_; lean_object* v___y_4884_; lean_object* v___y_4885_; lean_object* v___y_4886_; lean_object* v___y_4887_; lean_object* v___y_4888_; lean_object* v___y_4889_; lean_object* v___y_4890_; uint8_t v___y_4891_; lean_object* v___y_4892_; lean_object* v___y_4893_; lean_object* v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4901_; lean_object* v___y_4902_; lean_object* v___y_4903_; lean_object* v___y_4904_; lean_object* v___y_4905_; lean_object* v___y_4906_; lean_object* v___y_4907_; lean_object* v___y_4908_; lean_object* v___y_4909_; lean_object* v___y_4910_; lean_object* v___y_4911_; lean_object* v___y_4912_; lean_object* v___y_4913_; lean_object* v___y_4914_; lean_object* v___y_4915_; uint8_t v___y_4916_; lean_object* v___y_4917_; lean_object* v___y_4918_; lean_object* v___y_4919_; lean_object* v___y_4920_; lean_object* v___y_4933_; lean_object* v___y_4934_; lean_object* v___y_4935_; lean_object* v___y_4936_; lean_object* v___y_4937_; lean_object* v___y_4938_; lean_object* v___y_4939_; lean_object* v___y_4940_; lean_object* v___y_4941_; lean_object* v___y_4942_; lean_object* v___y_4943_; lean_object* v___y_4944_; uint8_t v___y_4945_; lean_object* v___y_4946_; lean_object* v___y_4947_; lean_object* v___y_4948_; lean_object* v___y_4949_; lean_object* v_h_4971_; lean_object* v___y_4972_; lean_object* v___y_4973_; lean_object* v___y_4974_; lean_object* v___y_4975_; lean_object* v___y_4976_; lean_object* v___y_4977_; lean_object* v___y_4978_; lean_object* v___y_4979_; lean_object* v___y_4980_; lean_object* v___y_4981_; lean_object* v___y_4982_; lean_object* v___y_5054_; lean_object* v___y_5055_; lean_object* v___y_5056_; lean_object* v___y_5057_; lean_object* v___y_5058_; lean_object* v___y_5059_; lean_object* v___y_5060_; lean_object* v___y_5061_; lean_object* v___y_5062_; lean_object* v___y_5063_; lean_object* v___y_5064_; uint8_t v___x_5072_; 
v___x_5072_ = lean_unbox(v___y_4872_);
if (v___x_5072_ == 0)
{
lean_object* v___x_5073_; uint8_t v_tag_5074_; 
lean_dec(v___y_4872_);
lean_dec_ref(v_he_4772_);
lean_dec_ref(v_e_4771_);
lean_dec_ref(v_c_4770_);
v___x_5073_ = lean_box(0);
v_tag_5074_ = 0;
struct lean_results_1 _res = {v___x_5073_, v_tag_5074_};
return _res;
}
else
{
lean_object* v_toCold_5075_; lean_object* v_options_5076_; uint8_t v_hasTrace_5077_; 
v_toCold_5075_ = lean_ctor_get(v_a_4782_, 0);
v_options_5076_ = lean_ctor_get(v_toCold_5075_, 2);
v_hasTrace_5077_ = lean_ctor_get_uint8(v_options_5076_, sizeof(void*)*1);
if (v_hasTrace_5077_ == 0)
{
v___y_5054_ = v_a_4773_;
v___y_5055_ = v_a_4774_;
v___y_5056_ = v_a_4775_;
v___y_5057_ = v_a_4776_;
v___y_5058_ = v_a_4777_;
v___y_5059_ = v_a_4778_;
v___y_5060_ = v_a_4779_;
v___y_5061_ = v_a_4780_;
v___y_5062_ = v_a_4781_;
v___y_5063_ = v_a_4782_;
v___y_5064_ = v_a_4783_;
goto v___jp_5053_;
}
else
{
lean_object* v_inheritedTraceOptions_5078_; lean_object* v___x_5079_; lean_object* v___x_5080_; uint8_t v___x_5081_; 
v_inheritedTraceOptions_5078_ = lean_ctor_get(v_toCold_5075_, 11);
v___x_5079_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5080_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_5081_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5078_, v_options_5076_, v___x_5080_);
if (v___x_5081_ == 0)
{
v___y_5054_ = v_a_4773_;
v___y_5055_ = v_a_4774_;
v___y_5056_ = v_a_4775_;
v___y_5057_ = v_a_4776_;
v___y_5058_ = v_a_4777_;
v___y_5059_ = v_a_4778_;
v___y_5060_ = v_a_4779_;
v___y_5061_ = v_a_4780_;
v___y_5062_ = v_a_4781_;
v___y_5063_ = v_a_4782_;
v___y_5064_ = v_a_4783_;
goto v___jp_5053_;
}
else
{
lean_object* v___y_5082_; uint8_t v___y_5083_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_4770_, v_a_4773_, v_a_4774_, v_a_4782_);
v___y_5082_ = _res.v0;
v___y_5083_ = _res.v1;
}
if (v___y_5083_ == 0)
{
lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___y_5086_; uint8_t v___y_5087_; 
v___x_5084_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30);
v___x_5085_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5085_, 0, v___x_5084_);
lean_ctor_set(v___x_5085_, 1, v___y_5082_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_5079_, v___x_5085_, v_a_4780_, v_a_4781_, v_a_4782_, v_a_4783_);
v___y_5086_ = _res.v0;
v___y_5087_ = _res.v1;
}
if (v___y_5087_ == 0)
{
lean_dec(v___y_5086_);
v___y_5054_ = v_a_4773_;
v___y_5055_ = v_a_4774_;
v___y_5056_ = v_a_4775_;
v___y_5057_ = v_a_4776_;
v___y_5058_ = v_a_4777_;
v___y_5059_ = v_a_4778_;
v___y_5060_ = v_a_4779_;
v___y_5061_ = v_a_4780_;
v___y_5062_ = v_a_4781_;
v___y_5063_ = v_a_4782_;
v___y_5064_ = v_a_4783_;
goto v___jp_5053_;
}
else
{
lean_dec(v___y_4872_);
lean_dec_ref(v_he_4772_);
lean_dec_ref(v_e_4771_);
lean_dec_ref(v_c_4770_);
struct lean_results_1 _res = {v___y_5086_, v___y_5087_};
return _res;
}
}
else
{
uint8_t v_tag_5088_; 
lean_dec(v___y_4872_);
lean_dec_ref(v_he_4772_);
lean_dec_ref(v_e_4771_);
lean_dec_ref(v_c_4770_);
v_tag_5088_ = 1;
struct lean_results_1 _res = {v___y_5082_, v_tag_5088_};
return _res;
}
}
}
}
v___jp_4874_:
{
lean_object* v___x_4896_; lean_object* v___x_4897_; 
v___x_4896_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_4895_);
v___x_4897_ = l_Lean_mkApp6(v___y_4877_, v___y_4886_, v___y_4875_, v___y_4888_, v___y_4895_, v___x_4896_, v___y_4878_);
if (v___y_4891_ == 0)
{
uint8_t v___x_4898_; 
v___x_4898_ = lean_unbox(v___y_4872_);
lean_dec(v___y_4872_);
v___y_4830_ = v___y_4876_;
v___y_4831_ = v___x_4897_;
v___y_4832_ = v___y_4879_;
v___y_4833_ = v___y_4880_;
v___y_4834_ = v___y_4881_;
v___y_4835_ = v___y_4882_;
v___y_4836_ = v___y_4895_;
v___y_4837_ = v___y_4883_;
v___y_4838_ = v___y_4884_;
v___y_4839_ = v___y_4885_;
v___y_4840_ = v___x_4896_;
v___y_4841_ = v___y_4887_;
v___y_4842_ = v___y_4890_;
v___y_4843_ = v___y_4889_;
v___y_4844_ = v___y_4894_;
v___y_4845_ = v___y_4893_;
v___y_4846_ = v___y_4892_;
v___y_4847_ = v___x_4898_;
goto v___jp_4829_;
}
else
{
uint8_t v___x_4899_; 
lean_dec(v___y_4872_);
v___x_4899_ = 0;
v___y_4830_ = v___y_4876_;
v___y_4831_ = v___x_4897_;
v___y_4832_ = v___y_4879_;
v___y_4833_ = v___y_4880_;
v___y_4834_ = v___y_4881_;
v___y_4835_ = v___y_4882_;
v___y_4836_ = v___y_4895_;
v___y_4837_ = v___y_4883_;
v___y_4838_ = v___y_4884_;
v___y_4839_ = v___y_4885_;
v___y_4840_ = v___x_4896_;
v___y_4841_ = v___y_4887_;
v___y_4842_ = v___y_4890_;
v___y_4843_ = v___y_4889_;
v___y_4844_ = v___y_4894_;
v___y_4845_ = v___y_4893_;
v___y_4846_ = v___y_4892_;
v___y_4847_ = v___x_4899_;
goto v___jp_4829_;
}
}
v___jp_4900_:
{
lean_object* v___x_4921_; uint8_t v___x_4922_; 
v___x_4921_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_4922_ = lean_int_dec_le(v___x_4921_, v___y_4908_);
if (v___x_4922_ == 0)
{
lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; 
v___x_4923_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_4924_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_4925_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_4926_ = lean_int_neg(v___y_4908_);
v___x_4927_ = l_Int_toNat(v___x_4926_);
lean_dec(v___x_4926_);
v___x_4928_ = l_Lean_instToExprInt_mkNat(v___x_4927_);
v___x_4929_ = l_Lean_mkApp3(v___x_4923_, v___x_4924_, v___x_4925_, v___x_4928_);
v___y_4875_ = v___y_4901_;
v___y_4876_ = v___y_4902_;
v___y_4877_ = v___y_4903_;
v___y_4878_ = v___y_4904_;
v___y_4879_ = v___y_4905_;
v___y_4880_ = v___y_4906_;
v___y_4881_ = v___y_4907_;
v___y_4882_ = v___y_4908_;
v___y_4883_ = v___y_4909_;
v___y_4884_ = v___y_4910_;
v___y_4885_ = v___y_4911_;
v___y_4886_ = v___y_4912_;
v___y_4887_ = v___y_4913_;
v___y_4888_ = v___y_4920_;
v___y_4889_ = v___y_4915_;
v___y_4890_ = v___y_4914_;
v___y_4891_ = v___y_4916_;
v___y_4892_ = v___y_4919_;
v___y_4893_ = v___y_4918_;
v___y_4894_ = v___y_4917_;
v___y_4895_ = v___x_4929_;
goto v___jp_4874_;
}
else
{
lean_object* v___x_4930_; lean_object* v___x_4931_; 
v___x_4930_ = l_Int_toNat(v___y_4908_);
v___x_4931_ = l_Lean_instToExprInt_mkNat(v___x_4930_);
v___y_4875_ = v___y_4901_;
v___y_4876_ = v___y_4902_;
v___y_4877_ = v___y_4903_;
v___y_4878_ = v___y_4904_;
v___y_4879_ = v___y_4905_;
v___y_4880_ = v___y_4906_;
v___y_4881_ = v___y_4907_;
v___y_4882_ = v___y_4908_;
v___y_4883_ = v___y_4909_;
v___y_4884_ = v___y_4910_;
v___y_4885_ = v___y_4911_;
v___y_4886_ = v___y_4912_;
v___y_4887_ = v___y_4913_;
v___y_4888_ = v___y_4920_;
v___y_4889_ = v___y_4915_;
v___y_4890_ = v___y_4914_;
v___y_4891_ = v___y_4916_;
v___y_4892_ = v___y_4919_;
v___y_4893_ = v___y_4918_;
v___y_4894_ = v___y_4917_;
v___y_4895_ = v___x_4931_;
goto v___jp_4874_;
}
}
v___jp_4932_:
{
lean_object* v___y_4950_; uint8_t v___y_4951_; 
lean_inc(v___y_4949_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkLinearOrdRingPrefix(v___y_4949_, v___y_4936_, v___y_4938_, v___y_4947_, v___y_4943_, v___y_4935_, v___y_4948_, v___y_4944_, v___y_4941_, v___y_4940_, v___y_4939_, v___y_4937_);
v___y_4950_ = _res.v0;
v___y_4951_ = _res.v1;
}
if (v___y_4951_ == 0)
{
lean_object* v___x_4952_; lean_object* v___y_4953_; uint8_t v___y_4954_; 
v___x_4952_ = lean_int_neg(v___y_4942_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_4933_, v___y_4936_, v___y_4938_, v___y_4939_);
v___y_4953_ = _res.v0;
v___y_4954_ = _res.v1;
}
if (v___y_4954_ == 0)
{
lean_object* v___y_4955_; uint8_t v___y_4956_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_4946_, v___y_4936_, v___y_4938_, v___y_4939_);
v___y_4955_ = _res.v0;
v___y_4956_ = _res.v1;
}
if (v___y_4956_ == 0)
{
lean_object* v___x_4957_; uint8_t v___x_4958_; 
v___x_4957_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_4958_ = lean_int_dec_le(v___x_4957_, v___y_4942_);
if (v___x_4958_ == 0)
{
lean_object* v___x_4959_; lean_object* v___x_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; 
lean_dec(v___y_4942_);
v___x_4959_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_4960_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_4961_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_4962_ = l_Int_toNat(v___x_4952_);
v___x_4963_ = l_Lean_instToExprInt_mkNat(v___x_4962_);
v___x_4964_ = l_Lean_mkApp3(v___x_4959_, v___x_4960_, v___x_4961_, v___x_4963_);
v___y_4901_ = v___y_4955_;
v___y_4902_ = v___y_4933_;
v___y_4903_ = v___y_4950_;
v___y_4904_ = v___y_4934_;
v___y_4905_ = v___y_4935_;
v___y_4906_ = v___y_4936_;
v___y_4907_ = v___y_4937_;
v___y_4908_ = v___x_4952_;
v___y_4909_ = v___y_4938_;
v___y_4910_ = v___y_4939_;
v___y_4911_ = v___y_4940_;
v___y_4912_ = v___y_4953_;
v___y_4913_ = v___y_4941_;
v___y_4914_ = v___y_4943_;
v___y_4915_ = v___y_4944_;
v___y_4916_ = v___y_4945_;
v___y_4917_ = v___y_4946_;
v___y_4918_ = v___y_4947_;
v___y_4919_ = v___y_4948_;
v___y_4920_ = v___x_4964_;
goto v___jp_4900_;
}
else
{
lean_object* v___x_4965_; lean_object* v___x_4966_; 
v___x_4965_ = l_Int_toNat(v___y_4942_);
lean_dec(v___y_4942_);
v___x_4966_ = l_Lean_instToExprInt_mkNat(v___x_4965_);
v___y_4901_ = v___y_4955_;
v___y_4902_ = v___y_4933_;
v___y_4903_ = v___y_4950_;
v___y_4904_ = v___y_4934_;
v___y_4905_ = v___y_4935_;
v___y_4906_ = v___y_4936_;
v___y_4907_ = v___y_4937_;
v___y_4908_ = v___x_4952_;
v___y_4909_ = v___y_4938_;
v___y_4910_ = v___y_4939_;
v___y_4911_ = v___y_4940_;
v___y_4912_ = v___y_4953_;
v___y_4913_ = v___y_4941_;
v___y_4914_ = v___y_4943_;
v___y_4915_ = v___y_4944_;
v___y_4916_ = v___y_4945_;
v___y_4917_ = v___y_4946_;
v___y_4918_ = v___y_4947_;
v___y_4919_ = v___y_4948_;
v___y_4920_ = v___x_4966_;
goto v___jp_4900_;
}
}
else
{
uint8_t v_tag_4967_; 
lean_dec(v___y_4953_);
lean_dec(v___x_4952_);
lean_dec(v___y_4950_);
lean_dec(v___y_4946_);
lean_dec(v___y_4942_);
lean_dec_ref(v___y_4934_);
lean_dec(v___y_4933_);
lean_dec(v___y_4872_);
v_tag_4967_ = 1;
struct lean_results_1 _res = {v___y_4955_, v_tag_4967_};
return _res;
}
}
else
{
uint8_t v_tag_4968_; 
lean_dec(v___x_4952_);
lean_dec(v___y_4950_);
lean_dec(v___y_4946_);
lean_dec(v___y_4942_);
lean_dec_ref(v___y_4934_);
lean_dec(v___y_4933_);
lean_dec(v___y_4872_);
v_tag_4968_ = 1;
struct lean_results_1 _res = {v___y_4953_, v_tag_4968_};
return _res;
}
}
else
{
uint8_t v_tag_4969_; 
lean_dec(v___y_4946_);
lean_dec(v___y_4942_);
lean_dec_ref(v___y_4934_);
lean_dec(v___y_4933_);
lean_dec(v___y_4872_);
v_tag_4969_ = 1;
struct lean_results_1 _res = {v___y_4950_, v_tag_4969_};
return _res;
}
}
v___jp_4970_:
{
lean_object* v___y_4983_; uint8_t v___y_4984_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isRing(v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
v___y_4983_ = _res.v0;
v___y_4984_ = _res.v1;
}
if (v___y_4984_ == 0)
{
uint8_t v___x_4985_; 
v___x_4985_ = lean_unbox(v___y_4983_);
if (v___x_4985_ == 0)
{
uint8_t v_kind_4986_; 
v_kind_4986_ = lean_ctor_get_uint8(v_c_4770_, sizeof(void*)*5);
if (v_kind_4986_ == 1)
{
lean_object* v_u_4987_; lean_object* v_v_4988_; lean_object* v___x_4989_; lean_object* v___y_4990_; uint8_t v___y_4991_; 
lean_dec(v___y_4872_);
v_u_4987_ = lean_ctor_get(v_c_4770_, 0);
lean_inc(v_u_4987_);
v_v_4988_ = lean_ctor_get(v_c_4770_, 1);
lean_inc(v_v_4988_);
lean_dec_ref(v_c_4770_);
v___x_4989_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_4989_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
v___y_4990_ = _res.v0;
v___y_4991_ = _res.v1;
}
if (v___y_4991_ == 0)
{
lean_object* v___y_4992_; uint8_t v___y_4993_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_4987_, v___y_4972_, v___y_4973_, v___y_4981_);
v___y_4992_ = _res.v0;
v___y_4993_ = _res.v1;
}
if (v___y_4993_ == 0)
{
lean_object* v___y_4994_; uint8_t v___y_4995_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_4988_, v___y_4972_, v___y_4973_, v___y_4981_);
v___y_4994_ = _res.v0;
v___y_4995_ = _res.v1;
}
if (v___y_4995_ == 0)
{
lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; uint8_t v___x_4999_; 
v___x_4996_ = l_Lean_mkApp3(v___y_4990_, v___y_4992_, v___y_4994_, v_h_4971_);
v___x_4997_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_4998_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4998_, 0, v___x_4997_);
v___x_4999_ = lean_unbox(v___y_4983_);
lean_dec(v___y_4983_);
lean_ctor_set_uint8(v___x_4998_, sizeof(void*)*1, v___x_4999_);
return l_Lean_Meta_Grind_Order_addEdge(v_v_4988_, v_u_4987_, v___x_4998_, v___x_4996_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
}
else
{
uint8_t v_tag_5002_; 
lean_dec(v___y_4992_);
lean_dec(v___y_4990_);
lean_dec(v_v_4988_);
lean_dec(v_u_4987_);
lean_dec(v___y_4983_);
lean_dec_ref(v_h_4971_);
v_tag_5002_ = 1;
struct lean_results_1 _res = {v___y_4994_, v_tag_5002_};
return _res;
}
}
else
{
uint8_t v_tag_5003_; 
lean_dec(v___y_4990_);
lean_dec(v_v_4988_);
lean_dec(v_u_4987_);
lean_dec(v___y_4983_);
lean_dec_ref(v_h_4971_);
v_tag_5003_ = 1;
struct lean_results_1 _res = {v___y_4992_, v_tag_5003_};
return _res;
}
}
else
{
uint8_t v_tag_5004_; 
lean_dec(v_v_4988_);
lean_dec(v_u_4987_);
lean_dec(v___y_4983_);
lean_dec_ref(v_h_4971_);
v_tag_5004_ = 1;
struct lean_results_1 _res = {v___y_4990_, v_tag_5004_};
return _res;
}
}
else
{
lean_object* v_u_5005_; lean_object* v_v_5006_; lean_object* v___y_5007_; uint8_t v___y_5008_; 
lean_dec(v___y_4983_);
v_u_5005_ = lean_ctor_get(v_c_4770_, 0);
lean_inc(v_u_5005_);
v_v_5006_ = lean_ctor_get(v_c_4770_, 1);
lean_inc(v_v_5006_);
lean_dec_ref(v_c_4770_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_hasLt(v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
v___y_5007_ = _res.v0;
v___y_5008_ = _res.v1;
}
if (v___y_5008_ == 0)
{
uint8_t v___x_5009_; 
v___x_5009_ = lean_unbox(v___y_5007_);
if (v___x_5009_ == 0)
{
lean_object* v___x_5010_; lean_object* v___y_5011_; uint8_t v___y_5012_; 
lean_dec(v___y_4872_);
v___x_5010_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkLeLinearPrefix(v___x_5010_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
v___y_5011_ = _res.v0;
v___y_5012_ = _res.v1;
}
if (v___y_5012_ == 0)
{
lean_object* v___y_5013_; uint8_t v___y_5014_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5005_, v___y_4972_, v___y_4973_, v___y_4981_);
v___y_5013_ = _res.v0;
v___y_5014_ = _res.v1;
}
if (v___y_5014_ == 0)
{
lean_object* v___y_5015_; uint8_t v___y_5016_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5006_, v___y_4972_, v___y_4973_, v___y_4981_);
v___y_5015_ = _res.v0;
v___y_5016_ = _res.v1;
}
if (v___y_5016_ == 0)
{
lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; uint8_t v___x_5020_; 
v___x_5017_ = l_Lean_mkApp3(v___y_5011_, v___y_5013_, v___y_5015_, v_h_4971_);
v___x_5018_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5019_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5019_, 0, v___x_5018_);
v___x_5020_ = lean_unbox(v___y_5007_);
lean_dec(v___y_5007_);
lean_ctor_set_uint8(v___x_5019_, sizeof(void*)*1, v___x_5020_);
return l_Lean_Meta_Grind_Order_addEdge(v_v_5006_, v_u_5005_, v___x_5019_, v___x_5017_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
}
else
{
uint8_t v_tag_5023_; 
lean_dec(v___y_5013_);
lean_dec(v___y_5011_);
lean_dec(v___y_5007_);
lean_dec(v_v_5006_);
lean_dec(v_u_5005_);
lean_dec_ref(v_h_4971_);
v_tag_5023_ = 1;
struct lean_results_1 _res = {v___y_5015_, v_tag_5023_};
return _res;
}
}
else
{
uint8_t v_tag_5024_; 
lean_dec(v___y_5011_);
lean_dec(v___y_5007_);
lean_dec(v_v_5006_);
lean_dec(v_u_5005_);
lean_dec_ref(v_h_4971_);
v_tag_5024_ = 1;
struct lean_results_1 _res = {v___y_5013_, v_tag_5024_};
return _res;
}
}
else
{
uint8_t v_tag_5025_; 
lean_dec(v___y_5007_);
lean_dec(v_v_5006_);
lean_dec(v_u_5005_);
lean_dec_ref(v_h_4971_);
v_tag_5025_ = 1;
struct lean_results_1 _res = {v___y_5011_, v_tag_5025_};
return _res;
}
}
else
{
lean_object* v___x_5026_; lean_object* v___y_5027_; uint8_t v___y_5028_; 
lean_dec(v___y_5007_);
v___x_5026_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_5026_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
v___y_5027_ = _res.v0;
v___y_5028_ = _res.v1;
}
if (v___y_5028_ == 0)
{
lean_object* v___y_5029_; uint8_t v___y_5030_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5005_, v___y_4972_, v___y_4973_, v___y_4981_);
v___y_5029_ = _res.v0;
v___y_5030_ = _res.v1;
}
if (v___y_5030_ == 0)
{
lean_object* v___y_5031_; uint8_t v___y_5032_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5006_, v___y_4972_, v___y_4973_, v___y_4981_);
v___y_5031_ = _res.v0;
v___y_5032_ = _res.v1;
}
if (v___y_5032_ == 0)
{
lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; uint8_t v___x_5036_; 
v___x_5033_ = l_Lean_mkApp3(v___y_5027_, v___y_5029_, v___y_5031_, v_h_4971_);
v___x_5034_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5035_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5035_, 0, v___x_5034_);
v___x_5036_ = lean_unbox(v___y_4872_);
lean_dec(v___y_4872_);
lean_ctor_set_uint8(v___x_5035_, sizeof(void*)*1, v___x_5036_);
return l_Lean_Meta_Grind_Order_addEdge(v_v_5006_, v_u_5005_, v___x_5035_, v___x_5033_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
}
else
{
uint8_t v_tag_5039_; 
lean_dec(v___y_5029_);
lean_dec(v___y_5027_);
lean_dec(v_v_5006_);
lean_dec(v_u_5005_);
lean_dec_ref(v_h_4971_);
lean_dec(v___y_4872_);
v_tag_5039_ = 1;
struct lean_results_1 _res = {v___y_5031_, v_tag_5039_};
return _res;
}
}
else
{
uint8_t v_tag_5040_; 
lean_dec(v___y_5027_);
lean_dec(v_v_5006_);
lean_dec(v_u_5005_);
lean_dec_ref(v_h_4971_);
lean_dec(v___y_4872_);
v_tag_5040_ = 1;
struct lean_results_1 _res = {v___y_5029_, v_tag_5040_};
return _res;
}
}
else
{
uint8_t v_tag_5041_; 
lean_dec(v_v_5006_);
lean_dec(v_u_5005_);
lean_dec_ref(v_h_4971_);
lean_dec(v___y_4872_);
v_tag_5041_ = 1;
struct lean_results_1 _res = {v___y_5027_, v_tag_5041_};
return _res;
}
}
}
else
{
uint8_t v_tag_5042_; 
lean_dec(v_v_5006_);
lean_dec(v_u_5005_);
lean_dec_ref(v_h_4971_);
lean_dec(v___y_4872_);
v_tag_5042_ = 1;
struct lean_results_1 _res = {v___y_5007_, v_tag_5042_};
return _res;
}
}
}
else
{
uint8_t v_kind_5043_; 
lean_dec(v___y_4983_);
v_kind_5043_ = lean_ctor_get_uint8(v_c_4770_, sizeof(void*)*5);
if (v_kind_5043_ == 1)
{
lean_object* v_u_5044_; lean_object* v_v_5045_; lean_object* v_k_5046_; lean_object* v___x_5047_; 
v_u_5044_ = lean_ctor_get(v_c_4770_, 0);
lean_inc(v_u_5044_);
v_v_5045_ = lean_ctor_get(v_c_4770_, 1);
lean_inc(v_v_5045_);
v_k_5046_ = lean_ctor_get(v_c_4770_, 2);
lean_inc(v_k_5046_);
lean_dec_ref(v_c_4770_);
v___x_5047_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23));
v___y_4933_ = v_u_5044_;
v___y_4934_ = v_h_4971_;
v___y_4935_ = v___y_4976_;
v___y_4936_ = v___y_4972_;
v___y_4937_ = v___y_4982_;
v___y_4938_ = v___y_4973_;
v___y_4939_ = v___y_4981_;
v___y_4940_ = v___y_4980_;
v___y_4941_ = v___y_4979_;
v___y_4942_ = v_k_5046_;
v___y_4943_ = v___y_4975_;
v___y_4944_ = v___y_4978_;
v___y_4945_ = v_kind_5043_;
v___y_4946_ = v_v_5045_;
v___y_4947_ = v___y_4974_;
v___y_4948_ = v___y_4977_;
v___y_4949_ = v___x_5047_;
goto v___jp_4932_;
}
else
{
lean_object* v_u_5048_; lean_object* v_v_5049_; lean_object* v_k_5050_; lean_object* v___x_5051_; 
v_u_5048_ = lean_ctor_get(v_c_4770_, 0);
lean_inc(v_u_5048_);
v_v_5049_ = lean_ctor_get(v_c_4770_, 1);
lean_inc(v_v_5049_);
v_k_5050_ = lean_ctor_get(v_c_4770_, 2);
lean_inc(v_k_5050_);
lean_dec_ref(v_c_4770_);
v___x_5051_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25));
v___y_4933_ = v_u_5048_;
v___y_4934_ = v_h_4971_;
v___y_4935_ = v___y_4976_;
v___y_4936_ = v___y_4972_;
v___y_4937_ = v___y_4982_;
v___y_4938_ = v___y_4973_;
v___y_4939_ = v___y_4981_;
v___y_4940_ = v___y_4980_;
v___y_4941_ = v___y_4979_;
v___y_4942_ = v_k_5050_;
v___y_4943_ = v___y_4975_;
v___y_4944_ = v___y_4978_;
v___y_4945_ = v_kind_5043_;
v___y_4946_ = v_v_5049_;
v___y_4947_ = v___y_4974_;
v___y_4948_ = v___y_4977_;
v___y_4949_ = v___x_5051_;
goto v___jp_4932_;
}
}
}
else
{
uint8_t v_tag_5052_; 
lean_dec_ref(v_h_4971_);
lean_dec(v___y_4872_);
lean_dec_ref(v_c_4770_);
v_tag_5052_ = 1;
struct lean_results_1 _res = {v___y_4983_, v_tag_5052_};
return _res;
}
}
v___jp_5053_:
{
lean_object* v_h_x3f_5065_; 
v_h_x3f_5065_ = lean_ctor_get(v_c_4770_, 4);
if (lean_obj_tag(v_h_x3f_5065_) == 1)
{
lean_object* v_e_5066_; lean_object* v_val_5067_; lean_object* v___x_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; 
v_e_5066_ = lean_ctor_get(v_c_4770_, 3);
v_val_5067_ = lean_ctor_get(v_h_x3f_5065_, 0);
v___x_5068_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28);
lean_inc_ref(v_e_4771_);
v___x_5069_ = l_Lean_Meta_mkOfEqFalseCore(v_e_4771_, v_he_4772_);
lean_inc(v_val_5067_);
lean_inc_ref(v_e_5066_);
v___x_5070_ = l_Lean_mkApp4(v___x_5068_, v_e_4771_, v_e_5066_, v_val_5067_, v___x_5069_);
v_h_4971_ = v___x_5070_;
v___y_4972_ = v___y_5054_;
v___y_4973_ = v___y_5055_;
v___y_4974_ = v___y_5056_;
v___y_4975_ = v___y_5057_;
v___y_4976_ = v___y_5058_;
v___y_4977_ = v___y_5059_;
v___y_4978_ = v___y_5060_;
v___y_4979_ = v___y_5061_;
v___y_4980_ = v___y_5062_;
v___y_4981_ = v___y_5063_;
v___y_4982_ = v___y_5064_;
goto v___jp_4970_;
}
else
{
lean_object* v___x_5071_; 
v___x_5071_ = l_Lean_Meta_mkOfEqFalseCore(v_e_4771_, v_he_4772_);
v_h_4971_ = v___x_5071_;
v___y_4972_ = v___y_5054_;
v___y_4973_ = v___y_5055_;
v___y_4974_ = v___y_5056_;
v___y_4975_ = v___y_5057_;
v___y_4976_ = v___y_5058_;
v___y_4977_ = v___y_5059_;
v___y_4978_ = v___y_5060_;
v___y_4979_ = v___y_5061_;
v___y_4980_ = v___y_5062_;
v___y_4981_ = v___y_5063_;
v___y_4982_ = v___y_5064_;
goto v___jp_4970_;
}
}
}
else
{
uint8_t v_tag_5089_; 
lean_dec_ref(v_he_4772_);
lean_dec_ref(v_e_4771_);
lean_dec_ref(v_c_4770_);
v_tag_5089_ = 1;
struct lean_results_1 _res = {v___y_4872_, v_tag_5089_};
return _res;
}
v___jp_4785_:
{
lean_object* v___x_4802_; 
v___x_4802_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4802_, 0, v_k_x27_4788_);
lean_ctor_set_uint8(v___x_4802_, sizeof(void*)*1, v_strict_4790_);
return l_Lean_Meta_Grind_Order_addEdge(v___y_4787_, v___y_4786_, v___x_4802_, v_h_4789_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_, v___y_4796_, v___y_4797_, v___y_4798_, v___y_4799_, v___y_4800_, v___y_4801_);
}
v___jp_4805_:
{
lean_object* v___x_4827_; uint8_t v___x_4828_; 
lean_inc_ref(v___y_4812_);
v___x_4827_ = l_Lean_mkApp6(v___y_4812_, v___y_4819_, v___y_4815_, v___y_4813_, v___y_4826_, v___y_4818_, v___y_4807_);
v___x_4828_ = 0;
v___y_4786_ = v___y_4806_;
v___y_4787_ = v___y_4823_;
v_k_x27_4788_ = v___y_4809_;
v_h_4789_ = v___x_4827_;
v_strict_4790_ = v___x_4828_;
v___y_4791_ = v___y_4811_;
v___y_4792_ = v___y_4816_;
v___y_4793_ = v___y_4824_;
v___y_4794_ = v___y_4822_;
v___y_4795_ = v___y_4808_;
v___y_4796_ = v___y_4825_;
v___y_4797_ = v___y_4821_;
v___y_4798_ = v___y_4820_;
v___y_4799_ = v___y_4817_;
v___y_4800_ = v___y_4814_;
v___y_4801_ = v___y_4810_;
goto v___jp_4785_;
}
v___jp_4829_:
{
lean_object* v___y_4848_; uint8_t v___y_4849_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isInt(v___y_4833_, v___y_4837_, v___y_4845_, v___y_4842_, v___y_4832_, v___y_4846_, v___y_4843_, v___y_4841_, v___y_4839_, v___y_4838_, v___y_4834_);
v___y_4848_ = _res.v0;
v___y_4849_ = _res.v1;
}
if (v___y_4849_ == 0)
{
uint8_t v___x_4850_; 
v___x_4850_ = lean_unbox(v___y_4848_);
lean_dec(v___y_4848_);
if (v___x_4850_ == 0)
{
lean_dec_ref(v___y_4840_);
lean_dec_ref(v___y_4836_);
v___y_4786_ = v___y_4830_;
v___y_4787_ = v___y_4844_;
v_k_x27_4788_ = v___y_4835_;
v_h_4789_ = v___y_4831_;
v_strict_4790_ = v___y_4847_;
v___y_4791_ = v___y_4833_;
v___y_4792_ = v___y_4837_;
v___y_4793_ = v___y_4845_;
v___y_4794_ = v___y_4842_;
v___y_4795_ = v___y_4832_;
v___y_4796_ = v___y_4846_;
v___y_4797_ = v___y_4843_;
v___y_4798_ = v___y_4841_;
v___y_4799_ = v___y_4839_;
v___y_4800_ = v___y_4838_;
v___y_4801_ = v___y_4834_;
goto v___jp_4785_;
}
else
{
if (v___y_4847_ == 0)
{
lean_dec_ref(v___y_4840_);
lean_dec_ref(v___y_4836_);
v___y_4786_ = v___y_4830_;
v___y_4787_ = v___y_4844_;
v_k_x27_4788_ = v___y_4835_;
v_h_4789_ = v___y_4831_;
v_strict_4790_ = v___y_4847_;
v___y_4791_ = v___y_4833_;
v___y_4792_ = v___y_4837_;
v___y_4793_ = v___y_4845_;
v___y_4794_ = v___y_4842_;
v___y_4795_ = v___y_4832_;
v___y_4796_ = v___y_4846_;
v___y_4797_ = v___y_4843_;
v___y_4798_ = v___y_4841_;
v___y_4799_ = v___y_4839_;
v___y_4800_ = v___y_4838_;
v___y_4801_ = v___y_4834_;
goto v___jp_4785_;
}
else
{
lean_object* v___y_4851_; uint8_t v___y_4852_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_4844_, v___y_4833_, v___y_4837_, v___y_4838_);
v___y_4851_ = _res.v0;
v___y_4852_ = _res.v1;
}
if (v___y_4852_ == 0)
{
lean_object* v___y_4853_; uint8_t v___y_4854_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_4830_, v___y_4833_, v___y_4837_, v___y_4838_);
v___y_4853_ = _res.v0;
v___y_4854_ = _res.v1;
}
if (v___y_4854_ == 0)
{
lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; lean_object* v___x_4858_; uint8_t v___x_4859_; 
v___x_4855_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2);
v___x_4856_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3);
v___x_4857_ = lean_int_sub(v___y_4835_, v___x_4856_);
lean_dec(v___y_4835_);
v___x_4858_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_4859_ = lean_int_dec_le(v___x_4858_, v___x_4857_);
if (v___x_4859_ == 0)
{
lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4866_; 
v___x_4860_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_4861_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_4862_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_4863_ = lean_int_neg(v___x_4857_);
v___x_4864_ = l_Int_toNat(v___x_4863_);
lean_dec(v___x_4863_);
v___x_4865_ = l_Lean_instToExprInt_mkNat(v___x_4864_);
v___x_4866_ = l_Lean_mkApp3(v___x_4860_, v___x_4861_, v___x_4862_, v___x_4865_);
v___y_4806_ = v___y_4830_;
v___y_4807_ = v___y_4831_;
v___y_4808_ = v___y_4832_;
v___y_4809_ = v___x_4857_;
v___y_4810_ = v___y_4834_;
v___y_4811_ = v___y_4833_;
v___y_4812_ = v___x_4855_;
v___y_4813_ = v___y_4836_;
v___y_4814_ = v___y_4838_;
v___y_4815_ = v___y_4853_;
v___y_4816_ = v___y_4837_;
v___y_4817_ = v___y_4839_;
v___y_4818_ = v___y_4840_;
v___y_4819_ = v___y_4851_;
v___y_4820_ = v___y_4841_;
v___y_4821_ = v___y_4843_;
v___y_4822_ = v___y_4842_;
v___y_4823_ = v___y_4844_;
v___y_4824_ = v___y_4845_;
v___y_4825_ = v___y_4846_;
v___y_4826_ = v___x_4866_;
goto v___jp_4805_;
}
else
{
lean_object* v___x_4867_; lean_object* v___x_4868_; 
v___x_4867_ = l_Int_toNat(v___x_4857_);
v___x_4868_ = l_Lean_instToExprInt_mkNat(v___x_4867_);
v___y_4806_ = v___y_4830_;
v___y_4807_ = v___y_4831_;
v___y_4808_ = v___y_4832_;
v___y_4809_ = v___x_4857_;
v___y_4810_ = v___y_4834_;
v___y_4811_ = v___y_4833_;
v___y_4812_ = v___x_4855_;
v___y_4813_ = v___y_4836_;
v___y_4814_ = v___y_4838_;
v___y_4815_ = v___y_4853_;
v___y_4816_ = v___y_4837_;
v___y_4817_ = v___y_4839_;
v___y_4818_ = v___y_4840_;
v___y_4819_ = v___y_4851_;
v___y_4820_ = v___y_4841_;
v___y_4821_ = v___y_4843_;
v___y_4822_ = v___y_4842_;
v___y_4823_ = v___y_4844_;
v___y_4824_ = v___y_4845_;
v___y_4825_ = v___y_4846_;
v___y_4826_ = v___x_4868_;
goto v___jp_4805_;
}
}
else
{
uint8_t v_tag_4869_; 
lean_dec(v___y_4851_);
lean_dec(v___y_4844_);
lean_dec_ref(v___y_4840_);
lean_dec_ref(v___y_4836_);
lean_dec(v___y_4835_);
lean_dec_ref(v___y_4831_);
lean_dec(v___y_4830_);
v_tag_4869_ = 1;
struct lean_results_1 _res = {v___y_4853_, v_tag_4869_};
return _res;
}
}
else
{
uint8_t v_tag_4870_; 
lean_dec(v___y_4844_);
lean_dec_ref(v___y_4840_);
lean_dec_ref(v___y_4836_);
lean_dec(v___y_4835_);
lean_dec_ref(v___y_4831_);
lean_dec(v___y_4830_);
v_tag_4870_ = 1;
struct lean_results_1 _res = {v___y_4851_, v_tag_4870_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4871_; 
lean_dec(v___y_4844_);
lean_dec_ref(v___y_4840_);
lean_dec_ref(v___y_4836_);
lean_dec(v___y_4835_);
lean_dec_ref(v___y_4831_);
lean_dec(v___y_4830_);
v_tag_4871_ = 1;
struct lean_results_1 _res = {v___y_4848_, v_tag_4871_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___boxed(lean_object* v_c_5090_, lean_object* v_e_5091_, lean_object* v_he_5092_, lean_object* v_a_5093_, lean_object* v_a_5094_, lean_object* v_a_5095_, lean_object* v_a_5096_, lean_object* v_a_5097_, lean_object* v_a_5098_, lean_object* v_a_5099_, lean_object* v_a_5100_, lean_object* v_a_5101_, lean_object* v_a_5102_, lean_object* v_a_5103_, lean_object* v_a_5104_){
_start:
{
lean_object* v_res_5105_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_c_5090_, v_e_5091_, v_he_5092_, v_a_5093_, v_a_5094_, v_a_5095_, v_a_5096_, v_a_5097_, v_a_5098_, v_a_5099_, v_a_5100_, v_a_5101_, v_a_5102_, v_a_5103_);
v_res_5105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5105_, 0, _res.v0);
}
lean_dec(v_a_5103_);
lean_dec_ref(v_a_5102_);
lean_dec(v_a_5101_);
lean_dec_ref(v_a_5100_);
lean_dec(v_a_5099_);
lean_dec_ref(v_a_5098_);
lean_dec(v_a_5097_);
lean_dec_ref(v_a_5096_);
lean_dec(v_a_5095_);
lean_dec(v_a_5094_);
lean_dec(v_a_5093_);
return v_res_5105_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(lean_object* v_e_5106_, lean_object* v_a_5107_, lean_object* v_a_5108_){
_start:
{
lean_object* v___y_5110_; uint8_t v___y_5111_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_5107_, v_a_5108_);
v___y_5110_ = _res.v0;
v___y_5111_ = _res.v1;
}
if (v___y_5111_ == 0)
{
lean_object* v_exprToStructId_5112_; lean_object* v___x_5113_; uint8_t v_tag_5114_; 
v_exprToStructId_5112_ = lean_ctor_get(v___y_5110_, 2);
lean_inc_ref(v_exprToStructId_5112_);
lean_dec(v___y_5110_);
v___x_5113_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_exprToStructId_5112_, v_e_5106_);
lean_dec_ref(v_exprToStructId_5112_);
v_tag_5114_ = 0;
struct lean_results_1 _res = {v___x_5113_, v_tag_5114_};
return _res;
}
else
{
uint8_t v_tag_5115_; 
v_tag_5115_ = 1;
struct lean_results_1 _res = {v___y_5110_, v_tag_5115_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg___boxed(lean_object* v_e_5116_, lean_object* v_a_5117_, lean_object* v_a_5118_, lean_object* v_a_5119_){
_start:
{
lean_object* v_res_5120_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_5116_, v_a_5117_, v_a_5118_);
v_res_5120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5120_, 0, _res.v0);
}
lean_dec_ref(v_a_5118_);
lean_dec(v_a_5117_);
lean_dec_ref(v_e_5116_);
return v_res_5120_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(lean_object* v_e_5121_, lean_object* v_a_5122_, lean_object* v_a_5123_, lean_object* v_a_5124_, lean_object* v_a_5125_, lean_object* v_a_5126_, lean_object* v_a_5127_, lean_object* v_a_5128_, lean_object* v_a_5129_, lean_object* v_a_5130_, lean_object* v_a_5131_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_5121_, v_a_5122_, v_a_5130_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___boxed(lean_object* v_e_5135_, lean_object* v_a_5136_, lean_object* v_a_5137_, lean_object* v_a_5138_, lean_object* v_a_5139_, lean_object* v_a_5140_, lean_object* v_a_5141_, lean_object* v_a_5142_, lean_object* v_a_5143_, lean_object* v_a_5144_, lean_object* v_a_5145_, lean_object* v_a_5146_){
_start:
{
lean_object* v_res_5147_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(v_e_5135_, v_a_5136_, v_a_5137_, v_a_5138_, v_a_5139_, v_a_5140_, v_a_5141_, v_a_5142_, v_a_5143_, v_a_5144_, v_a_5145_);
v_res_5147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5147_, 0, _res.v0);
}
lean_dec(v_a_5145_);
lean_dec_ref(v_a_5144_);
lean_dec(v_a_5143_);
lean_dec_ref(v_a_5142_);
lean_dec(v_a_5141_);
lean_dec_ref(v_a_5140_);
lean_dec(v_a_5139_);
lean_dec_ref(v_a_5138_);
lean_dec(v_a_5137_);
lean_dec(v_a_5136_);
lean_dec_ref(v_e_5135_);
return v_res_5147_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2(void){
_start:
{
lean_object* v___x_5154_; lean_object* v___x_5155_; lean_object* v___x_5156_; 
v___x_5154_ = lean_box(0);
v___x_5155_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1));
v___x_5156_ = l_Lean_mkConst(v___x_5155_, v___x_5154_);
return v___x_5156_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5(void){
_start:
{
lean_object* v___x_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; 
v___x_5163_ = lean_box(0);
v___x_5164_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4));
v___x_5165_ = l_Lean_mkConst(v___x_5164_, v___x_5163_);
return v___x_5165_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(lean_object* v_e_5166_, lean_object* v_e_x27_5167_, lean_object* v_he_x3f_5168_, lean_object* v_a_5169_, lean_object* v_a_5170_, lean_object* v_a_5171_, lean_object* v_a_5172_, lean_object* v_a_5173_, lean_object* v_a_5174_, lean_object* v_a_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_, lean_object* v_a_5178_){
_start:
{
lean_object* v___y_5180_; uint8_t v___y_5181_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_x27_5167_, v_a_5169_, v_a_5177_);
v___y_5180_ = _res.v0;
v___y_5181_ = _res.v1;
}
if (v___y_5181_ == 0)
{
if (lean_obj_tag(v___y_5180_) == 1)
{
lean_object* v_val_5182_; lean_object* v___y_5183_; uint8_t v___y_5184_; 
v_val_5182_ = lean_ctor_get(v___y_5180_, 0);
lean_inc(v_val_5182_);
lean_dec_ref_known(v___y_5180_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(v_e_x27_5167_, v_val_5182_, v_a_5169_, v_a_5177_);
v___y_5183_ = _res.v0;
v___y_5184_ = _res.v1;
}
if (v___y_5184_ == 0)
{
if (lean_obj_tag(v___y_5183_) == 1)
{
lean_object* v_val_5185_; lean_object* v___y_5186_; uint8_t v___y_5187_; 
v_val_5185_ = lean_ctor_get(v___y_5183_, 0);
lean_inc(v_val_5185_);
lean_dec_ref_known(v___y_5183_, 1);
lean_inc_ref(v_e_5166_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_5166_, v_a_5169_, v_a_5173_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5186_ = _res.v0;
v___y_5187_ = _res.v1;
}
if (v___y_5187_ == 0)
{
uint8_t v___x_5188_; 
v___x_5188_ = lean_unbox(v___y_5186_);
lean_dec(v___y_5186_);
if (v___x_5188_ == 0)
{
lean_object* v___y_5189_; uint8_t v___y_5190_; 
lean_inc_ref(v_e_5166_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_5166_, v_a_5169_, v_a_5173_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5189_ = _res.v0;
v___y_5190_ = _res.v1;
}
if (v___y_5190_ == 0)
{
uint8_t v___x_5191_; 
v___x_5191_ = lean_unbox(v___y_5189_);
lean_dec(v___y_5189_);
if (v___x_5191_ == 0)
{
lean_object* v___x_5192_; uint8_t v_tag_5193_; 
lean_dec(v_val_5185_);
lean_dec(v_val_5182_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v___x_5192_ = lean_box(0);
v_tag_5193_ = 0;
struct lean_results_1 _res = {v___x_5192_, v_tag_5193_};
return _res;
}
else
{
lean_object* v___y_5194_; uint8_t v___y_5195_; 
lean_inc_ref(v_e_5166_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_5166_, v_a_5169_, v_a_5170_, v_a_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5194_ = _res.v0;
v___y_5195_ = _res.v1;
}
if (v___y_5195_ == 0)
{
if (lean_obj_tag(v_he_x3f_5168_) == 1)
{
lean_object* v_val_5196_; lean_object* v___x_5197_; lean_object* v___x_5198_; lean_object* v___y_5199_; uint8_t v___y_5200_; 
v_val_5196_ = lean_ctor_get(v_he_x3f_5168_, 0);
lean_inc(v_val_5196_);
lean_dec_ref_known(v_he_x3f_5168_, 1);
v___x_5197_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2);
lean_inc_ref(v_e_x27_5167_);
v___x_5198_ = l_Lean_mkApp4(v___x_5197_, v_e_5166_, v_e_x27_5167_, v_val_5196_, v___y_5194_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_5185_, v_e_x27_5167_, v___x_5198_, v_val_5182_, v_a_5169_, v_a_5170_, v_a_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5199_ = _res.v0;
v___y_5200_ = _res.v1;
}
lean_dec(v_val_5182_);
struct lean_results_1 _res = {v___y_5199_, v___y_5200_};
return _res;
}
else
{
lean_object* v___y_5201_; uint8_t v___y_5202_; 
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_5166_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_5185_, v_e_x27_5167_, v___y_5194_, v_val_5182_, v_a_5169_, v_a_5170_, v_a_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5201_ = _res.v0;
v___y_5202_ = _res.v1;
}
lean_dec(v_val_5182_);
struct lean_results_1 _res = {v___y_5201_, v___y_5202_};
return _res;
}
}
else
{
uint8_t v_tag_5203_; 
lean_dec(v_val_5185_);
lean_dec(v_val_5182_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v_tag_5203_ = 1;
struct lean_results_1 _res = {v___y_5194_, v_tag_5203_};
return _res;
}
}
}
else
{
uint8_t v_tag_5204_; 
lean_dec(v_val_5185_);
lean_dec(v_val_5182_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v_tag_5204_ = 1;
struct lean_results_1 _res = {v___y_5189_, v_tag_5204_};
return _res;
}
}
else
{
lean_object* v___y_5205_; uint8_t v___y_5206_; 
lean_inc_ref(v_e_5166_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_5166_, v_a_5169_, v_a_5170_, v_a_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5205_ = _res.v0;
v___y_5206_ = _res.v1;
}
if (v___y_5206_ == 0)
{
if (lean_obj_tag(v_he_x3f_5168_) == 1)
{
lean_object* v_val_5207_; lean_object* v___x_5208_; lean_object* v___x_5209_; lean_object* v___y_5210_; uint8_t v___y_5211_; 
v_val_5207_ = lean_ctor_get(v_he_x3f_5168_, 0);
lean_inc(v_val_5207_);
lean_dec_ref_known(v_he_x3f_5168_, 1);
v___x_5208_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5);
lean_inc_ref(v_e_x27_5167_);
v___x_5209_ = l_Lean_mkApp4(v___x_5208_, v_e_5166_, v_e_x27_5167_, v_val_5207_, v___y_5205_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_5185_, v_e_x27_5167_, v___x_5209_, v_val_5182_, v_a_5169_, v_a_5170_, v_a_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5210_ = _res.v0;
v___y_5211_ = _res.v1;
}
lean_dec(v_val_5182_);
struct lean_results_1 _res = {v___y_5210_, v___y_5211_};
return _res;
}
else
{
lean_object* v___y_5212_; uint8_t v___y_5213_; 
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_5166_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_5185_, v_e_x27_5167_, v___y_5205_, v_val_5182_, v_a_5169_, v_a_5170_, v_a_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_);
v___y_5212_ = _res.v0;
v___y_5213_ = _res.v1;
}
lean_dec(v_val_5182_);
struct lean_results_1 _res = {v___y_5212_, v___y_5213_};
return _res;
}
}
else
{
uint8_t v_tag_5214_; 
lean_dec(v_val_5185_);
lean_dec(v_val_5182_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v_tag_5214_ = 1;
struct lean_results_1 _res = {v___y_5205_, v_tag_5214_};
return _res;
}
}
}
else
{
uint8_t v_tag_5215_; 
lean_dec(v_val_5185_);
lean_dec(v_val_5182_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v_tag_5215_ = 1;
struct lean_results_1 _res = {v___y_5186_, v_tag_5215_};
return _res;
}
}
else
{
lean_object* v___x_5216_; uint8_t v_tag_5217_; 
lean_dec(v___y_5183_);
lean_dec(v_val_5182_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v___x_5216_ = lean_box(0);
v_tag_5217_ = 0;
struct lean_results_1 _res = {v___x_5216_, v_tag_5217_};
return _res;
}
}
else
{
uint8_t v_tag_5218_; 
lean_dec(v_val_5182_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v_tag_5218_ = 1;
struct lean_results_1 _res = {v___y_5183_, v_tag_5218_};
return _res;
}
}
else
{
lean_object* v___x_5219_; uint8_t v_tag_5220_; 
lean_dec(v___y_5180_);
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v___x_5219_ = lean_box(0);
v_tag_5220_ = 0;
struct lean_results_1 _res = {v___x_5219_, v_tag_5220_};
return _res;
}
}
else
{
uint8_t v_tag_5221_; 
lean_dec(v_he_x3f_5168_);
lean_dec_ref(v_e_x27_5167_);
lean_dec_ref(v_e_5166_);
v_tag_5221_ = 1;
struct lean_results_1 _res = {v___y_5180_, v_tag_5221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___boxed(lean_object* v_e_5222_, lean_object* v_e_x27_5223_, lean_object* v_he_x3f_5224_, lean_object* v_a_5225_, lean_object* v_a_5226_, lean_object* v_a_5227_, lean_object* v_a_5228_, lean_object* v_a_5229_, lean_object* v_a_5230_, lean_object* v_a_5231_, lean_object* v_a_5232_, lean_object* v_a_5233_, lean_object* v_a_5234_, lean_object* v_a_5235_){
_start:
{
lean_object* v_res_5236_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_5222_, v_e_x27_5223_, v_he_x3f_5224_, v_a_5225_, v_a_5226_, v_a_5227_, v_a_5228_, v_a_5229_, v_a_5230_, v_a_5231_, v_a_5232_, v_a_5233_, v_a_5234_);
v_res_5236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5236_, 0, _res.v0);
}
lean_dec(v_a_5234_);
lean_dec_ref(v_a_5233_);
lean_dec(v_a_5232_);
lean_dec_ref(v_a_5231_);
lean_dec(v_a_5230_);
lean_dec_ref(v_a_5229_);
lean_dec(v_a_5228_);
lean_dec_ref(v_a_5227_);
lean_dec(v_a_5226_);
lean_dec(v_a_5225_);
return v_res_5236_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(lean_object* v_e_5237_, lean_object* v_a_5238_, lean_object* v_a_5239_, lean_object* v_a_5240_, lean_object* v_a_5241_, lean_object* v_a_5242_, lean_object* v_a_5243_, lean_object* v_a_5244_, lean_object* v_a_5245_, lean_object* v_a_5246_, lean_object* v_a_5247_){
_start:
{
lean_object* v___y_5249_; uint8_t v___y_5250_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_5238_, v_a_5246_);
v___y_5249_ = _res.v0;
v___y_5250_ = _res.v1;
}
if (v___y_5250_ == 0)
{
lean_object* v_termMap_5251_; lean_object* v___x_5252_; 
v_termMap_5251_ = lean_ctor_get(v___y_5249_, 3);
lean_inc_ref(v_termMap_5251_);
lean_dec(v___y_5249_);
v___x_5252_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_5251_, v_e_5237_);
lean_dec_ref(v_termMap_5251_);
if (lean_obj_tag(v___x_5252_) == 1)
{
lean_object* v_val_5253_; lean_object* v___x_5255_; uint8_t v_isShared_5256_; uint8_t v_isSharedCheck_5264_; 
v_val_5253_ = lean_ctor_get(v___x_5252_, 0);
v_isSharedCheck_5264_ = !lean_is_exclusive(v___x_5252_);
if (v_isSharedCheck_5264_ == 0)
{
v___x_5255_ = v___x_5252_;
v_isShared_5256_ = v_isSharedCheck_5264_;
goto v_resetjp_5254_;
}
else
{
lean_inc(v_val_5253_);
lean_dec(v___x_5252_);
v___x_5255_ = lean_box(0);
v_isShared_5256_ = v_isSharedCheck_5264_;
goto v_resetjp_5254_;
}
v_resetjp_5254_:
{
lean_object* v_e_5257_; lean_object* v_h_5258_; lean_object* v___x_5260_; 
v_e_5257_ = lean_ctor_get(v_val_5253_, 0);
lean_inc_ref(v_e_5257_);
v_h_5258_ = lean_ctor_get(v_val_5253_, 1);
lean_inc_ref(v_h_5258_);
lean_dec(v_val_5253_);
if (v_isShared_5256_ == 0)
{
lean_ctor_set(v___x_5255_, 0, v_h_5258_);
v___x_5260_ = v___x_5255_;
goto v_reusejp_5259_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v_h_5258_);
v___x_5260_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5259_;
}
v_reusejp_5259_:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_5237_, v_e_5257_, v___x_5260_, v_a_5238_, v_a_5239_, v_a_5240_, v_a_5241_, v_a_5242_, v_a_5243_, v_a_5244_, v_a_5245_, v_a_5246_, v_a_5247_);
}
}
}
else
{
lean_object* v___x_5265_; 
lean_dec(v___x_5252_);
v___x_5265_ = lean_box(0);
lean_inc_ref(v_e_5237_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_5237_, v_e_5237_, v___x_5265_, v_a_5238_, v_a_5239_, v_a_5240_, v_a_5241_, v_a_5242_, v_a_5243_, v_a_5244_, v_a_5245_, v_a_5246_, v_a_5247_);
}
}
else
{
uint8_t v_tag_5268_; 
lean_dec_ref(v_e_5237_);
v_tag_5268_ = 1;
struct lean_results_1 _res = {v___y_5249_, v_tag_5268_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq___boxed(lean_object* v_e_5269_, lean_object* v_a_5270_, lean_object* v_a_5271_, lean_object* v_a_5272_, lean_object* v_a_5273_, lean_object* v_a_5274_, lean_object* v_a_5275_, lean_object* v_a_5276_, lean_object* v_a_5277_, lean_object* v_a_5278_, lean_object* v_a_5279_, lean_object* v_a_5280_){
_start:
{
lean_object* v_res_5281_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_5269_, v_a_5270_, v_a_5271_, v_a_5272_, v_a_5273_, v_a_5274_, v_a_5275_, v_a_5276_, v_a_5277_, v_a_5278_, v_a_5279_);
v_res_5281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5281_, 0, _res.v0);
}
lean_dec(v_a_5279_);
lean_dec_ref(v_a_5278_);
lean_dec(v_a_5277_);
lean_dec_ref(v_a_5276_);
lean_dec(v_a_5275_);
lean_dec_ref(v_a_5274_);
lean_dec(v_a_5273_);
lean_dec_ref(v_a_5272_);
lean_dec(v_a_5271_);
lean_dec(v_a_5270_);
return v_res_5281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(lean_object* v_e_5282_, lean_object* v_a_5283_, lean_object* v_a_5284_, lean_object* v_a_5285_, lean_object* v_a_5286_, lean_object* v_a_5287_, lean_object* v_a_5288_, lean_object* v_a_5289_, lean_object* v_a_5290_, lean_object* v_a_5291_, lean_object* v_a_5292_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_5282_, v_a_5283_, v_a_5284_, v_a_5285_, v_a_5286_, v_a_5287_, v_a_5288_, v_a_5289_, v_a_5290_, v_a_5291_, v_a_5292_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___boxed(lean_object* v_e_5296_, lean_object* v_a_5297_, lean_object* v_a_5298_, lean_object* v_a_5299_, lean_object* v_a_5300_, lean_object* v_a_5301_, lean_object* v_a_5302_, lean_object* v_a_5303_, lean_object* v_a_5304_, lean_object* v_a_5305_, lean_object* v_a_5306_, lean_object* v_a_5307_){
_start:
{
lean_object* v_res_5308_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(v_e_5296_, v_a_5297_, v_a_5298_, v_a_5299_, v_a_5300_, v_a_5301_, v_a_5302_, v_a_5303_, v_a_5304_, v_a_5305_, v_a_5306_);
v_res_5308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5308_, 0, _res.v0);
}
lean_dec(v_a_5306_);
lean_dec_ref(v_a_5305_);
lean_dec(v_a_5304_);
lean_dec_ref(v_a_5303_);
lean_dec(v_a_5302_);
lean_dec_ref(v_a_5301_);
lean_dec(v_a_5300_);
lean_dec_ref(v_a_5299_);
lean_dec(v_a_5298_);
lean_dec(v_a_5297_);
return v_res_5308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_5316_; lean_object* v___x_5317_; 
v___f_5316_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_5317_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_5317_, v___f_5316_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9____boxed(lean_object* v_a_5320_){
_start:
{
lean_object* v_res_5321_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_();
v_res_5321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5321_, 0, _res.v0);
}
return v_res_5321_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(lean_object* v_e_5322_, lean_object* v_a_5323_, lean_object* v_a_5324_, lean_object* v_a_5325_, lean_object* v_a_5326_, lean_object* v_a_5327_, lean_object* v_a_5328_, lean_object* v_a_5329_, lean_object* v_a_5330_, lean_object* v_a_5331_, lean_object* v_a_5332_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_5322_, v_a_5323_, v_a_5324_, v_a_5325_, v_a_5326_, v_a_5327_, v_a_5328_, v_a_5329_, v_a_5330_, v_a_5331_, v_a_5332_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___boxed(lean_object* v_e_5336_, lean_object* v_a_5337_, lean_object* v_a_5338_, lean_object* v_a_5339_, lean_object* v_a_5340_, lean_object* v_a_5341_, lean_object* v_a_5342_, lean_object* v_a_5343_, lean_object* v_a_5344_, lean_object* v_a_5345_, lean_object* v_a_5346_, lean_object* v_a_5347_){
_start:
{
lean_object* v_res_5348_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(v_e_5336_, v_a_5337_, v_a_5338_, v_a_5339_, v_a_5340_, v_a_5341_, v_a_5342_, v_a_5343_, v_a_5344_, v_a_5345_, v_a_5346_);
v_res_5348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5348_, 0, _res.v0);
}
lean_dec(v_a_5346_);
lean_dec_ref(v_a_5345_);
lean_dec(v_a_5344_);
lean_dec_ref(v_a_5343_);
lean_dec(v_a_5342_);
lean_dec_ref(v_a_5341_);
lean_dec(v_a_5340_);
lean_dec_ref(v_a_5339_);
lean_dec(v_a_5338_);
lean_dec(v_a_5337_);
return v_res_5348_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_5355_; lean_object* v___x_5356_; 
v___f_5355_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_5356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_));
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_5356_, v___f_5355_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9____boxed(lean_object* v_a_5359_){
_start:
{
lean_object* v_res_5360_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_();
v_res_5360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5360_, 0, _res.v0);
}
return v_res_5360_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(lean_object* v_e_5361_, lean_object* v_a_5362_, lean_object* v_a_5363_){
_start:
{
lean_object* v___y_5365_; uint8_t v___y_5366_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_5362_, v_a_5363_);
v___y_5365_ = _res.v0;
v___y_5366_ = _res.v1;
}
if (v___y_5366_ == 0)
{
lean_object* v_termMap_5367_; lean_object* v___x_5368_; uint8_t v_tag_5369_; 
v_termMap_5367_ = lean_ctor_get(v___y_5365_, 3);
lean_inc_ref(v_termMap_5367_);
lean_dec(v___y_5365_);
v___x_5368_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_5367_, v_e_5361_);
lean_dec_ref(v_termMap_5367_);
v_tag_5369_ = 0;
struct lean_results_1 _res = {v___x_5368_, v_tag_5369_};
return _res;
}
else
{
uint8_t v_tag_5370_; 
v_tag_5370_ = 1;
struct lean_results_1 _res = {v___y_5365_, v_tag_5370_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg___boxed(lean_object* v_e_5371_, lean_object* v_a_5372_, lean_object* v_a_5373_, lean_object* v_a_5374_){
_start:
{
lean_object* v_res_5375_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_5371_, v_a_5372_, v_a_5373_);
v_res_5375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5375_, 0, _res.v0);
}
lean_dec_ref(v_a_5373_);
lean_dec(v_a_5372_);
lean_dec_ref(v_e_5371_);
return v_res_5375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(lean_object* v_e_5376_, lean_object* v_a_5377_, lean_object* v_a_5378_, lean_object* v_a_5379_, lean_object* v_a_5380_, lean_object* v_a_5381_, lean_object* v_a_5382_, lean_object* v_a_5383_, lean_object* v_a_5384_, lean_object* v_a_5385_, lean_object* v_a_5386_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_5376_, v_a_5377_, v_a_5385_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___boxed(lean_object* v_e_5390_, lean_object* v_a_5391_, lean_object* v_a_5392_, lean_object* v_a_5393_, lean_object* v_a_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_, lean_object* v_a_5397_, lean_object* v_a_5398_, lean_object* v_a_5399_, lean_object* v_a_5400_, lean_object* v_a_5401_){
_start:
{
lean_object* v_res_5402_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(v_e_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_, v_a_5400_);
v_res_5402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5402_, 0, _res.v0);
}
lean_dec(v_a_5400_);
lean_dec_ref(v_a_5399_);
lean_dec(v_a_5398_);
lean_dec_ref(v_a_5397_);
lean_dec(v_a_5396_);
lean_dec_ref(v_a_5395_);
lean_dec(v_a_5394_);
lean_dec_ref(v_a_5393_);
lean_dec(v_a_5392_);
lean_dec(v_a_5391_);
lean_dec_ref(v_e_5390_);
return v_res_5402_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8(void){
_start:
{
uint8_t v___x_5427_; lean_object* v___x_5428_; lean_object* v___x_5429_; 
v___x_5427_ = 0;
v___x_5428_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5429_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5429_, 0, v___x_5428_);
lean_ctor_set_uint8(v___x_5429_, sizeof(void*)*1, v___x_5427_);
return v___x_5429_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10(void){
_start:
{
lean_object* v___x_5431_; lean_object* v___x_5432_; 
v___x_5431_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__9));
v___x_5432_ = l_Lean_stringToMessageData(v___x_5431_);
return v___x_5432_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(lean_object* v_a_5433_, lean_object* v_b_5434_, lean_object* v_h_5435_, lean_object* v_a_5436_, lean_object* v_a_5437_, lean_object* v_a_5438_, lean_object* v_a_5439_, lean_object* v_a_5440_, lean_object* v_a_5441_, lean_object* v_a_5442_, lean_object* v_a_5443_, lean_object* v_a_5444_, lean_object* v_a_5445_){
_start:
{
lean_object* v___y_5448_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5454_; lean_object* v___y_5455_; lean_object* v___y_5456_; lean_object* v___y_5457_; lean_object* v___y_5458_; lean_object* v___y_5501_; uint8_t v___y_5502_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_a_5433_, v_a_5436_, v_a_5444_);
v___y_5501_ = _res.v0;
v___y_5502_ = _res.v1;
}
if (v___y_5502_ == 0)
{
if (lean_obj_tag(v___y_5501_) == 1)
{
lean_object* v_val_5503_; lean_object* v___y_5504_; uint8_t v___y_5505_; 
v_val_5503_ = lean_ctor_get(v___y_5501_, 0);
lean_inc(v_val_5503_);
lean_dec_ref_known(v___y_5501_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_b_5434_, v_a_5436_, v_a_5444_);
v___y_5504_ = _res.v0;
v___y_5505_ = _res.v1;
}
if (v___y_5505_ == 0)
{
if (lean_obj_tag(v___y_5504_) == 1)
{
lean_object* v_val_5506_; uint8_t v___x_5507_; 
v_val_5506_ = lean_ctor_get(v___y_5504_, 0);
lean_inc(v_val_5506_);
lean_dec_ref_known(v___y_5504_, 1);
v___x_5507_ = lean_nat_dec_eq(v_val_5503_, v_val_5506_);
lean_dec(v_val_5506_);
if (v___x_5507_ == 0)
{
lean_object* v___x_5508_; uint8_t v_tag_5509_; 
lean_dec(v_val_5503_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v___x_5508_ = lean_box(0);
v_tag_5509_ = 0;
struct lean_results_1 _res = {v___x_5508_, v_tag_5509_};
return _res;
}
else
{
lean_object* v_toCold_5510_; lean_object* v_options_5511_; uint8_t v_hasTrace_5512_; 
v_toCold_5510_ = lean_ctor_get(v_a_5444_, 0);
v_options_5511_ = lean_ctor_get(v_toCold_5510_, 2);
v_hasTrace_5512_ = lean_ctor_get_uint8(v_options_5511_, sizeof(void*)*1);
if (v_hasTrace_5512_ == 0)
{
v___y_5448_ = v_val_5503_;
v___y_5449_ = v_a_5436_;
v___y_5450_ = v_a_5437_;
v___y_5451_ = v_a_5438_;
v___y_5452_ = v_a_5439_;
v___y_5453_ = v_a_5440_;
v___y_5454_ = v_a_5441_;
v___y_5455_ = v_a_5442_;
v___y_5456_ = v_a_5443_;
v___y_5457_ = v_a_5444_;
v___y_5458_ = v_a_5445_;
goto v___jp_5447_;
}
else
{
lean_object* v_inheritedTraceOptions_5513_; lean_object* v___x_5514_; lean_object* v___x_5515_; uint8_t v___x_5516_; 
v_inheritedTraceOptions_5513_ = lean_ctor_get(v_toCold_5510_, 11);
v___x_5514_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5515_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_5516_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5513_, v_options_5511_, v___x_5515_);
if (v___x_5516_ == 0)
{
v___y_5448_ = v_val_5503_;
v___y_5449_ = v_a_5436_;
v___y_5450_ = v_a_5437_;
v___y_5451_ = v_a_5438_;
v___y_5452_ = v_a_5439_;
v___y_5453_ = v_a_5440_;
v___y_5454_ = v_a_5441_;
v___y_5455_ = v_a_5442_;
v___y_5456_ = v_a_5443_;
v___y_5457_ = v_a_5444_;
v___y_5458_ = v_a_5445_;
goto v___jp_5447_;
}
else
{
lean_object* v___x_5517_; lean_object* v___x_5518_; lean_object* v___x_5519_; lean_object* v___x_5520_; lean_object* v___x_5521_; lean_object* v___y_5522_; uint8_t v___y_5523_; 
lean_inc_ref(v_a_5433_);
v___x_5517_ = l_Lean_MessageData_ofExpr(v_a_5433_);
v___x_5518_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10);
v___x_5519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5519_, 0, v___x_5517_);
lean_ctor_set(v___x_5519_, 1, v___x_5518_);
lean_inc_ref(v_b_5434_);
v___x_5520_ = l_Lean_MessageData_ofExpr(v_b_5434_);
v___x_5521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5521_, 0, v___x_5519_);
lean_ctor_set(v___x_5521_, 1, v___x_5520_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_5514_, v___x_5521_, v_a_5442_, v_a_5443_, v_a_5444_, v_a_5445_);
v___y_5522_ = _res.v0;
v___y_5523_ = _res.v1;
}
if (v___y_5523_ == 0)
{
lean_dec(v___y_5522_);
v___y_5448_ = v_val_5503_;
v___y_5449_ = v_a_5436_;
v___y_5450_ = v_a_5437_;
v___y_5451_ = v_a_5438_;
v___y_5452_ = v_a_5439_;
v___y_5453_ = v_a_5440_;
v___y_5454_ = v_a_5441_;
v___y_5455_ = v_a_5442_;
v___y_5456_ = v_a_5443_;
v___y_5457_ = v_a_5444_;
v___y_5458_ = v_a_5445_;
goto v___jp_5447_;
}
else
{
lean_dec(v_val_5503_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
struct lean_results_1 _res = {v___y_5522_, v___y_5523_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_5524_; uint8_t v_tag_5525_; 
lean_dec(v___y_5504_);
lean_dec(v_val_5503_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v___x_5524_ = lean_box(0);
v_tag_5525_ = 0;
struct lean_results_1 _res = {v___x_5524_, v_tag_5525_};
return _res;
}
}
else
{
uint8_t v_tag_5526_; 
lean_dec(v_val_5503_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5526_ = 1;
struct lean_results_1 _res = {v___y_5504_, v_tag_5526_};
return _res;
}
}
else
{
lean_object* v___x_5527_; uint8_t v_tag_5528_; 
lean_dec(v___y_5501_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v___x_5527_ = lean_box(0);
v_tag_5528_ = 0;
struct lean_results_1 _res = {v___x_5527_, v_tag_5528_};
return _res;
}
}
else
{
uint8_t v_tag_5529_; 
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5529_ = 1;
struct lean_results_1 _res = {v___y_5501_, v_tag_5529_};
return _res;
}
v___jp_5447_:
{
lean_object* v___y_5459_; uint8_t v___y_5460_; 
lean_inc_ref(v_a_5433_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_a_5433_, v___y_5448_, v___y_5449_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5459_ = _res.v0;
v___y_5460_ = _res.v1;
}
if (v___y_5460_ == 0)
{
lean_object* v___y_5461_; uint8_t v___y_5462_; 
lean_inc_ref(v_b_5434_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_b_5434_, v___y_5448_, v___y_5449_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5461_ = _res.v0;
v___y_5462_ = _res.v1;
}
if (v___y_5462_ == 0)
{
lean_object* v___y_5463_; uint8_t v___y_5464_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isRing(v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5463_ = _res.v0;
v___y_5464_ = _res.v1;
}
if (v___y_5464_ == 0)
{
uint8_t v___x_5465_; 
v___x_5465_ = lean_unbox(v___y_5463_);
if (v___x_5465_ == 0)
{
lean_object* v___x_5466_; lean_object* v___y_5467_; uint8_t v___y_5468_; 
v___x_5466_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_5466_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5467_ = _res.v0;
v___y_5468_ = _res.v1;
}
if (v___y_5468_ == 0)
{
lean_object* v___x_5469_; lean_object* v___x_5470_; lean_object* v___y_5471_; uint8_t v___y_5472_; 
lean_inc_ref(v_h_5435_);
lean_inc_ref(v_b_5434_);
lean_inc_ref(v_a_5433_);
v___x_5469_ = l_Lean_mkApp3(v___y_5467_, v_a_5433_, v_b_5434_, v_h_5435_);
v___x_5470_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_5470_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5471_ = _res.v0;
v___y_5472_ = _res.v1;
}
if (v___y_5472_ == 0)
{
lean_object* v___x_5473_; lean_object* v___x_5474_; lean_object* v___x_5475_; uint8_t v___x_5476_; lean_object* v___y_5477_; uint8_t v___y_5478_; 
v___x_5473_ = l_Lean_mkApp3(v___y_5471_, v_a_5433_, v_b_5434_, v_h_5435_);
v___x_5474_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5475_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5475_, 0, v___x_5474_);
v___x_5476_ = lean_unbox(v___y_5463_);
lean_dec(v___y_5463_);
lean_ctor_set_uint8(v___x_5475_, sizeof(void*)*1, v___x_5476_);
lean_inc_ref(v___x_5475_);
lean_inc(v___y_5461_);
lean_inc(v___y_5459_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_addEdge(v___y_5459_, v___y_5461_, v___x_5475_, v___x_5469_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5477_ = _res.v0;
v___y_5478_ = _res.v1;
}
if (v___y_5478_ == 0)
{
lean_object* v___y_5479_; uint8_t v___y_5480_; 
lean_dec(v___y_5477_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_addEdge(v___y_5461_, v___y_5459_, v___x_5475_, v___x_5473_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5479_ = _res.v0;
v___y_5480_ = _res.v1;
}
lean_dec(v___y_5448_);
struct lean_results_1 _res = {v___y_5479_, v___y_5480_};
return _res;
}
else
{
lean_dec_ref_known(v___x_5475_, 1);
lean_dec_ref(v___x_5473_);
lean_dec(v___y_5461_);
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
struct lean_results_1 _res = {v___y_5477_, v___y_5478_};
return _res;
}
}
else
{
uint8_t v_tag_5481_; 
lean_dec_ref(v___x_5469_);
lean_dec(v___y_5463_);
lean_dec(v___y_5461_);
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5481_ = 1;
struct lean_results_1 _res = {v___y_5471_, v_tag_5481_};
return _res;
}
}
else
{
uint8_t v_tag_5482_; 
lean_dec(v___y_5463_);
lean_dec(v___y_5461_);
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5482_ = 1;
struct lean_results_1 _res = {v___y_5467_, v_tag_5482_};
return _res;
}
}
else
{
lean_object* v___x_5483_; lean_object* v___y_5484_; uint8_t v___y_5485_; 
lean_dec(v___y_5463_);
v___x_5483_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_5483_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5484_ = _res.v0;
v___y_5485_ = _res.v1;
}
if (v___y_5485_ == 0)
{
lean_object* v___x_5486_; lean_object* v___x_5487_; lean_object* v___y_5488_; uint8_t v___y_5489_; 
lean_inc_ref(v_h_5435_);
lean_inc_ref(v_b_5434_);
lean_inc_ref(v_a_5433_);
v___x_5486_ = l_Lean_mkApp3(v___y_5484_, v_a_5433_, v_b_5434_, v_h_5435_);
v___x_5487_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_5487_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5488_ = _res.v0;
v___y_5489_ = _res.v1;
}
if (v___y_5489_ == 0)
{
lean_object* v___x_5490_; lean_object* v___x_5491_; lean_object* v___y_5492_; uint8_t v___y_5493_; 
v___x_5490_ = l_Lean_mkApp3(v___y_5488_, v_a_5433_, v_b_5434_, v_h_5435_);
v___x_5491_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8);
lean_inc(v___y_5461_);
lean_inc(v___y_5459_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_addEdge(v___y_5459_, v___y_5461_, v___x_5491_, v___x_5486_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5492_ = _res.v0;
v___y_5493_ = _res.v1;
}
if (v___y_5493_ == 0)
{
lean_object* v___y_5494_; uint8_t v___y_5495_; 
lean_dec(v___y_5492_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_addEdge(v___y_5461_, v___y_5459_, v___x_5491_, v___x_5490_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5494_ = _res.v0;
v___y_5495_ = _res.v1;
}
lean_dec(v___y_5448_);
struct lean_results_1 _res = {v___y_5494_, v___y_5495_};
return _res;
}
else
{
lean_dec_ref(v___x_5490_);
lean_dec(v___y_5461_);
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
struct lean_results_1 _res = {v___y_5492_, v___y_5493_};
return _res;
}
}
else
{
uint8_t v_tag_5496_; 
lean_dec_ref(v___x_5486_);
lean_dec(v___y_5461_);
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5496_ = 1;
struct lean_results_1 _res = {v___y_5488_, v_tag_5496_};
return _res;
}
}
else
{
uint8_t v_tag_5497_; 
lean_dec(v___y_5461_);
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5497_ = 1;
struct lean_results_1 _res = {v___y_5484_, v_tag_5497_};
return _res;
}
}
}
else
{
uint8_t v_tag_5498_; 
lean_dec(v___y_5461_);
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5498_ = 1;
struct lean_results_1 _res = {v___y_5463_, v_tag_5498_};
return _res;
}
}
else
{
uint8_t v_tag_5499_; 
lean_dec(v___y_5459_);
lean_dec(v___y_5448_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5499_ = 1;
struct lean_results_1 _res = {v___y_5461_, v_tag_5499_};
return _res;
}
}
else
{
uint8_t v_tag_5500_; 
lean_dec(v___y_5448_);
lean_dec_ref(v_h_5435_);
lean_dec_ref(v_b_5434_);
lean_dec_ref(v_a_5433_);
v_tag_5500_ = 1;
struct lean_results_1 _res = {v___y_5459_, v_tag_5500_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___boxed(lean_object* v_a_5530_, lean_object* v_b_5531_, lean_object* v_h_5532_, lean_object* v_a_5533_, lean_object* v_a_5534_, lean_object* v_a_5535_, lean_object* v_a_5536_, lean_object* v_a_5537_, lean_object* v_a_5538_, lean_object* v_a_5539_, lean_object* v_a_5540_, lean_object* v_a_5541_, lean_object* v_a_5542_, lean_object* v_a_5543_){
_start:
{
lean_object* v_res_5544_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_5530_, v_b_5531_, v_h_5532_, v_a_5533_, v_a_5534_, v_a_5535_, v_a_5536_, v_a_5537_, v_a_5538_, v_a_5539_, v_a_5540_, v_a_5541_, v_a_5542_);
v_res_5544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5544_, 0, _res.v0);
}
lean_dec(v_a_5542_);
lean_dec_ref(v_a_5541_);
lean_dec(v_a_5540_);
lean_dec_ref(v_a_5539_);
lean_dec(v_a_5538_);
lean_dec_ref(v_a_5537_);
lean_dec(v_a_5536_);
lean_dec_ref(v_a_5535_);
lean_dec(v_a_5534_);
lean_dec(v_a_5533_);
return v_res_5544_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6(void){
_start:
{
lean_object* v___x_5560_; lean_object* v___x_5561_; lean_object* v___x_5562_; 
v___x_5560_ = lean_box(0);
v___x_5561_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__5));
v___x_5562_ = l_Lean_mkConst(v___x_5561_, v___x_5560_);
return v___x_5562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_processNewEq(lean_object* v_a_5563_, lean_object* v_b_5564_, lean_object* v_a_5565_, lean_object* v_a_5566_, lean_object* v_a_5567_, lean_object* v_a_5568_, lean_object* v_a_5569_, lean_object* v_a_5570_, lean_object* v_a_5571_, lean_object* v_a_5572_, lean_object* v_a_5573_, lean_object* v_a_5574_){
_start:
{
size_t v___x_5576_; size_t v___x_5577_; uint8_t v___x_5578_; 
v___x_5576_ = lean_ptr_addr(v_a_5563_);
v___x_5577_ = lean_ptr_addr(v_b_5564_);
v___x_5578_ = lean_usize_dec_eq(v___x_5576_, v___x_5577_);
if (v___x_5578_ == 0)
{
lean_object* v___x_5579_; 
lean_inc_ref(v_b_5564_);
lean_inc_ref(v_a_5563_);
v___x_5579_ = lean_grind_mk_eq_proof(v_a_5563_, v_b_5564_, v_a_5565_, v_a_5566_, v_a_5567_, v_a_5568_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_);
if (lean_ptr_tag(v___x_5579_) == 0)
{
lean_object* v_a_5580_; lean_object* v___y_5581_; uint8_t v___y_5582_; 
v_a_5580_ = lean_ctor_get(v___x_5579_, 0);
lean_inc(v_a_5580_);
lean_dec_ref_known(v___x_5579_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_a_5563_, v_a_5565_, v_a_5573_);
v___y_5581_ = _res.v0;
v___y_5582_ = _res.v1;
}
if (v___y_5582_ == 0)
{
if (lean_obj_tag(v___y_5581_) == 1)
{
lean_object* v_val_5583_; lean_object* v_e_5584_; lean_object* v_h_5585_; lean_object* v_00_u03b1_5586_; lean_object* v___y_5587_; uint8_t v___y_5588_; 
v_val_5583_ = lean_ctor_get(v___y_5581_, 0);
lean_inc(v_val_5583_);
lean_dec_ref_known(v___y_5581_, 1);
v_e_5584_ = lean_ctor_get(v_val_5583_, 0);
lean_inc_ref(v_e_5584_);
v_h_5585_ = lean_ctor_get(v_val_5583_, 1);
lean_inc_ref(v_h_5585_);
v_00_u03b1_5586_ = lean_ctor_get(v_val_5583_, 2);
lean_inc_ref(v_00_u03b1_5586_);
lean_dec(v_val_5583_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_b_5564_, v_a_5565_, v_a_5573_);
v___y_5587_ = _res.v0;
v___y_5588_ = _res.v1;
}
if (v___y_5588_ == 0)
{
if (lean_obj_tag(v___y_5587_) == 1)
{
lean_object* v_val_5589_; lean_object* v_e_5590_; lean_object* v_h_5591_; lean_object* v___x_5592_; uint8_t v___x_5593_; 
v_val_5589_ = lean_ctor_get(v___y_5587_, 0);
lean_inc(v_val_5589_);
lean_dec_ref_known(v___y_5587_, 1);
v_e_5590_ = lean_ctor_get(v_val_5589_, 0);
lean_inc_ref(v_e_5590_);
v_h_5591_ = lean_ctor_get(v_val_5589_, 1);
lean_inc_ref(v_h_5591_);
lean_dec(v_val_5589_);
v___x_5592_ = l_Lean_Int_mkType;
v___x_5593_ = lean_expr_eqv(v_00_u03b1_5586_, v___x_5592_);
if (v___x_5593_ == 0)
{
lean_object* v___y_5594_; uint8_t v___y_5595_; 
lean_inc_ref(v_00_u03b1_5586_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_00_u03b1_5586_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_);
v___y_5594_ = _res.v0;
v___y_5595_ = _res.v1;
}
if (v___y_5595_ == 0)
{
lean_object* v___x_5596_; lean_object* v___x_5597_; lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___x_5600_; lean_object* v___y_5601_; uint8_t v___y_5602_; 
v___x_5596_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__1));
v___x_5597_ = lean_box(0);
v___x_5598_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5598_, 0, v___y_5594_);
lean_ctor_set(v___x_5598_, 1, v___x_5597_);
lean_inc_ref(v___x_5598_);
v___x_5599_ = l_Lean_mkConst(v___x_5596_, v___x_5598_);
lean_inc_ref(v_00_u03b1_5586_);
v___x_5600_ = l_Lean_Expr_app___override(v___x_5599_, v_00_u03b1_5586_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance(v___x_5600_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_);
v___y_5601_ = _res.v0;
v___y_5602_ = _res.v1;
}
if (v___y_5602_ == 0)
{
lean_object* v___x_5603_; lean_object* v___x_5604_; lean_object* v___x_5605_; 
v___x_5603_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__3));
v___x_5604_ = l_Lean_mkConst(v___x_5603_, v___x_5598_);
lean_inc_ref(v_e_5590_);
lean_inc_ref(v_e_5584_);
v___x_5605_ = l_Lean_mkApp9(v___x_5604_, v_00_u03b1_5586_, v___y_5601_, v_a_5563_, v_b_5564_, v_e_5584_, v_e_5590_, v_h_5585_, v_h_5591_, v_a_5580_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_5584_, v_e_5590_, v___x_5605_, v_a_5565_, v_a_5566_, v_a_5567_, v_a_5568_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_);
}
else
{
uint8_t v_tag_5608_; 
lean_dec_ref_known(v___x_5598_, 2);
lean_dec_ref(v_h_5591_);
lean_dec_ref(v_e_5590_);
lean_dec_ref(v_00_u03b1_5586_);
lean_dec_ref(v_h_5585_);
lean_dec_ref(v_e_5584_);
lean_dec(v_a_5580_);
lean_dec_ref(v_b_5564_);
lean_dec_ref(v_a_5563_);
v_tag_5608_ = 1;
struct lean_results_1 _res = {v___y_5601_, v_tag_5608_};
return _res;
}
}
else
{
uint8_t v_tag_5609_; 
lean_dec_ref(v_h_5591_);
lean_dec_ref(v_e_5590_);
lean_dec_ref(v_00_u03b1_5586_);
lean_dec_ref(v_h_5585_);
lean_dec_ref(v_e_5584_);
lean_dec(v_a_5580_);
lean_dec_ref(v_b_5564_);
lean_dec_ref(v_a_5563_);
v_tag_5609_ = 1;
struct lean_results_1 _res = {v___y_5594_, v_tag_5609_};
return _res;
}
}
else
{
lean_object* v___x_5610_; lean_object* v___x_5611_; 
lean_dec_ref(v_00_u03b1_5586_);
v___x_5610_ = lean_obj_once(&l_Lean_Meta_Grind_Order_processNewEq___closed__6, &l_Lean_Meta_Grind_Order_processNewEq___closed__6_once, _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6);
lean_inc_ref(v_e_5590_);
lean_inc_ref(v_e_5584_);
v___x_5611_ = l_Lean_mkApp7(v___x_5610_, v_a_5563_, v_b_5564_, v_e_5584_, v_e_5590_, v_h_5585_, v_h_5591_, v_a_5580_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_5584_, v_e_5590_, v___x_5611_, v_a_5565_, v_a_5566_, v_a_5567_, v_a_5568_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_);
}
}
else
{
lean_object* v___x_5614_; uint8_t v_tag_5615_; 
lean_dec(v___y_5587_);
lean_dec_ref(v_00_u03b1_5586_);
lean_dec_ref(v_h_5585_);
lean_dec_ref(v_e_5584_);
lean_dec(v_a_5580_);
lean_dec_ref(v_b_5564_);
lean_dec_ref(v_a_5563_);
v___x_5614_ = lean_box(0);
v_tag_5615_ = 0;
struct lean_results_1 _res = {v___x_5614_, v_tag_5615_};
return _res;
}
}
else
{
uint8_t v_tag_5616_; 
lean_dec_ref(v_00_u03b1_5586_);
lean_dec_ref(v_h_5585_);
lean_dec_ref(v_e_5584_);
lean_dec(v_a_5580_);
lean_dec_ref(v_b_5564_);
lean_dec_ref(v_a_5563_);
v_tag_5616_ = 1;
struct lean_results_1 _res = {v___y_5587_, v_tag_5616_};
return _res;
}
}
else
{
lean_dec(v___y_5581_);
return l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_5563_, v_b_5564_, v_a_5580_, v_a_5565_, v_a_5566_, v_a_5567_, v_a_5568_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_);
}
}
else
{
uint8_t v_tag_5619_; 
lean_dec(v_a_5580_);
lean_dec_ref(v_b_5564_);
lean_dec_ref(v_a_5563_);
v_tag_5619_ = 1;
struct lean_results_1 _res = {v___y_5581_, v_tag_5619_};
return _res;
}
}
else
{
lean_object* v_a_5620_; uint8_t v_tag_5621_; 
lean_dec_ref(v_b_5564_);
lean_dec_ref(v_a_5563_);
v_a_5620_ = lean_ctor_get(v___x_5579_, 0);
lean_inc(v_a_5620_);
lean_dec_ref_known(v___x_5579_, 1);
v_tag_5621_ = 1;
struct lean_results_1 _res = {v_a_5620_, v_tag_5621_};
return _res;
}
}
else
{
lean_object* v___x_5622_; uint8_t v_tag_5623_; 
lean_dec_ref(v_b_5564_);
lean_dec_ref(v_a_5563_);
v___x_5622_ = lean_box(0);
v_tag_5623_ = 0;
struct lean_results_1 _res = {v___x_5622_, v_tag_5623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq___boxed(lean_object* v_a_5624_, lean_object* v_b_5625_, lean_object* v_a_5626_, lean_object* v_a_5627_, lean_object* v_a_5628_, lean_object* v_a_5629_, lean_object* v_a_5630_, lean_object* v_a_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_, lean_object* v_a_5634_, lean_object* v_a_5635_, lean_object* v_a_5636_){
_start:
{
lean_object* v_res_5637_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_processNewEq(v_a_5624_, v_b_5625_, v_a_5626_, v_a_5627_, v_a_5628_, v_a_5629_, v_a_5630_, v_a_5631_, v_a_5632_, v_a_5633_, v_a_5634_, v_a_5635_);
v_res_5637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5637_, 0, _res.v0);
}
lean_dec(v_a_5635_);
lean_dec_ref(v_a_5634_);
lean_dec(v_a_5633_);
lean_dec_ref(v_a_5632_);
lean_dec(v_a_5631_);
lean_dec_ref(v_a_5630_);
lean_dec(v_a_5629_);
lean_dec_ref(v_a_5628_);
lean_dec(v_a_5627_);
lean_dec(v_a_5626_);
return v_res_5637_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Order(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_Proof(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_Assert(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Order_Assert(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Order_OrderM(uint8_t builtin);
lean_object* initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* initialize_Init_Grind_Order(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Order_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Order_Proof(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Order_Assert(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Order_OrderM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Order_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Order_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Order_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Order_Assert(builtin);
}
#ifdef __cplusplus
}
#endif
