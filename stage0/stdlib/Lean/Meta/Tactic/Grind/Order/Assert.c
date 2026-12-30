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
lean_object* l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Order_modifyStruct___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_getProof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lean_Meta_Grind_Order_get_x27___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(lean_object*);
uint8_t l_Lean_Meta_Grind_Order_Weight_isNeg(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_getExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_isPartialOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Order_Weight_isZero(lean_object*);
lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_pushEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkPropagateEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkPropagateEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* l_Lean_Meta_Grind_Order_mkUnsatProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkSelfUnsatProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_isInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_isLinearPreorder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
lean_object* l_Lean_Meta_Grind_Order_mkLinearOrdRingPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_isRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_hasLt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkLeLinearPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_getNodeId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkLePreorderPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkOrdRingPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Order_mkPropagateSelfEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_mkPropagateSelfEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Tactic.Grind.Order.Assert"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.mkProofForPath"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "internal `grind` error, order module failed to find path from"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\nto"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Lean.Meta.Grind.Order.propagateSelfEqTrue"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "assertion violation: c.u == c.v\n  "};
static const lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Meta.Grind.Order.propagateSelfEqFalse"};
static const lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(lean_object* v_u_1_, lean_object* v_v_2_, lean_object* v_p_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_w_16_; uint8_t v___x_17_; 
v_w_16_ = lean_ctor_get(v_p_3_, 0);
v___x_17_ = lean_nat_dec_eq(v_u_1_, v_w_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_u_1_, v_w_16_, v_a_4_, v_a_5_, v_a_11_, v_a_12_, v_a_13_, v_a_14_);
if (lean_ptr_tag(v___x_18_) == 0)
{
lean_object* v_a_19_; lean_object* v___x_20_; 
v_a_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_19_);
lean_dec_ref_known(v___x_18_, 1);
v___x_20_ = l_Lean_Meta_Grind_Order_mkTrans(v_a_19_, v_p_3_, v_v_2_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_);
if (lean_ptr_tag(v___x_20_) == 0)
{
lean_object* v_a_21_; 
v_a_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_20_, 1);
v_p_3_ = v_a_21_;
goto _start;
}
else
{
return v___x_20_;
}
}
else
{
lean_dec_ref(v_p_3_);
return v___x_18_;
}
}
else
{
lean_object* v___x_23_; 
v___x_23_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_23_, 0, v_p_3_);
return v___x_23_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go___boxed(lean_object* v_u_24_, lean_object* v_v_25_, lean_object* v_p_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_24_, v_v_25_, v_p_26_, v_a_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
lean_dec(v_a_35_);
lean_dec_ref(v_a_34_);
lean_dec(v_a_33_);
lean_dec_ref(v_a_32_);
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
lean_dec(v_a_29_);
lean_dec(v_a_28_);
lean_dec(v_a_27_);
lean_dec(v_v_25_);
lean_dec(v_u_24_);
return v_res_39_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0(void){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(lean_object* v_msg_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v___x_54_; lean_object* v___f_55_; lean_object* v___x_9371__overap_56_; lean_object* v___x_57_; 
v___x_54_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0);
v___f_55_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_55_, 0, v___x_54_);
v___x_9371__overap_56_ = lean_panic_fn_borrowed(v___f_55_, v_msg_41_);
lean_dec_ref(v___f_55_);
lean_inc(v___y_52_);
lean_inc_ref(v___y_51_);
lean_inc(v___y_50_);
lean_inc_ref(v___y_49_);
lean_inc(v___y_48_);
lean_inc_ref(v___y_47_);
lean_inc(v___y_46_);
lean_inc_ref(v___y_45_);
lean_inc(v___y_44_);
lean_inc(v___y_43_);
lean_inc(v___y_42_);
v___x_57_ = lean_apply_12(v___x_9371__overap_56_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, lean_box(0));
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___boxed(lean_object* v_msg_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(v_msg_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_);
lean_dec(v___y_69_);
lean_dec_ref(v___y_68_);
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec(v___y_60_);
lean_dec(v___y_59_);
return v_res_71_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3(void){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_75_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__2));
v___x_76_ = lean_unsigned_to_nat(40u);
v___x_77_ = lean_unsigned_to_nat(21u);
v___x_78_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__1));
v___x_79_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_80_ = l_mkPanicMessageWithDecl(v___x_79_, v___x_78_, v___x_77_, v___x_76_, v___x_75_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(lean_object* v_u_81_, lean_object* v_v_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = l_Lean_Meta_Grind_Order_isPathViaZero___redArg(v_u_81_, v_v_82_, v_a_83_, v_a_84_, v_a_92_);
if (lean_ptr_tag(v___x_95_) == 0)
{
lean_object* v_a_96_; uint8_t v___x_97_; 
v_a_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_a_96_);
lean_dec_ref_known(v___x_95_, 1);
v___x_97_ = lean_unbox(v_a_96_);
lean_dec(v_a_96_);
if (v___x_97_ == 0)
{
lean_object* v___x_98_; 
v___x_98_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_u_81_, v_v_82_, v_a_83_, v_a_84_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_ptr_tag(v___x_98_) == 0)
{
lean_object* v_a_99_; lean_object* v___x_100_; 
v_a_99_ = lean_ctor_get(v___x_98_, 0);
lean_inc(v_a_99_);
lean_dec_ref_known(v___x_98_, 1);
v___x_100_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_81_, v_v_82_, v_a_99_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_ptr_tag(v___x_100_) == 0)
{
lean_object* v_a_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_109_; 
v_a_101_ = lean_ctor_get(v___x_100_, 0);
v_isSharedCheck_109_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_109_ == 0)
{
v___x_103_ = v___x_100_;
v_isShared_104_ = v_isSharedCheck_109_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_a_101_);
lean_dec(v___x_100_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_109_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v_proof_105_; lean_object* v___x_107_; 
v_proof_105_ = lean_ctor_get(v_a_101_, 2);
lean_inc_ref(v_proof_105_);
lean_dec(v_a_101_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 0, v_proof_105_);
v___x_107_ = v___x_103_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v_proof_105_);
v___x_107_ = v_reuseFailAlloc_108_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
return v___x_107_;
}
}
}
else
{
lean_object* v_a_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_117_; 
v_a_110_ = lean_ctor_get(v___x_100_, 0);
v_isSharedCheck_117_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_117_ == 0)
{
v___x_112_ = v___x_100_;
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_a_110_);
lean_dec(v___x_100_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_115_; 
if (v_isShared_113_ == 0)
{
v___x_115_ = v___x_112_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_a_110_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
}
}
else
{
lean_object* v_a_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_125_; 
v_a_118_ = lean_ctor_get(v___x_98_, 0);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_125_ == 0)
{
v___x_120_ = v___x_98_;
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_a_118_);
lean_dec(v___x_98_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_123_; 
if (v_isShared_121_ == 0)
{
v___x_123_ = v___x_120_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_a_118_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
return v___x_123_;
}
}
}
}
else
{
lean_object* v___x_126_; 
v___x_126_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_83_, v_a_84_, v_a_92_);
if (lean_ptr_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v_zero_x3f_128_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_127_);
lean_dec_ref_known(v___x_126_, 1);
v_zero_x3f_128_ = lean_ctor_get(v_a_127_, 6);
lean_inc(v_zero_x3f_128_);
lean_dec(v_a_127_);
if (lean_obj_tag(v_zero_x3f_128_) == 1)
{
lean_object* v_val_129_; lean_object* v___x_130_; 
v_val_129_ = lean_ctor_get(v_zero_x3f_128_, 0);
lean_inc(v_val_129_);
lean_dec_ref_known(v_zero_x3f_128_, 1);
v___x_130_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_u_81_, v_val_129_, v_a_83_, v_a_84_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_ptr_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; lean_object* v___x_132_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc(v_a_131_);
lean_dec_ref_known(v___x_130_, 1);
v___x_132_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_81_, v_val_129_, v_a_131_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_ptr_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; lean_object* v___x_134_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
lean_dec_ref_known(v___x_132_, 1);
v___x_134_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_val_129_, v_v_82_, v_a_83_, v_a_84_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_ptr_tag(v___x_134_) == 0)
{
lean_object* v_a_135_; lean_object* v___x_136_; 
v_a_135_ = lean_ctor_get(v___x_134_, 0);
lean_inc(v_a_135_);
lean_dec_ref_known(v___x_134_, 1);
v___x_136_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_val_129_, v_v_82_, v_a_135_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
lean_dec(v_val_129_);
if (lean_ptr_tag(v___x_136_) == 0)
{
lean_object* v_a_137_; lean_object* v___x_138_; 
v_a_137_ = lean_ctor_get(v___x_136_, 0);
lean_inc(v_a_137_);
lean_dec_ref_known(v___x_136_, 1);
v___x_138_ = l_Lean_Meta_Grind_Order_mkTrans(v_a_133_, v_a_137_, v_v_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_ptr_tag(v___x_138_) == 0)
{
lean_object* v_a_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_147_; 
v_a_139_ = lean_ctor_get(v___x_138_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_147_ == 0)
{
v___x_141_ = v___x_138_;
v_isShared_142_ = v_isSharedCheck_147_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_a_139_);
lean_dec(v___x_138_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_147_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v_proof_143_; lean_object* v___x_145_; 
v_proof_143_ = lean_ctor_get(v_a_139_, 2);
lean_inc_ref(v_proof_143_);
lean_dec(v_a_139_);
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 0, v_proof_143_);
v___x_145_ = v___x_141_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_proof_143_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
}
else
{
lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_155_; 
v_a_148_ = lean_ctor_get(v___x_138_, 0);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_155_ == 0)
{
v___x_150_ = v___x_138_;
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_dec(v___x_138_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
if (v_isShared_151_ == 0)
{
v___x_153_ = v___x_150_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_a_148_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
else
{
lean_object* v_a_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_163_; 
lean_dec(v_a_133_);
v_a_156_ = lean_ctor_get(v___x_136_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v___x_136_);
if (v_isSharedCheck_163_ == 0)
{
v___x_158_ = v___x_136_;
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_a_156_);
lean_dec(v___x_136_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_161_; 
if (v_isShared_159_ == 0)
{
v___x_161_ = v___x_158_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_a_156_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
}
else
{
lean_object* v_a_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_171_; 
lean_dec(v_a_133_);
lean_dec(v_val_129_);
v_a_164_ = lean_ctor_get(v___x_134_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_171_ == 0)
{
v___x_166_ = v___x_134_;
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_a_164_);
lean_dec(v___x_134_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_169_; 
if (v_isShared_167_ == 0)
{
v___x_169_ = v___x_166_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_a_164_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
}
else
{
lean_object* v_a_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_179_; 
lean_dec(v_val_129_);
v_a_172_ = lean_ctor_get(v___x_132_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v___x_132_);
if (v_isSharedCheck_179_ == 0)
{
v___x_174_ = v___x_132_;
v_isShared_175_ = v_isSharedCheck_179_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_a_172_);
lean_dec(v___x_132_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_179_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_177_; 
if (v_isShared_175_ == 0)
{
v___x_177_ = v___x_174_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_a_172_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
}
else
{
lean_object* v_a_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_187_; 
lean_dec(v_val_129_);
v_a_180_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_187_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_187_ == 0)
{
v___x_182_ = v___x_130_;
v_isShared_183_ = v_isSharedCheck_187_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_a_180_);
lean_dec(v___x_130_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_187_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_185_; 
if (v_isShared_183_ == 0)
{
v___x_185_ = v___x_182_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_a_180_);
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
lean_object* v___x_188_; lean_object* v___x_189_; 
lean_dec(v_zero_x3f_128_);
v___x_188_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__3);
v___x_189_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0(v___x_188_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
return v___x_189_;
}
}
else
{
lean_object* v_a_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_197_; 
v_a_190_ = lean_ctor_get(v___x_126_, 0);
v_isSharedCheck_197_ = !lean_is_exclusive(v___x_126_);
if (v_isSharedCheck_197_ == 0)
{
v___x_192_ = v___x_126_;
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_a_190_);
lean_dec(v___x_126_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_195_; 
if (v_isShared_193_ == 0)
{
v___x_195_ = v___x_192_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_a_190_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
}
}
else
{
lean_object* v_a_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_205_; 
v_a_198_ = lean_ctor_get(v___x_95_, 0);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_95_);
if (v_isSharedCheck_205_ == 0)
{
v___x_200_ = v___x_95_;
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_a_198_);
lean_dec(v___x_95_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_203_; 
if (v_isShared_201_ == 0)
{
v___x_203_ = v___x_200_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_a_198_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___boxed(lean_object* v_u_206_, lean_object* v_v_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_206_, v_v_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_);
lean_dec(v_a_218_);
lean_dec_ref(v_a_217_);
lean_dec(v_a_216_);
lean_dec_ref(v_a_215_);
lean_dec(v_a_214_);
lean_dec_ref(v_a_213_);
lean_dec(v_a_212_);
lean_dec_ref(v_a_211_);
lean_dec(v_a_210_);
lean_dec(v_a_209_);
lean_dec(v_a_208_);
lean_dec(v_v_207_);
lean_dec(v_u_206_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(lean_object* v_msgData_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_){
_start:
{
lean_object* v___x_227_; lean_object* v_env_228_; uint8_t v___x_229_; lean_object* v_env_230_; lean_object* v___x_231_; lean_object* v_toCold_232_; lean_object* v_mctx_233_; lean_object* v_lctx_234_; lean_object* v_options_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_227_ = lean_st_ref_get(v___y_225_);
v_env_228_ = lean_ctor_get(v___x_227_, 0);
lean_inc_ref(v_env_228_);
lean_dec(v___x_227_);
v___x_229_ = 0;
v_env_230_ = l_Lean_Environment_setRecordingDeps(v_env_228_, v___x_229_);
v___x_231_ = lean_st_ref_get(v___y_223_);
v_toCold_232_ = lean_ctor_get(v___y_224_, 0);
v_mctx_233_ = lean_ctor_get(v___x_231_, 0);
lean_inc_ref(v_mctx_233_);
lean_dec(v___x_231_);
v_lctx_234_ = lean_ctor_get(v___y_222_, 2);
v_options_235_ = lean_ctor_get(v_toCold_232_, 2);
lean_inc_ref(v_options_235_);
lean_inc_ref(v_lctx_234_);
v___x_236_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_236_, 0, v_env_230_);
lean_ctor_set(v___x_236_, 1, v_mctx_233_);
lean_ctor_set(v___x_236_, 2, v_lctx_234_);
lean_ctor_set(v___x_236_, 3, v_options_235_);
v___x_237_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v_msgData_221_);
v___x_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0___boxed(lean_object* v_msgData_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(v_msgData_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(lean_object* v_msg_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
lean_object* v_ref_252_; lean_object* v___x_253_; lean_object* v_a_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_262_; 
v_ref_252_ = lean_ctor_get(v___y_249_, 2);
v___x_253_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(v_msg_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
v_a_254_ = lean_ctor_get(v___x_253_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_253_);
if (v_isSharedCheck_262_ == 0)
{
v___x_256_ = v___x_253_;
v_isShared_257_ = v_isSharedCheck_262_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_a_254_);
lean_dec(v___x_253_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_262_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v___x_258_; lean_object* v___x_260_; 
lean_inc(v_ref_252_);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v_ref_252_);
lean_ctor_set(v___x_258_, 1, v_a_254_);
if (v_isShared_257_ == 0)
{
lean_ctor_set_tag(v___x_256_, 1);
lean_ctor_set(v___x_256_, 0, v___x_258_);
v___x_260_ = v___x_256_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_258_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg___boxed(lean_object* v_msg_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(v_msg_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_);
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
return v_res_269_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__0));
v___x_272_ = l_Lean_stringToMessageData(v___x_271_);
return v___x_272_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__2));
v___x_275_ = l_Lean_stringToMessageData(v___x_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(lean_object* v_u_276_, lean_object* v_v_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_u_276_, v_v_277_, v_a_278_, v_a_279_, v_a_287_);
if (lean_ptr_tag(v___x_290_) == 0)
{
lean_object* v_a_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_327_; 
v_a_291_ = lean_ctor_get(v___x_290_, 0);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_290_);
if (v_isSharedCheck_327_ == 0)
{
v___x_293_ = v___x_290_;
v_isShared_294_ = v_isSharedCheck_327_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_a_291_);
lean_dec(v___x_290_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_327_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
if (lean_obj_tag(v_a_291_) == 1)
{
lean_object* v_val_295_; lean_object* v___x_297_; 
v_val_295_ = lean_ctor_get(v_a_291_, 0);
lean_inc(v_val_295_);
lean_dec_ref_known(v_a_291_, 1);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 0, v_val_295_);
v___x_297_ = v___x_293_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_val_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
else
{
lean_object* v___x_299_; 
lean_del_object(v___x_293_);
lean_dec(v_a_291_);
v___x_299_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_276_, v_a_278_, v_a_279_, v_a_287_);
if (lean_ptr_tag(v___x_299_) == 0)
{
lean_object* v_a_300_; lean_object* v___x_301_; 
v_a_300_ = lean_ctor_get(v___x_299_, 0);
lean_inc(v_a_300_);
lean_dec_ref_known(v___x_299_, 1);
v___x_301_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_277_, v_a_278_, v_a_279_, v_a_287_);
if (lean_ptr_tag(v___x_301_) == 0)
{
lean_object* v_a_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v_a_302_ = lean_ctor_get(v___x_301_, 0);
lean_inc(v_a_302_);
lean_dec_ref_known(v___x_301_, 1);
v___x_303_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__1);
v___x_304_ = l_Lean_indentExpr(v_a_300_);
v___x_305_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_303_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3);
v___x_307_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_305_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
v___x_308_ = l_Lean_indentExpr(v_a_302_);
v___x_309_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_307_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
v___x_310_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(v___x_309_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
return v___x_310_;
}
else
{
lean_object* v_a_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_318_; 
lean_dec(v_a_300_);
v_a_311_ = lean_ctor_get(v___x_301_, 0);
v_isSharedCheck_318_ = !lean_is_exclusive(v___x_301_);
if (v_isSharedCheck_318_ == 0)
{
v___x_313_ = v___x_301_;
v_isShared_314_ = v_isSharedCheck_318_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_a_311_);
lean_dec(v___x_301_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_318_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v___x_316_; 
if (v_isShared_314_ == 0)
{
v___x_316_ = v___x_313_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_a_311_);
v___x_316_ = v_reuseFailAlloc_317_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
return v___x_316_;
}
}
}
}
else
{
lean_object* v_a_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_326_; 
v_a_319_ = lean_ctor_get(v___x_299_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v___x_299_);
if (v_isSharedCheck_326_ == 0)
{
v___x_321_ = v___x_299_;
v_isShared_322_ = v_isSharedCheck_326_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_a_319_);
lean_dec(v___x_299_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_326_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_324_; 
if (v_isShared_322_ == 0)
{
v___x_324_ = v___x_321_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_a_319_);
v___x_324_ = v_reuseFailAlloc_325_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
return v___x_324_;
}
}
}
}
}
}
else
{
lean_object* v_a_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_335_; 
v_a_328_ = lean_ctor_get(v___x_290_, 0);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_290_);
if (v_isSharedCheck_335_ == 0)
{
v___x_330_ = v___x_290_;
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_a_328_);
lean_dec(v___x_290_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
if (v_isShared_331_ == 0)
{
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_a_328_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___boxed(lean_object* v_u_336_, lean_object* v_v_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_336_, v_v_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
lean_dec(v_a_348_);
lean_dec_ref(v_a_347_);
lean_dec(v_a_346_);
lean_dec_ref(v_a_345_);
lean_dec(v_a_344_);
lean_dec_ref(v_a_343_);
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec(v_a_340_);
lean_dec(v_a_339_);
lean_dec(v_a_338_);
lean_dec(v_v_337_);
lean_dec(v_u_336_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0(lean_object* v_00_u03b1_351_, lean_object* v_msg_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___redArg(v_msg_352_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0___boxed(lean_object* v_00_u03b1_366_, lean_object* v_msg_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0(v_00_u03b1_366_, v_msg_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
lean_dec(v___y_370_);
lean_dec(v___y_369_);
lean_dec(v___y_368_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(lean_object* v_u_381_, lean_object* v_v_382_, lean_object* v_kuv_383_, lean_object* v_huv_384_, lean_object* v_kvu_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_382_, v_u_381_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_);
if (lean_ptr_tag(v___x_398_) == 0)
{
lean_object* v_a_399_; lean_object* v___x_400_; 
v_a_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v___x_398_, 1);
v___x_400_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_381_, v_a_386_, v_a_387_, v_a_395_);
if (lean_ptr_tag(v___x_400_) == 0)
{
lean_object* v_a_401_; lean_object* v___x_402_; 
v_a_401_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_a_401_);
lean_dec_ref_known(v___x_400_, 1);
v___x_402_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_382_, v_a_386_, v_a_387_, v_a_395_);
if (lean_ptr_tag(v___x_402_) == 0)
{
lean_object* v_a_403_; lean_object* v___x_404_; 
v_a_403_ = lean_ctor_get(v___x_402_, 0);
lean_inc(v_a_403_);
lean_dec_ref_known(v___x_402_, 1);
v___x_404_ = l_Lean_Meta_Grind_Order_mkUnsatProof(v_a_401_, v_a_403_, v_kuv_383_, v_huv_384_, v_kvu_385_, v_a_399_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_);
if (lean_ptr_tag(v___x_404_) == 0)
{
lean_object* v_a_405_; lean_object* v___x_406_; 
v_a_405_ = lean_ctor_get(v___x_404_, 0);
lean_inc(v_a_405_);
lean_dec_ref_known(v___x_404_, 1);
v___x_406_ = l_Lean_Meta_Grind_closeGoal(v_a_405_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_);
return v___x_406_;
}
else
{
lean_object* v_a_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_414_; 
v_a_407_ = lean_ctor_get(v___x_404_, 0);
v_isSharedCheck_414_ = !lean_is_exclusive(v___x_404_);
if (v_isSharedCheck_414_ == 0)
{
v___x_409_ = v___x_404_;
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_a_407_);
lean_dec(v___x_404_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_412_; 
if (v_isShared_410_ == 0)
{
v___x_412_ = v___x_409_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_a_407_);
v___x_412_ = v_reuseFailAlloc_413_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
return v___x_412_;
}
}
}
}
else
{
lean_object* v_a_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_422_; 
lean_dec(v_a_401_);
lean_dec(v_a_399_);
lean_dec_ref(v_huv_384_);
v_a_415_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_422_ == 0)
{
v___x_417_ = v___x_402_;
v_isShared_418_ = v_isSharedCheck_422_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_a_415_);
lean_dec(v___x_402_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_422_;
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
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v_a_415_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
return v___x_420_;
}
}
}
}
else
{
lean_object* v_a_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_430_; 
lean_dec(v_a_399_);
lean_dec_ref(v_huv_384_);
v_a_423_ = lean_ctor_get(v___x_400_, 0);
v_isSharedCheck_430_ = !lean_is_exclusive(v___x_400_);
if (v_isSharedCheck_430_ == 0)
{
v___x_425_ = v___x_400_;
v_isShared_426_ = v_isSharedCheck_430_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_a_423_);
lean_dec(v___x_400_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_430_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_428_; 
if (v_isShared_426_ == 0)
{
v___x_428_ = v___x_425_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v_a_423_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
else
{
lean_object* v_a_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_438_; 
lean_dec_ref(v_huv_384_);
v_a_431_ = lean_ctor_get(v___x_398_, 0);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_398_);
if (v_isSharedCheck_438_ == 0)
{
v___x_433_ = v___x_398_;
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_a_431_);
lean_dec(v___x_398_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_436_; 
if (v_isShared_434_ == 0)
{
v___x_436_ = v___x_433_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_a_431_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat___boxed(lean_object** _args){
lean_object* v_u_439_ = _args[0];
lean_object* v_v_440_ = _args[1];
lean_object* v_kuv_441_ = _args[2];
lean_object* v_huv_442_ = _args[3];
lean_object* v_kvu_443_ = _args[4];
lean_object* v_a_444_ = _args[5];
lean_object* v_a_445_ = _args[6];
lean_object* v_a_446_ = _args[7];
lean_object* v_a_447_ = _args[8];
lean_object* v_a_448_ = _args[9];
lean_object* v_a_449_ = _args[10];
lean_object* v_a_450_ = _args[11];
lean_object* v_a_451_ = _args[12];
lean_object* v_a_452_ = _args[13];
lean_object* v_a_453_ = _args[14];
lean_object* v_a_454_ = _args[15];
lean_object* v_a_455_ = _args[16];
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(v_u_439_, v_v_440_, v_kuv_441_, v_huv_442_, v_kvu_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, v_a_451_, v_a_452_, v_a_453_, v_a_454_);
lean_dec(v_a_454_);
lean_dec_ref(v_a_453_);
lean_dec(v_a_452_);
lean_dec_ref(v_a_451_);
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
lean_dec(v_a_446_);
lean_dec(v_a_445_);
lean_dec(v_a_444_);
lean_dec_ref(v_kvu_443_);
lean_dec_ref(v_kuv_441_);
lean_dec(v_v_440_);
lean_dec(v_u_439_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_457_, lean_object* v_x_458_, lean_object* v_x_459_, lean_object* v_x_460_){
_start:
{
lean_object* v_ks_461_; lean_object* v_vs_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_486_; 
v_ks_461_ = lean_ctor_get(v_x_457_, 0);
v_vs_462_ = lean_ctor_get(v_x_457_, 1);
v_isSharedCheck_486_ = !lean_is_exclusive(v_x_457_);
if (v_isSharedCheck_486_ == 0)
{
v___x_464_ = v_x_457_;
v_isShared_465_ = v_isSharedCheck_486_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_vs_462_);
lean_inc(v_ks_461_);
lean_dec(v_x_457_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_486_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_466_ = lean_array_get_size(v_ks_461_);
v___x_467_ = lean_nat_dec_lt(v_x_458_, v___x_466_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_471_; 
lean_dec(v_x_458_);
v___x_468_ = lean_array_push(v_ks_461_, v_x_459_);
v___x_469_ = lean_array_push(v_vs_462_, v_x_460_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v___x_469_);
lean_ctor_set(v___x_464_, 0, v___x_468_);
v___x_471_ = v___x_464_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v___x_468_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v___x_469_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
else
{
lean_object* v_k_x27_473_; uint8_t v___x_474_; 
v_k_x27_473_ = lean_array_fget_borrowed(v_ks_461_, v_x_458_);
v___x_474_ = lean_nat_dec_eq(v_x_459_, v_k_x27_473_);
if (v___x_474_ == 0)
{
lean_object* v___x_476_; 
if (v_isShared_465_ == 0)
{
v___x_476_ = v___x_464_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_ks_461_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v_vs_462_);
v___x_476_ = v_reuseFailAlloc_480_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = lean_unsigned_to_nat(1u);
v___x_478_ = lean_nat_add(v_x_458_, v___x_477_);
lean_dec(v_x_458_);
v_x_457_ = v___x_476_;
v_x_458_ = v___x_478_;
goto _start;
}
}
else
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_484_; 
v___x_481_ = lean_array_fset(v_ks_461_, v_x_458_, v_x_459_);
v___x_482_ = lean_array_fset(v_vs_462_, v_x_458_, v_x_460_);
lean_dec(v_x_458_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v___x_482_);
lean_ctor_set(v___x_464_, 0, v___x_481_);
v___x_484_ = v___x_464_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v___x_481_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v___x_482_);
v___x_484_ = v_reuseFailAlloc_485_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
return v___x_484_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(lean_object* v_n_487_, lean_object* v_k_488_, lean_object* v_v_489_){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = lean_unsigned_to_nat(0u);
v___x_491_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(v_n_487_, v___x_490_, v_k_488_, v_v_489_);
return v___x_491_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(lean_object* v_x_493_, size_t v_x_494_, size_t v_x_495_, lean_object* v_x_496_, lean_object* v_x_497_){
_start:
{
if (lean_ptr_tag(v_x_493_) == 0)
{
lean_object* v_es_498_; size_t v___x_499_; size_t v___x_500_; lean_object* v_j_501_; lean_object* v___x_502_; uint8_t v___x_503_; 
v_es_498_ = lean_ctor_get(v_x_493_, 0);
v___x_499_ = ((size_t)31ULL);
v___x_500_ = lean_usize_land(v_x_494_, v___x_499_);
v_j_501_ = lean_usize_to_nat(v___x_500_);
v___x_502_ = lean_array_get_size(v_es_498_);
v___x_503_ = lean_nat_dec_lt(v_j_501_, v___x_502_);
if (v___x_503_ == 0)
{
lean_dec(v_j_501_);
lean_dec(v_x_497_);
lean_dec(v_x_496_);
return v_x_493_;
}
else
{
lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_543_; 
lean_inc_ref(v_es_498_);
v_isSharedCheck_543_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_543_ == 0)
{
lean_object* v_unused_544_; 
v_unused_544_ = lean_ctor_get(v_x_493_, 0);
lean_dec(v_unused_544_);
v___x_505_ = v_x_493_;
v_isShared_506_ = v_isSharedCheck_543_;
goto v_resetjp_504_;
}
else
{
lean_dec(v_x_493_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_543_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
lean_object* v_xs_507_; lean_object* v_v_508_; lean_object* v___x_509_; lean_object* v_xs_x27_510_; lean_object* v___y_512_; 
v_xs_507_ = lean_ensure_exclusive_array(v_es_498_);
v_v_508_ = lean_array_fget_borrowed(v_xs_507_, v_j_501_);
v___x_509_ = lean_box(0);
v_xs_x27_510_ = lean_array_fset_exclusive_no_dec(v_xs_507_, v_j_501_, v___x_509_);
switch(lean_obj_tag(v_v_508_))
{
case 0:
{
lean_object* v_key_517_; lean_object* v_val_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_528_; 
v_key_517_ = lean_ctor_get(v_v_508_, 0);
v_val_518_ = lean_ctor_get(v_v_508_, 1);
v_isSharedCheck_528_ = !lean_is_exclusive(v_v_508_);
if (v_isSharedCheck_528_ == 0)
{
v___x_520_ = v_v_508_;
v_isShared_521_ = v_isSharedCheck_528_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_val_518_);
lean_inc(v_key_517_);
lean_dec(v_v_508_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_528_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
uint8_t v___x_522_; 
v___x_522_ = lean_nat_dec_eq(v_x_496_, v_key_517_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; lean_object* v___x_524_; 
lean_del_object(v___x_520_);
v___x_523_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_517_, v_val_518_, v_x_496_, v_x_497_);
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
v___y_512_ = v___x_524_;
goto v___jp_511_;
}
else
{
lean_object* v___x_526_; 
lean_dec(v_val_518_);
lean_dec(v_key_517_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 1, v_x_497_);
lean_ctor_set(v___x_520_, 0, v_x_496_);
v___x_526_ = v___x_520_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_x_496_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_x_497_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
v___y_512_ = v___x_526_;
goto v___jp_511_;
}
}
}
}
case 1:
{
lean_object* v_node_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_541_; 
v_node_529_ = lean_ctor_get(v_v_508_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v_v_508_);
if (v_isSharedCheck_541_ == 0)
{
v___x_531_ = v_v_508_;
v_isShared_532_ = v_isSharedCheck_541_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_node_529_);
lean_dec(v_v_508_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_541_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
size_t v___x_533_; size_t v___x_534_; size_t v___x_535_; size_t v___x_536_; lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_533_ = ((size_t)5ULL);
v___x_534_ = lean_usize_shift_right(v_x_494_, v___x_533_);
v___x_535_ = ((size_t)1ULL);
v___x_536_ = lean_usize_add(v_x_495_, v___x_535_);
v___x_537_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_node_529_, v___x_534_, v___x_536_, v_x_496_, v_x_497_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 0, v___x_537_);
v___x_539_ = v___x_531_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_537_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
v___y_512_ = v___x_539_;
goto v___jp_511_;
}
}
}
case 2:
{
lean_object* v___x_542_; 
v___x_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_542_, 0, v_x_496_);
lean_ctor_set(v___x_542_, 1, v_x_497_);
v___y_512_ = v___x_542_;
goto v___jp_511_;
}
default: LEAN_UNREACHABLE();
}
v___jp_511_:
{
lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_513_ = lean_array_fset(v_xs_x27_510_, v_j_501_, v___y_512_);
lean_dec(v_j_501_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v___x_513_);
v___x_515_ = v___x_505_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_513_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
}
}
else
{
lean_object* v_ks_545_; lean_object* v_vs_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_564_; 
v_ks_545_ = lean_ctor_get(v_x_493_, 0);
v_vs_546_ = lean_ctor_get(v_x_493_, 1);
v_isSharedCheck_564_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_564_ == 0)
{
v___x_548_ = v_x_493_;
v_isShared_549_ = v_isSharedCheck_564_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_vs_546_);
lean_inc(v_ks_545_);
lean_dec(v_x_493_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_564_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_551_; 
if (v_isShared_549_ == 0)
{
v___x_551_ = v___x_548_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v_ks_545_);
lean_ctor_set(v_reuseFailAlloc_563_, 1, v_vs_546_);
v___x_551_ = v_reuseFailAlloc_563_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
lean_object* v_newNode_552_; size_t v___x_553_; uint8_t v___x_554_; 
v_newNode_552_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(v___x_551_, v_x_496_, v_x_497_);
v___x_553_ = ((size_t)7ULL);
v___x_554_ = lean_usize_dec_le(v___x_553_, v_x_495_);
if (v___x_554_ == 0)
{
lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_555_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_552_);
v___x_556_ = lean_unsigned_to_nat(4u);
v___x_557_ = lean_nat_dec_lt(v___x_555_, v___x_556_);
lean_dec(v___x_555_);
if (v___x_557_ == 0)
{
lean_object* v_ks_558_; lean_object* v_vs_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v_ks_558_ = lean_ctor_get(v_newNode_552_, 0);
lean_inc_ref(v_ks_558_);
v_vs_559_ = lean_ctor_get(v_newNode_552_, 1);
lean_inc_ref(v_vs_559_);
lean_dec_ref(v_newNode_552_);
v___x_560_ = lean_unsigned_to_nat(0u);
v___x_561_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0);
v___x_562_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_x_495_, v_ks_558_, v_vs_559_, v___x_560_, v___x_561_);
lean_dec_ref(v_vs_559_);
lean_dec_ref(v_ks_558_);
return v___x_562_;
}
else
{
return v_newNode_552_;
}
}
else
{
return v_newNode_552_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(size_t v_depth_565_, lean_object* v_keys_566_, lean_object* v_vals_567_, lean_object* v_i_568_, lean_object* v_entries_569_){
_start:
{
lean_object* v___x_570_; uint8_t v___x_571_; 
v___x_570_ = lean_array_get_size(v_keys_566_);
v___x_571_ = lean_nat_dec_lt(v_i_568_, v___x_570_);
if (v___x_571_ == 0)
{
lean_dec(v_i_568_);
return v_entries_569_;
}
else
{
lean_object* v_k_572_; lean_object* v_v_573_; uint64_t v___x_574_; size_t v_h_575_; size_t v___x_576_; lean_object* v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v___x_580_; size_t v_h_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v_k_572_ = lean_array_fget_borrowed(v_keys_566_, v_i_568_);
v_v_573_ = lean_array_fget_borrowed(v_vals_567_, v_i_568_);
v___x_574_ = lean_uint64_of_nat(v_k_572_);
v_h_575_ = lean_uint64_to_usize(v___x_574_);
v___x_576_ = ((size_t)5ULL);
v___x_577_ = lean_unsigned_to_nat(1u);
v___x_578_ = ((size_t)1ULL);
v___x_579_ = lean_usize_sub(v_depth_565_, v___x_578_);
v___x_580_ = lean_usize_mul(v___x_576_, v___x_579_);
v_h_581_ = lean_usize_shift_right(v_h_575_, v___x_580_);
v___x_582_ = lean_nat_add(v_i_568_, v___x_577_);
lean_dec(v_i_568_);
lean_inc(v_v_573_);
lean_inc(v_k_572_);
v___x_583_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_entries_569_, v_h_581_, v_depth_565_, v_k_572_, v_v_573_);
v_i_568_ = v___x_582_;
v_entries_569_ = v___x_583_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_585_, lean_object* v_keys_586_, lean_object* v_vals_587_, lean_object* v_i_588_, lean_object* v_entries_589_){
_start:
{
size_t v_depth_boxed_590_; lean_object* v_res_591_; 
v_depth_boxed_590_ = lean_unbox_usize(v_depth_585_);
lean_dec(v_depth_585_);
v_res_591_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_depth_boxed_590_, v_keys_586_, v_vals_587_, v_i_588_, v_entries_589_);
lean_dec_ref(v_vals_587_);
lean_dec_ref(v_keys_586_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___boxed(lean_object* v_x_592_, lean_object* v_x_593_, lean_object* v_x_594_, lean_object* v_x_595_, lean_object* v_x_596_){
_start:
{
size_t v_x_525__boxed_597_; size_t v_x_526__boxed_598_; lean_object* v_res_599_; 
v_x_525__boxed_597_ = lean_unbox_usize(v_x_593_);
lean_dec(v_x_593_);
v_x_526__boxed_598_ = lean_unbox_usize(v_x_594_);
lean_dec(v_x_594_);
v_res_599_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_592_, v_x_525__boxed_597_, v_x_526__boxed_598_, v_x_595_, v_x_596_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(lean_object* v_x_600_, lean_object* v_x_601_, lean_object* v_x_602_){
_start:
{
uint64_t v___x_603_; size_t v___x_604_; size_t v___x_605_; lean_object* v___x_606_; 
v___x_603_ = lean_uint64_of_nat(v_x_601_);
v___x_604_ = lean_uint64_to_usize(v___x_603_);
v___x_605_ = ((size_t)1ULL);
v___x_606_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_600_, v___x_604_, v___x_605_, v_x_601_, v_x_602_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(lean_object* v_u_607_, lean_object* v_k_608_, lean_object* v_x_609_, size_t v_x_610_, size_t v_x_611_){
_start:
{
if (lean_ptr_tag(v_x_609_) == 0)
{
lean_object* v_cs_612_; size_t v_j_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v_cs_612_ = lean_ctor_get(v_x_609_, 0);
v_j_613_ = lean_usize_shift_right(v_x_610_, v_x_611_);
v___x_614_ = lean_usize_to_nat(v_j_613_);
v___x_615_ = lean_array_get_size(v_cs_612_);
v___x_616_ = lean_nat_dec_lt(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_dec(v___x_614_);
lean_dec_ref(v_k_608_);
lean_dec(v_u_607_);
return v_x_609_;
}
else
{
lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_635_; 
lean_inc_ref(v_cs_612_);
v_isSharedCheck_635_ = !lean_is_exclusive(v_x_609_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; 
v_unused_636_ = lean_ctor_get(v_x_609_, 0);
lean_dec(v_unused_636_);
v___x_618_ = v_x_609_;
v_isShared_619_ = v_isSharedCheck_635_;
goto v_resetjp_617_;
}
else
{
lean_dec(v_x_609_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_635_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
size_t v___x_620_; size_t v___x_621_; size_t v___x_622_; size_t v_i_623_; size_t v___x_624_; size_t v_shift_625_; lean_object* v_xs_626_; lean_object* v_v_627_; lean_object* v___x_628_; lean_object* v_xs_x27_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_633_; 
v___x_620_ = ((size_t)1ULL);
v___x_621_ = lean_usize_shift_left(v___x_620_, v_x_611_);
v___x_622_ = lean_usize_sub(v___x_621_, v___x_620_);
v_i_623_ = lean_usize_land(v_x_610_, v___x_622_);
v___x_624_ = ((size_t)5ULL);
v_shift_625_ = lean_usize_sub(v_x_611_, v___x_624_);
v_xs_626_ = lean_ensure_exclusive_array(v_cs_612_);
v_v_627_ = lean_array_fget_borrowed(v_xs_626_, v___x_614_);
v___x_628_ = lean_box(0);
v_xs_x27_629_ = lean_array_fset_exclusive_no_dec(v_xs_626_, v___x_614_, v___x_628_);
v___x_630_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_607_, v_k_608_, v_v_627_, v_i_623_, v_shift_625_);
v___x_631_ = lean_array_fset(v_xs_x27_629_, v___x_614_, v___x_630_);
lean_dec(v___x_614_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 0, v___x_631_);
v___x_633_ = v___x_618_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_631_);
v___x_633_ = v_reuseFailAlloc_634_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
return v___x_633_;
}
}
}
}
else
{
lean_object* v_vs_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; 
v_vs_637_ = lean_ctor_get(v_x_609_, 0);
v___x_638_ = lean_usize_to_nat(v_x_610_);
v___x_639_ = lean_array_get_size(v_vs_637_);
v___x_640_ = lean_nat_dec_lt(v___x_638_, v___x_639_);
if (v___x_640_ == 0)
{
lean_dec(v___x_638_);
lean_dec_ref(v_k_608_);
lean_dec(v_u_607_);
return v_x_609_;
}
else
{
lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_653_; 
lean_inc_ref(v_vs_637_);
v_isSharedCheck_653_ = !lean_is_exclusive(v_x_609_);
if (v_isSharedCheck_653_ == 0)
{
lean_object* v_unused_654_; 
v_unused_654_ = lean_ctor_get(v_x_609_, 0);
lean_dec(v_unused_654_);
v___x_642_ = v_x_609_;
v_isShared_643_ = v_isSharedCheck_653_;
goto v_resetjp_641_;
}
else
{
lean_dec(v_x_609_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_653_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v_xs_644_; lean_object* v_v_645_; lean_object* v___x_646_; lean_object* v_xs_x27_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_651_; 
v_xs_644_ = lean_ensure_exclusive_array(v_vs_637_);
v_v_645_ = lean_array_fget_borrowed(v_xs_644_, v___x_638_);
v___x_646_ = lean_box(0);
v_xs_x27_647_ = lean_array_fset_exclusive_no_dec(v_xs_644_, v___x_638_, v___x_646_);
v___x_648_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_645_, v_u_607_, v_k_608_);
v___x_649_ = lean_array_fset(v_xs_x27_647_, v___x_638_, v___x_648_);
lean_dec(v___x_638_);
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 0, v___x_649_);
v___x_651_ = v___x_642_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2___boxed(lean_object* v_u_655_, lean_object* v_k_656_, lean_object* v_x_657_, lean_object* v_x_658_, lean_object* v_x_659_){
_start:
{
size_t v_x_693__boxed_660_; size_t v_x_694__boxed_661_; lean_object* v_res_662_; 
v_x_693__boxed_660_ = lean_unbox_usize(v_x_658_);
lean_dec(v_x_658_);
v_x_694__boxed_661_ = lean_unbox_usize(v_x_659_);
lean_dec(v_x_659_);
v_res_662_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_655_, v_k_656_, v_x_657_, v_x_693__boxed_660_, v_x_694__boxed_661_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(lean_object* v_u_663_, lean_object* v_k_664_, lean_object* v_t_665_, lean_object* v_i_666_){
_start:
{
lean_object* v_root_667_; lean_object* v_tail_668_; lean_object* v_size_669_; size_t v_shift_670_; lean_object* v_tailOff_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_696_; 
v_root_667_ = lean_ctor_get(v_t_665_, 0);
v_tail_668_ = lean_ctor_get(v_t_665_, 1);
v_size_669_ = lean_ctor_get(v_t_665_, 2);
v_shift_670_ = lean_ctor_get_usize(v_t_665_, 4);
v_tailOff_671_ = lean_ctor_get(v_t_665_, 3);
v_isSharedCheck_696_ = !lean_is_exclusive(v_t_665_);
if (v_isSharedCheck_696_ == 0)
{
v___x_673_ = v_t_665_;
v_isShared_674_ = v_isSharedCheck_696_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_tailOff_671_);
lean_inc(v_size_669_);
lean_inc(v_tail_668_);
lean_inc(v_root_667_);
lean_dec(v_t_665_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_696_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
uint8_t v___x_675_; 
v___x_675_ = lean_nat_dec_le(v_tailOff_671_, v_i_666_);
if (v___x_675_ == 0)
{
size_t v___x_676_; lean_object* v___x_677_; lean_object* v___x_679_; 
v___x_676_ = lean_usize_of_nat(v_i_666_);
v___x_677_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_663_, v_k_664_, v_root_667_, v___x_676_, v_shift_670_);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 0, v___x_677_);
v___x_679_ = v___x_673_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_677_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_tail_668_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v_size_669_);
lean_ctor_set(v_reuseFailAlloc_680_, 3, v_tailOff_671_);
lean_ctor_set_usize(v_reuseFailAlloc_680_, 4, v_shift_670_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
else
{
lean_object* v___x_681_; lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_681_ = lean_nat_sub(v_i_666_, v_tailOff_671_);
v___x_682_ = lean_array_get_size(v_tail_668_);
v___x_683_ = lean_nat_dec_lt(v___x_681_, v___x_682_);
if (v___x_683_ == 0)
{
lean_object* v___x_685_; 
lean_dec(v___x_681_);
lean_dec_ref(v_k_664_);
lean_dec(v_u_663_);
if (v_isShared_674_ == 0)
{
v___x_685_ = v___x_673_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v_root_667_);
lean_ctor_set(v_reuseFailAlloc_686_, 1, v_tail_668_);
lean_ctor_set(v_reuseFailAlloc_686_, 2, v_size_669_);
lean_ctor_set(v_reuseFailAlloc_686_, 3, v_tailOff_671_);
lean_ctor_set_usize(v_reuseFailAlloc_686_, 4, v_shift_670_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
else
{
lean_object* v_xs_687_; lean_object* v_v_688_; lean_object* v___x_689_; lean_object* v_xs_x27_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_694_; 
v_xs_687_ = lean_ensure_exclusive_array(v_tail_668_);
v_v_688_ = lean_array_fget_borrowed(v_xs_687_, v___x_681_);
v___x_689_ = lean_box(0);
v_xs_x27_690_ = lean_array_fset_exclusive_no_dec(v_xs_687_, v___x_681_, v___x_689_);
v___x_691_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_688_, v_u_663_, v_k_664_);
v___x_692_ = lean_array_fset(v_xs_x27_690_, v___x_681_, v___x_691_);
lean_dec(v___x_681_);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 1, v___x_692_);
v___x_694_ = v___x_673_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_root_667_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_695_, 2, v_size_669_);
lean_ctor_set(v_reuseFailAlloc_695_, 3, v_tailOff_671_);
lean_ctor_set_usize(v_reuseFailAlloc_695_, 4, v_shift_670_);
v___x_694_ = v_reuseFailAlloc_695_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
return v___x_694_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1___boxed(lean_object* v_u_697_, lean_object* v_k_698_, lean_object* v_t_699_, lean_object* v_i_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_u_697_, v_k_698_, v_t_699_, v_i_700_);
lean_dec(v_i_700_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___lam__0(lean_object* v_u_702_, lean_object* v_k_703_, lean_object* v_v_704_, lean_object* v_s_705_){
_start:
{
lean_object* v_id_706_; lean_object* v_nodes_707_; lean_object* v_nodeMap_708_; lean_object* v_cnstrs_709_; lean_object* v_cnstrsOf_710_; lean_object* v_cnstrPeers_711_; lean_object* v_zero_x3f_712_; lean_object* v_fixed_713_; lean_object* v_sources_714_; lean_object* v_targets_715_; lean_object* v_proofs_716_; lean_object* v_propagate_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_726_; 
v_id_706_ = lean_ctor_get(v_s_705_, 0);
v_nodes_707_ = lean_ctor_get(v_s_705_, 1);
v_nodeMap_708_ = lean_ctor_get(v_s_705_, 2);
v_cnstrs_709_ = lean_ctor_get(v_s_705_, 3);
v_cnstrsOf_710_ = lean_ctor_get(v_s_705_, 4);
v_cnstrPeers_711_ = lean_ctor_get(v_s_705_, 5);
v_zero_x3f_712_ = lean_ctor_get(v_s_705_, 6);
v_fixed_713_ = lean_ctor_get(v_s_705_, 7);
v_sources_714_ = lean_ctor_get(v_s_705_, 8);
v_targets_715_ = lean_ctor_get(v_s_705_, 9);
v_proofs_716_ = lean_ctor_get(v_s_705_, 10);
v_propagate_717_ = lean_ctor_get(v_s_705_, 11);
v_isSharedCheck_726_ = !lean_is_exclusive(v_s_705_);
if (v_isSharedCheck_726_ == 0)
{
v___x_719_ = v_s_705_;
v_isShared_720_ = v_isSharedCheck_726_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_propagate_717_);
lean_inc(v_proofs_716_);
lean_inc(v_targets_715_);
lean_inc(v_sources_714_);
lean_inc(v_fixed_713_);
lean_inc(v_zero_x3f_712_);
lean_inc(v_cnstrPeers_711_);
lean_inc(v_cnstrsOf_710_);
lean_inc(v_cnstrs_709_);
lean_inc(v_nodeMap_708_);
lean_inc(v_nodes_707_);
lean_inc(v_id_706_);
lean_dec(v_s_705_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_726_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_724_; 
lean_inc_ref(v_k_703_);
lean_inc(v_u_702_);
v___x_721_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_u_702_, v_k_703_, v_sources_714_, v_v_704_);
v___x_722_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_v_704_, v_k_703_, v_targets_715_, v_u_702_);
lean_dec(v_u_702_);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 9, v___x_722_);
lean_ctor_set(v___x_719_, 8, v___x_721_);
v___x_724_ = v___x_719_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v_id_706_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v_nodes_707_);
lean_ctor_set(v_reuseFailAlloc_725_, 2, v_nodeMap_708_);
lean_ctor_set(v_reuseFailAlloc_725_, 3, v_cnstrs_709_);
lean_ctor_set(v_reuseFailAlloc_725_, 4, v_cnstrsOf_710_);
lean_ctor_set(v_reuseFailAlloc_725_, 5, v_cnstrPeers_711_);
lean_ctor_set(v_reuseFailAlloc_725_, 6, v_zero_x3f_712_);
lean_ctor_set(v_reuseFailAlloc_725_, 7, v_fixed_713_);
lean_ctor_set(v_reuseFailAlloc_725_, 8, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_725_, 9, v___x_722_);
lean_ctor_set(v_reuseFailAlloc_725_, 10, v_proofs_716_);
lean_ctor_set(v_reuseFailAlloc_725_, 11, v_propagate_717_);
v___x_724_ = v_reuseFailAlloc_725_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
return v___x_724_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(lean_object* v_u_727_, lean_object* v_v_728_, lean_object* v_k_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v___f_733_; lean_object* v___x_734_; 
v___f_733_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___lam__0), 4, 3);
lean_closure_set(v___f_733_, 0, v_u_727_);
lean_closure_set(v___f_733_, 1, v_k_729_);
lean_closure_set(v___f_733_, 2, v_v_728_);
v___x_734_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_733_, v_a_730_, v_a_731_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___boxed(lean_object* v_u_735_, lean_object* v_v_736_, lean_object* v_k_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_735_, v_v_736_, v_k_737_, v_a_738_, v_a_739_);
lean_dec(v_a_739_);
lean_dec(v_a_738_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(lean_object* v_u_742_, lean_object* v_v_743_, lean_object* v_k_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_742_, v_v_743_, v_k_744_, v_a_745_, v_a_746_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___boxed(lean_object* v_u_758_, lean_object* v_v_759_, lean_object* v_k_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(v_u_758_, v_v_759_, v_k_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
lean_dec(v_a_771_);
lean_dec_ref(v_a_770_);
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec(v_a_762_);
lean_dec(v_a_761_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0(lean_object* v_00_u03b2_774_, lean_object* v_x_775_, lean_object* v_x_776_, lean_object* v_x_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_x_775_, v_x_776_, v_x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0(lean_object* v_00_u03b2_779_, lean_object* v_x_780_, size_t v_x_781_, size_t v_x_782_, lean_object* v_x_783_, lean_object* v_x_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_780_, v_x_781_, v_x_782_, v_x_783_, v_x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___boxed(lean_object* v_00_u03b2_786_, lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_, lean_object* v_x_790_, lean_object* v_x_791_){
_start:
{
size_t v_x_858__boxed_792_; size_t v_x_859__boxed_793_; lean_object* v_res_794_; 
v_x_858__boxed_792_ = lean_unbox_usize(v_x_788_);
lean_dec(v_x_788_);
v_x_859__boxed_793_ = lean_unbox_usize(v_x_789_);
lean_dec(v_x_789_);
v_res_794_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0(v_00_u03b2_786_, v_x_787_, v_x_858__boxed_792_, v_x_859__boxed_793_, v_x_790_, v_x_791_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_795_, lean_object* v_n_796_, lean_object* v_k_797_, lean_object* v_v_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(v_n_796_, v_k_797_, v_v_798_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_800_, size_t v_depth_801_, lean_object* v_keys_802_, lean_object* v_vals_803_, lean_object* v_heq_804_, lean_object* v_i_805_, lean_object* v_entries_806_){
_start:
{
lean_object* v___x_807_; 
v___x_807_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_depth_801_, v_keys_802_, v_vals_803_, v_i_805_, v_entries_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_808_, lean_object* v_depth_809_, lean_object* v_keys_810_, lean_object* v_vals_811_, lean_object* v_heq_812_, lean_object* v_i_813_, lean_object* v_entries_814_){
_start:
{
size_t v_depth_boxed_815_; lean_object* v_res_816_; 
v_depth_boxed_815_ = lean_unbox_usize(v_depth_809_);
lean_dec(v_depth_809_);
v_res_816_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2(v_00_u03b2_808_, v_depth_boxed_815_, v_keys_810_, v_vals_811_, v_heq_812_, v_i_813_, v_entries_814_);
lean_dec_ref(v_vals_811_);
lean_dec_ref(v_keys_810_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_817_, lean_object* v_x_818_, lean_object* v_x_819_, lean_object* v_x_820_, lean_object* v_x_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(v_x_818_, v_x_819_, v_x_820_, v_x_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(lean_object* v_v_823_, lean_object* v_p_824_, lean_object* v_x_825_, size_t v_x_826_, size_t v_x_827_){
_start:
{
if (lean_ptr_tag(v_x_825_) == 0)
{
lean_object* v_cs_828_; size_t v_j_829_; lean_object* v___x_830_; lean_object* v___x_831_; uint8_t v___x_832_; 
v_cs_828_ = lean_ctor_get(v_x_825_, 0);
v_j_829_ = lean_usize_shift_right(v_x_826_, v_x_827_);
v___x_830_ = lean_usize_to_nat(v_j_829_);
v___x_831_ = lean_array_get_size(v_cs_828_);
v___x_832_ = lean_nat_dec_lt(v___x_830_, v___x_831_);
if (v___x_832_ == 0)
{
lean_dec(v___x_830_);
lean_dec_ref(v_p_824_);
lean_dec(v_v_823_);
return v_x_825_;
}
else
{
lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_851_; 
lean_inc_ref(v_cs_828_);
v_isSharedCheck_851_ = !lean_is_exclusive(v_x_825_);
if (v_isSharedCheck_851_ == 0)
{
lean_object* v_unused_852_; 
v_unused_852_ = lean_ctor_get(v_x_825_, 0);
lean_dec(v_unused_852_);
v___x_834_ = v_x_825_;
v_isShared_835_ = v_isSharedCheck_851_;
goto v_resetjp_833_;
}
else
{
lean_dec(v_x_825_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_851_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
size_t v___x_836_; size_t v___x_837_; size_t v___x_838_; size_t v_i_839_; size_t v___x_840_; size_t v_shift_841_; lean_object* v_xs_842_; lean_object* v_v_843_; lean_object* v___x_844_; lean_object* v_xs_x27_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_849_; 
v___x_836_ = ((size_t)1ULL);
v___x_837_ = lean_usize_shift_left(v___x_836_, v_x_827_);
v___x_838_ = lean_usize_sub(v___x_837_, v___x_836_);
v_i_839_ = lean_usize_land(v_x_826_, v___x_838_);
v___x_840_ = ((size_t)5ULL);
v_shift_841_ = lean_usize_sub(v_x_827_, v___x_840_);
v_xs_842_ = lean_ensure_exclusive_array(v_cs_828_);
v_v_843_ = lean_array_fget_borrowed(v_xs_842_, v___x_830_);
v___x_844_ = lean_box(0);
v_xs_x27_845_ = lean_array_fset_exclusive_no_dec(v_xs_842_, v___x_830_, v___x_844_);
v___x_846_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_823_, v_p_824_, v_v_843_, v_i_839_, v_shift_841_);
v___x_847_ = lean_array_fset(v_xs_x27_845_, v___x_830_, v___x_846_);
lean_dec(v___x_830_);
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 0, v___x_847_);
v___x_849_ = v___x_834_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___x_847_);
v___x_849_ = v_reuseFailAlloc_850_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
return v___x_849_;
}
}
}
}
else
{
lean_object* v_vs_853_; lean_object* v___x_854_; lean_object* v___x_855_; uint8_t v___x_856_; 
v_vs_853_ = lean_ctor_get(v_x_825_, 0);
v___x_854_ = lean_usize_to_nat(v_x_826_);
v___x_855_ = lean_array_get_size(v_vs_853_);
v___x_856_ = lean_nat_dec_lt(v___x_854_, v___x_855_);
if (v___x_856_ == 0)
{
lean_dec(v___x_854_);
lean_dec_ref(v_p_824_);
lean_dec(v_v_823_);
return v_x_825_;
}
else
{
lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_869_; 
lean_inc_ref(v_vs_853_);
v_isSharedCheck_869_ = !lean_is_exclusive(v_x_825_);
if (v_isSharedCheck_869_ == 0)
{
lean_object* v_unused_870_; 
v_unused_870_ = lean_ctor_get(v_x_825_, 0);
lean_dec(v_unused_870_);
v___x_858_ = v_x_825_;
v_isShared_859_ = v_isSharedCheck_869_;
goto v_resetjp_857_;
}
else
{
lean_dec(v_x_825_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_869_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v_xs_860_; lean_object* v_v_861_; lean_object* v___x_862_; lean_object* v_xs_x27_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_867_; 
v_xs_860_ = lean_ensure_exclusive_array(v_vs_853_);
v_v_861_ = lean_array_fget_borrowed(v_xs_860_, v___x_854_);
v___x_862_ = lean_box(0);
v_xs_x27_863_ = lean_array_fset_exclusive_no_dec(v_xs_860_, v___x_854_, v___x_862_);
v___x_864_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_861_, v_v_823_, v_p_824_);
v___x_865_ = lean_array_fset(v_xs_x27_863_, v___x_854_, v___x_864_);
lean_dec(v___x_854_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_865_);
v___x_867_ = v___x_858_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_865_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0___boxed(lean_object* v_v_871_, lean_object* v_p_872_, lean_object* v_x_873_, lean_object* v_x_874_, lean_object* v_x_875_){
_start:
{
size_t v_x_149__boxed_876_; size_t v_x_150__boxed_877_; lean_object* v_res_878_; 
v_x_149__boxed_876_ = lean_unbox_usize(v_x_874_);
lean_dec(v_x_874_);
v_x_150__boxed_877_ = lean_unbox_usize(v_x_875_);
lean_dec(v_x_875_);
v_res_878_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_871_, v_p_872_, v_x_873_, v_x_149__boxed_876_, v_x_150__boxed_877_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(lean_object* v_v_879_, lean_object* v_p_880_, lean_object* v_t_881_, lean_object* v_i_882_){
_start:
{
lean_object* v_root_883_; lean_object* v_tail_884_; lean_object* v_size_885_; size_t v_shift_886_; lean_object* v_tailOff_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_912_; 
v_root_883_ = lean_ctor_get(v_t_881_, 0);
v_tail_884_ = lean_ctor_get(v_t_881_, 1);
v_size_885_ = lean_ctor_get(v_t_881_, 2);
v_shift_886_ = lean_ctor_get_usize(v_t_881_, 4);
v_tailOff_887_ = lean_ctor_get(v_t_881_, 3);
v_isSharedCheck_912_ = !lean_is_exclusive(v_t_881_);
if (v_isSharedCheck_912_ == 0)
{
v___x_889_ = v_t_881_;
v_isShared_890_ = v_isSharedCheck_912_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_tailOff_887_);
lean_inc(v_size_885_);
lean_inc(v_tail_884_);
lean_inc(v_root_883_);
lean_dec(v_t_881_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_912_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
uint8_t v___x_891_; 
v___x_891_ = lean_nat_dec_le(v_tailOff_887_, v_i_882_);
if (v___x_891_ == 0)
{
size_t v___x_892_; lean_object* v___x_893_; lean_object* v___x_895_; 
v___x_892_ = lean_usize_of_nat(v_i_882_);
v___x_893_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_879_, v_p_880_, v_root_883_, v___x_892_, v_shift_886_);
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 0, v___x_893_);
v___x_895_ = v___x_889_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_893_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_tail_884_);
lean_ctor_set(v_reuseFailAlloc_896_, 2, v_size_885_);
lean_ctor_set(v_reuseFailAlloc_896_, 3, v_tailOff_887_);
lean_ctor_set_usize(v_reuseFailAlloc_896_, 4, v_shift_886_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
else
{
lean_object* v___x_897_; lean_object* v___x_898_; uint8_t v___x_899_; 
v___x_897_ = lean_nat_sub(v_i_882_, v_tailOff_887_);
v___x_898_ = lean_array_get_size(v_tail_884_);
v___x_899_ = lean_nat_dec_lt(v___x_897_, v___x_898_);
if (v___x_899_ == 0)
{
lean_object* v___x_901_; 
lean_dec(v___x_897_);
lean_dec_ref(v_p_880_);
lean_dec(v_v_879_);
if (v_isShared_890_ == 0)
{
v___x_901_ = v___x_889_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_root_883_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v_tail_884_);
lean_ctor_set(v_reuseFailAlloc_902_, 2, v_size_885_);
lean_ctor_set(v_reuseFailAlloc_902_, 3, v_tailOff_887_);
lean_ctor_set_usize(v_reuseFailAlloc_902_, 4, v_shift_886_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
return v___x_901_;
}
}
else
{
lean_object* v_xs_903_; lean_object* v_v_904_; lean_object* v___x_905_; lean_object* v_xs_x27_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_910_; 
v_xs_903_ = lean_ensure_exclusive_array(v_tail_884_);
v_v_904_ = lean_array_fget_borrowed(v_xs_903_, v___x_897_);
v___x_905_ = lean_box(0);
v_xs_x27_906_ = lean_array_fset_exclusive_no_dec(v_xs_903_, v___x_897_, v___x_905_);
v___x_907_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_904_, v_v_879_, v_p_880_);
v___x_908_ = lean_array_fset(v_xs_x27_906_, v___x_897_, v___x_907_);
lean_dec(v___x_897_);
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 1, v___x_908_);
v___x_910_ = v___x_889_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_root_883_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v___x_908_);
lean_ctor_set(v_reuseFailAlloc_911_, 2, v_size_885_);
lean_ctor_set(v_reuseFailAlloc_911_, 3, v_tailOff_887_);
lean_ctor_set_usize(v_reuseFailAlloc_911_, 4, v_shift_886_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0___boxed(lean_object* v_v_913_, lean_object* v_p_914_, lean_object* v_t_915_, lean_object* v_i_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(v_v_913_, v_p_914_, v_t_915_, v_i_916_);
lean_dec(v_i_916_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0(lean_object* v_v_918_, lean_object* v_p_919_, lean_object* v_u_920_, lean_object* v_s_921_){
_start:
{
lean_object* v_id_922_; lean_object* v_nodes_923_; lean_object* v_nodeMap_924_; lean_object* v_cnstrs_925_; lean_object* v_cnstrsOf_926_; lean_object* v_cnstrPeers_927_; lean_object* v_zero_x3f_928_; lean_object* v_fixed_929_; lean_object* v_sources_930_; lean_object* v_targets_931_; lean_object* v_proofs_932_; lean_object* v_propagate_933_; lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_941_; 
v_id_922_ = lean_ctor_get(v_s_921_, 0);
v_nodes_923_ = lean_ctor_get(v_s_921_, 1);
v_nodeMap_924_ = lean_ctor_get(v_s_921_, 2);
v_cnstrs_925_ = lean_ctor_get(v_s_921_, 3);
v_cnstrsOf_926_ = lean_ctor_get(v_s_921_, 4);
v_cnstrPeers_927_ = lean_ctor_get(v_s_921_, 5);
v_zero_x3f_928_ = lean_ctor_get(v_s_921_, 6);
v_fixed_929_ = lean_ctor_get(v_s_921_, 7);
v_sources_930_ = lean_ctor_get(v_s_921_, 8);
v_targets_931_ = lean_ctor_get(v_s_921_, 9);
v_proofs_932_ = lean_ctor_get(v_s_921_, 10);
v_propagate_933_ = lean_ctor_get(v_s_921_, 11);
v_isSharedCheck_941_ = !lean_is_exclusive(v_s_921_);
if (v_isSharedCheck_941_ == 0)
{
v___x_935_ = v_s_921_;
v_isShared_936_ = v_isSharedCheck_941_;
goto v_resetjp_934_;
}
else
{
lean_inc(v_propagate_933_);
lean_inc(v_proofs_932_);
lean_inc(v_targets_931_);
lean_inc(v_sources_930_);
lean_inc(v_fixed_929_);
lean_inc(v_zero_x3f_928_);
lean_inc(v_cnstrPeers_927_);
lean_inc(v_cnstrsOf_926_);
lean_inc(v_cnstrs_925_);
lean_inc(v_nodeMap_924_);
lean_inc(v_nodes_923_);
lean_inc(v_id_922_);
lean_dec(v_s_921_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_941_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v___x_937_; lean_object* v___x_939_; 
v___x_937_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(v_v_918_, v_p_919_, v_proofs_932_, v_u_920_);
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 10, v___x_937_);
v___x_939_ = v___x_935_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_id_922_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v_nodes_923_);
lean_ctor_set(v_reuseFailAlloc_940_, 2, v_nodeMap_924_);
lean_ctor_set(v_reuseFailAlloc_940_, 3, v_cnstrs_925_);
lean_ctor_set(v_reuseFailAlloc_940_, 4, v_cnstrsOf_926_);
lean_ctor_set(v_reuseFailAlloc_940_, 5, v_cnstrPeers_927_);
lean_ctor_set(v_reuseFailAlloc_940_, 6, v_zero_x3f_928_);
lean_ctor_set(v_reuseFailAlloc_940_, 7, v_fixed_929_);
lean_ctor_set(v_reuseFailAlloc_940_, 8, v_sources_930_);
lean_ctor_set(v_reuseFailAlloc_940_, 9, v_targets_931_);
lean_ctor_set(v_reuseFailAlloc_940_, 10, v___x_937_);
lean_ctor_set(v_reuseFailAlloc_940_, 11, v_propagate_933_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0___boxed(lean_object* v_v_942_, lean_object* v_p_943_, lean_object* v_u_944_, lean_object* v_s_945_){
_start:
{
lean_object* v_res_946_; 
v_res_946_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0(v_v_942_, v_p_943_, v_u_944_, v_s_945_);
lean_dec(v_u_944_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(lean_object* v_u_947_, lean_object* v_v_948_, lean_object* v_p_949_, lean_object* v_a_950_, lean_object* v_a_951_){
_start:
{
lean_object* v___f_953_; lean_object* v___x_954_; 
v___f_953_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_953_, 0, v_v_948_);
lean_closure_set(v___f_953_, 1, v_p_949_);
lean_closure_set(v___f_953_, 2, v_u_947_);
v___x_954_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_953_, v_a_950_, v_a_951_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___boxed(lean_object* v_u_955_, lean_object* v_v_956_, lean_object* v_p_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_955_, v_v_956_, v_p_957_, v_a_958_, v_a_959_);
lean_dec(v_a_959_);
lean_dec(v_a_958_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(lean_object* v_u_962_, lean_object* v_v_963_, lean_object* v_p_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_){
_start:
{
lean_object* v___x_977_; 
v___x_977_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_962_, v_v_963_, v_p_964_, v_a_965_, v_a_966_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___boxed(lean_object* v_u_978_, lean_object* v_v_979_, lean_object* v_p_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(v_u_978_, v_v_979_, v_p_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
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
lean_dec(v_a_981_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(lean_object* v_u_994_, lean_object* v_v_995_, lean_object* v_k_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_){
_start:
{
lean_object* v___x_1001_; 
v___x_1001_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_994_, v_v_995_, v_a_997_, v_a_998_, v_a_999_);
if (lean_ptr_tag(v___x_1001_) == 0)
{
lean_object* v_a_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1021_; 
v_a_1002_ = lean_ctor_get(v___x_1001_, 0);
v_isSharedCheck_1021_ = !lean_is_exclusive(v___x_1001_);
if (v_isSharedCheck_1021_ == 0)
{
v___x_1004_ = v___x_1001_;
v_isShared_1005_ = v_isSharedCheck_1021_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_a_1002_);
lean_dec(v___x_1001_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1021_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
if (lean_obj_tag(v_a_1002_) == 1)
{
lean_object* v_val_1006_; uint8_t v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; uint8_t v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1014_; 
v_val_1006_ = lean_ctor_get(v_a_1002_, 0);
lean_inc(v_val_1006_);
lean_dec_ref_known(v_a_1002_, 1);
v___x_1007_ = l_Lean_Meta_Grind_Order_Weight_compare(v_k_996_, v_val_1006_);
lean_dec(v_val_1006_);
v___x_1008_ = lean_box(v___x_1007_);
v___x_1009_ = lean_obj_tag_nat(v___x_1008_);
lean_dec(v___x_1008_);
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = lean_nat_dec_eq(v___x_1009_, v___x_1010_);
v___x_1012_ = lean_box(v___x_1011_);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 0, v___x_1012_);
v___x_1014_ = v___x_1004_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v___x_1012_);
v___x_1014_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
return v___x_1014_;
}
}
else
{
uint8_t v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1019_; 
lean_dec(v_a_1002_);
v___x_1016_ = 1;
v___x_1017_ = lean_box(v___x_1016_);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 0, v___x_1017_);
v___x_1019_ = v___x_1004_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v___x_1017_);
v___x_1019_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
return v___x_1019_;
}
}
}
}
else
{
lean_object* v_a_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1029_; 
v_a_1022_ = lean_ctor_get(v___x_1001_, 0);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_1001_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1024_ = v___x_1001_;
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_a_1022_);
lean_dec(v___x_1001_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1027_; 
if (v_isShared_1025_ == 0)
{
v___x_1027_ = v___x_1024_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_a_1022_);
v___x_1027_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
return v___x_1027_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg___boxed(lean_object* v_u_1030_, lean_object* v_v_1031_, lean_object* v_k_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_1030_, v_v_1031_, v_k_1032_, v_a_1033_, v_a_1034_, v_a_1035_);
lean_dec_ref(v_a_1035_);
lean_dec(v_a_1034_);
lean_dec(v_a_1033_);
lean_dec_ref(v_k_1032_);
lean_dec(v_v_1031_);
lean_dec(v_u_1030_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(lean_object* v_u_1038_, lean_object* v_v_1039_, lean_object* v_k_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v___x_1053_; 
v___x_1053_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_1038_, v_v_1039_, v_k_1040_, v_a_1041_, v_a_1042_, v_a_1050_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___boxed(lean_object* v_u_1054_, lean_object* v_v_1055_, lean_object* v_k_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_){
_start:
{
lean_object* v_res_1069_; 
v_res_1069_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(v_u_1054_, v_v_1055_, v_k_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_);
lean_dec(v_a_1067_);
lean_dec_ref(v_a_1066_);
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
lean_dec(v_a_1061_);
lean_dec_ref(v_a_1060_);
lean_dec(v_a_1059_);
lean_dec(v_a_1058_);
lean_dec(v_a_1057_);
lean_dec_ref(v_k_1056_);
lean_dec(v_v_1055_);
lean_dec(v_u_1054_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0(lean_object* v_p_1070_, lean_object* v_s_1071_){
_start:
{
lean_object* v_id_1072_; lean_object* v_nodes_1073_; lean_object* v_nodeMap_1074_; lean_object* v_cnstrs_1075_; lean_object* v_cnstrsOf_1076_; lean_object* v_cnstrPeers_1077_; lean_object* v_zero_x3f_1078_; lean_object* v_fixed_1079_; lean_object* v_sources_1080_; lean_object* v_targets_1081_; lean_object* v_proofs_1082_; lean_object* v_propagate_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1091_; 
v_id_1072_ = lean_ctor_get(v_s_1071_, 0);
v_nodes_1073_ = lean_ctor_get(v_s_1071_, 1);
v_nodeMap_1074_ = lean_ctor_get(v_s_1071_, 2);
v_cnstrs_1075_ = lean_ctor_get(v_s_1071_, 3);
v_cnstrsOf_1076_ = lean_ctor_get(v_s_1071_, 4);
v_cnstrPeers_1077_ = lean_ctor_get(v_s_1071_, 5);
v_zero_x3f_1078_ = lean_ctor_get(v_s_1071_, 6);
v_fixed_1079_ = lean_ctor_get(v_s_1071_, 7);
v_sources_1080_ = lean_ctor_get(v_s_1071_, 8);
v_targets_1081_ = lean_ctor_get(v_s_1071_, 9);
v_proofs_1082_ = lean_ctor_get(v_s_1071_, 10);
v_propagate_1083_ = lean_ctor_get(v_s_1071_, 11);
v_isSharedCheck_1091_ = !lean_is_exclusive(v_s_1071_);
if (v_isSharedCheck_1091_ == 0)
{
v___x_1085_ = v_s_1071_;
v_isShared_1086_ = v_isSharedCheck_1091_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_propagate_1083_);
lean_inc(v_proofs_1082_);
lean_inc(v_targets_1081_);
lean_inc(v_sources_1080_);
lean_inc(v_fixed_1079_);
lean_inc(v_zero_x3f_1078_);
lean_inc(v_cnstrPeers_1077_);
lean_inc(v_cnstrsOf_1076_);
lean_inc(v_cnstrs_1075_);
lean_inc(v_nodeMap_1074_);
lean_inc(v_nodes_1073_);
lean_inc(v_id_1072_);
lean_dec(v_s_1071_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1091_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1087_; lean_object* v___x_1089_; 
v___x_1087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1087_, 0, v_p_1070_);
lean_ctor_set(v___x_1087_, 1, v_propagate_1083_);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 11, v___x_1087_);
v___x_1089_ = v___x_1085_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v_id_1072_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_nodes_1073_);
lean_ctor_set(v_reuseFailAlloc_1090_, 2, v_nodeMap_1074_);
lean_ctor_set(v_reuseFailAlloc_1090_, 3, v_cnstrs_1075_);
lean_ctor_set(v_reuseFailAlloc_1090_, 4, v_cnstrsOf_1076_);
lean_ctor_set(v_reuseFailAlloc_1090_, 5, v_cnstrPeers_1077_);
lean_ctor_set(v_reuseFailAlloc_1090_, 6, v_zero_x3f_1078_);
lean_ctor_set(v_reuseFailAlloc_1090_, 7, v_fixed_1079_);
lean_ctor_set(v_reuseFailAlloc_1090_, 8, v_sources_1080_);
lean_ctor_set(v_reuseFailAlloc_1090_, 9, v_targets_1081_);
lean_ctor_set(v_reuseFailAlloc_1090_, 10, v_proofs_1082_);
lean_ctor_set(v_reuseFailAlloc_1090_, 11, v___x_1087_);
v___x_1089_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
return v___x_1089_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(lean_object* v_cls_1095_, lean_object* v_msg_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_ref_1102_; lean_object* v___x_1103_; lean_object* v_a_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1149_; 
v_ref_1102_ = lean_ctor_get(v___y_1099_, 2);
v___x_1103_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(v_msg_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
v_a_1104_ = lean_ctor_get(v___x_1103_, 0);
v_isSharedCheck_1149_ = !lean_is_exclusive(v___x_1103_);
if (v_isSharedCheck_1149_ == 0)
{
v___x_1106_ = v___x_1103_;
v_isShared_1107_ = v_isSharedCheck_1149_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_a_1104_);
lean_dec(v___x_1103_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1149_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1108_; lean_object* v_traceState_1109_; lean_object* v_env_1110_; lean_object* v_nextMacroScope_1111_; lean_object* v_ngen_1112_; lean_object* v_auxDeclNGen_1113_; lean_object* v_cache_1114_; lean_object* v_recordedDeps_1115_; lean_object* v_messages_1116_; lean_object* v_infoState_1117_; lean_object* v_snapshotTasks_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1148_; 
v___x_1108_ = lean_st_ref_take(v___y_1100_);
v_traceState_1109_ = lean_ctor_get(v___x_1108_, 4);
v_env_1110_ = lean_ctor_get(v___x_1108_, 0);
v_nextMacroScope_1111_ = lean_ctor_get(v___x_1108_, 1);
v_ngen_1112_ = lean_ctor_get(v___x_1108_, 2);
v_auxDeclNGen_1113_ = lean_ctor_get(v___x_1108_, 3);
v_cache_1114_ = lean_ctor_get(v___x_1108_, 5);
v_recordedDeps_1115_ = lean_ctor_get(v___x_1108_, 6);
v_messages_1116_ = lean_ctor_get(v___x_1108_, 7);
v_infoState_1117_ = lean_ctor_get(v___x_1108_, 8);
v_snapshotTasks_1118_ = lean_ctor_get(v___x_1108_, 9);
v_isSharedCheck_1148_ = !lean_is_exclusive(v___x_1108_);
if (v_isSharedCheck_1148_ == 0)
{
v___x_1120_ = v___x_1108_;
v_isShared_1121_ = v_isSharedCheck_1148_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_snapshotTasks_1118_);
lean_inc(v_infoState_1117_);
lean_inc(v_messages_1116_);
lean_inc(v_recordedDeps_1115_);
lean_inc(v_cache_1114_);
lean_inc(v_traceState_1109_);
lean_inc(v_auxDeclNGen_1113_);
lean_inc(v_ngen_1112_);
lean_inc(v_nextMacroScope_1111_);
lean_inc(v_env_1110_);
lean_dec(v___x_1108_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1148_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
uint64_t v_tid_1122_; lean_object* v_traces_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1147_; 
v_tid_1122_ = lean_ctor_get_uint64(v_traceState_1109_, sizeof(void*)*1);
v_traces_1123_ = lean_ctor_get(v_traceState_1109_, 0);
v_isSharedCheck_1147_ = !lean_is_exclusive(v_traceState_1109_);
if (v_isSharedCheck_1147_ == 0)
{
v___x_1125_ = v_traceState_1109_;
v_isShared_1126_ = v_isSharedCheck_1147_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_traces_1123_);
lean_dec(v_traceState_1109_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1147_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; double v___x_1129_; uint8_t v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1138_; 
v___x_1127_ = lean_box(0);
v___x_1128_ = lean_box(0);
v___x_1129_ = lean_float_of_bits(0ULL);
v___x_1130_ = 0;
v___x_1131_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0));
v___x_1132_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1132_, 0, v_cls_1095_);
lean_ctor_set(v___x_1132_, 1, v___x_1128_);
lean_ctor_set(v___x_1132_, 2, v___x_1131_);
lean_ctor_set_float(v___x_1132_, sizeof(void*)*3, v___x_1129_);
lean_ctor_set_float(v___x_1132_, sizeof(void*)*3 + 8, v___x_1129_);
lean_ctor_set_uint8(v___x_1132_, sizeof(void*)*3 + 16, v___x_1130_);
v___x_1133_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1));
v___x_1134_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1132_);
lean_ctor_set(v___x_1134_, 1, v_a_1104_);
lean_ctor_set(v___x_1134_, 2, v___x_1133_);
lean_inc(v_ref_1102_);
v___x_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1135_, 0, v_ref_1102_);
lean_ctor_set(v___x_1135_, 1, v___x_1134_);
v___x_1136_ = l_Lean_PersistentArray_push___redArg(v_traces_1123_, v___x_1135_);
if (v_isShared_1126_ == 0)
{
lean_ctor_set(v___x_1125_, 0, v___x_1136_);
v___x_1138_ = v___x_1125_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v___x_1136_);
lean_ctor_set_uint64(v_reuseFailAlloc_1146_, sizeof(void*)*1, v_tid_1122_);
v___x_1138_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
lean_object* v___x_1140_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 4, v___x_1138_);
v___x_1140_ = v___x_1120_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_env_1110_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_nextMacroScope_1111_);
lean_ctor_set(v_reuseFailAlloc_1145_, 2, v_ngen_1112_);
lean_ctor_set(v_reuseFailAlloc_1145_, 3, v_auxDeclNGen_1113_);
lean_ctor_set(v_reuseFailAlloc_1145_, 4, v___x_1138_);
lean_ctor_set(v_reuseFailAlloc_1145_, 5, v_cache_1114_);
lean_ctor_set(v_reuseFailAlloc_1145_, 6, v_recordedDeps_1115_);
lean_ctor_set(v_reuseFailAlloc_1145_, 7, v_messages_1116_);
lean_ctor_set(v_reuseFailAlloc_1145_, 8, v_infoState_1117_);
lean_ctor_set(v_reuseFailAlloc_1145_, 9, v_snapshotTasks_1118_);
v___x_1140_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
lean_object* v___x_1141_; lean_object* v___x_1143_; 
v___x_1141_ = lean_st_ref_put(v___y_1100_, v___x_1140_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 0, v___x_1127_);
v___x_1143_ = v___x_1106_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1127_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___boxed(lean_object* v_cls_1150_, lean_object* v_msg_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1150_, v_msg_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
lean_dec(v___y_1155_);
lean_dec_ref(v___y_1154_);
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
return v_res_1157_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7(void){
_start:
{
lean_object* v_cls_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v_cls_1170_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4));
v___x_1171_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_1172_ = l_Lean_Name_append(v___x_1171_, v_cls_1170_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(lean_object* v_p_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_){
_start:
{
lean_object* v_toCold_1186_; lean_object* v_options_1187_; lean_object* v_inheritedTraceOptions_1188_; uint8_t v_hasTrace_1189_; lean_object* v___f_1190_; 
v_toCold_1186_ = lean_ctor_get(v_a_1183_, 0);
v_options_1187_ = lean_ctor_get(v_toCold_1186_, 2);
v_inheritedTraceOptions_1188_ = lean_ctor_get(v_toCold_1186_, 11);
v_hasTrace_1189_ = lean_ctor_get_uint8(v_options_1187_, sizeof(void*)*1);
lean_inc_ref(v_p_1173_);
v___f_1190_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0), 2, 1);
lean_closure_set(v___f_1190_, 0, v_p_1173_);
if (v_hasTrace_1189_ == 0)
{
lean_object* v___x_1191_; 
lean_dec_ref(v_p_1173_);
v___x_1191_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1190_, v_a_1174_, v_a_1175_);
return v___x_1191_;
}
else
{
lean_object* v_cls_1192_; lean_object* v___x_1193_; uint8_t v___x_1194_; 
v_cls_1192_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4));
v___x_1193_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7);
v___x_1194_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1188_, v_options_1187_, v___x_1193_);
if (v___x_1194_ == 0)
{
lean_object* v___x_1195_; 
lean_dec_ref(v_p_1173_);
v___x_1195_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1190_, v_a_1174_, v_a_1175_);
return v___x_1195_;
}
else
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(v_p_1173_, v_a_1174_, v_a_1175_, v_a_1183_);
if (lean_ptr_tag(v___x_1196_) == 0)
{
lean_object* v_a_1197_; lean_object* v___x_1198_; 
v_a_1197_ = lean_ctor_get(v___x_1196_, 0);
lean_inc(v_a_1197_);
lean_dec_ref_known(v___x_1196_, 1);
v___x_1198_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1192_, v_a_1197_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
if (lean_ptr_tag(v___x_1198_) == 0)
{
lean_object* v___x_1199_; 
lean_dec_ref_known(v___x_1198_, 1);
v___x_1199_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1190_, v_a_1174_, v_a_1175_);
return v___x_1199_;
}
else
{
lean_dec_ref(v___f_1190_);
return v___x_1198_;
}
}
else
{
lean_object* v_a_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1207_; 
lean_dec_ref(v___f_1190_);
v_a_1200_ = lean_ctor_get(v___x_1196_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1196_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1202_ = v___x_1196_;
v_isShared_1203_ = v_isSharedCheck_1207_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_a_1200_);
lean_dec(v___x_1196_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1207_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1205_; 
if (v_isShared_1203_ == 0)
{
v___x_1205_ = v___x_1202_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_a_1200_);
v___x_1205_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
return v___x_1205_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___boxed(lean_object* v_p_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v_p_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
lean_dec(v_a_1219_);
lean_dec_ref(v_a_1218_);
lean_dec(v_a_1217_);
lean_dec_ref(v_a_1216_);
lean_dec(v_a_1215_);
lean_dec_ref(v_a_1214_);
lean_dec(v_a_1213_);
lean_dec_ref(v_a_1212_);
lean_dec(v_a_1211_);
lean_dec(v_a_1210_);
lean_dec(v_a_1209_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(lean_object* v_cls_1222_, lean_object* v_msg_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v___x_1236_; 
v___x_1236_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1222_, v_msg_1223_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___boxed(lean_object* v_cls_1237_, lean_object* v_msg_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(v_cls_1237_, v_msg_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec(v___y_1239_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1252_, lean_object* v_vals_1253_, lean_object* v_k_1254_, lean_object* v_miss_1255_, size_t v_i_1256_){
_start:
{
size_t v___x_1257_; uint8_t v___x_1258_; 
v___x_1257_ = lean_array_size(v_keys_1252_);
v___x_1258_ = lean_usize_dec_lt(v_i_1256_, v___x_1257_);
if (v___x_1258_ == 0)
{
lean_inc(v_miss_1255_);
return v_miss_1255_;
}
else
{
lean_object* v_key_1259_; size_t v___x_1260_; size_t v___x_1261_; uint8_t v___x_1262_; 
v_key_1259_ = lean_array_uget_borrowed(v_keys_1252_, v_i_1256_);
v___x_1260_ = lean_ptr_addr(v_k_1254_);
v___x_1261_ = lean_ptr_addr(v_key_1259_);
v___x_1262_ = lean_usize_dec_eq(v___x_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
size_t v___x_1263_; size_t v___x_1264_; 
v___x_1263_ = ((size_t)1ULL);
v___x_1264_ = lean_usize_add(v_i_1256_, v___x_1263_);
v_i_1256_ = v___x_1264_;
goto _start;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1266_ = lean_array_uget_borrowed(v_vals_1253_, v_i_1256_);
lean_inc(v___x_1266_);
v___x_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
return v___x_1267_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1268_, lean_object* v_vals_1269_, lean_object* v_k_1270_, lean_object* v_miss_1271_, lean_object* v_i_1272_){
_start:
{
size_t v_i_boxed_1273_; lean_object* v_res_1274_; 
v_i_boxed_1273_ = lean_unbox_usize(v_i_1272_);
lean_dec(v_i_1272_);
v_res_1274_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1268_, v_vals_1269_, v_k_1270_, v_miss_1271_, v_i_boxed_1273_);
lean_dec(v_miss_1271_);
lean_dec_ref(v_k_1270_);
lean_dec_ref(v_vals_1269_);
lean_dec_ref(v_keys_1268_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(lean_object* v_x_1275_, size_t v_x_1276_, lean_object* v_x_1277_){
_start:
{
if (lean_ptr_tag(v_x_1275_) == 0)
{
lean_object* v_es_1278_; lean_object* v___x_1279_; size_t v___x_1280_; size_t v___x_1281_; lean_object* v_j_1282_; lean_object* v___x_1283_; 
v_es_1278_ = lean_ctor_get(v_x_1275_, 0);
v___x_1279_ = lean_box(2);
v___x_1280_ = ((size_t)31ULL);
v___x_1281_ = lean_usize_land(v_x_1276_, v___x_1280_);
v_j_1282_ = lean_usize_to_nat(v___x_1281_);
v___x_1283_ = lean_array_get_borrowed(v___x_1279_, v_es_1278_, v_j_1282_);
lean_dec(v_j_1282_);
switch(lean_obj_tag(v___x_1283_))
{
case 0:
{
lean_object* v_key_1284_; lean_object* v_val_1285_; size_t v___x_1286_; size_t v___x_1287_; uint8_t v___x_1288_; 
v_key_1284_ = lean_ctor_get(v___x_1283_, 0);
v_val_1285_ = lean_ctor_get(v___x_1283_, 1);
v___x_1286_ = lean_ptr_addr(v_x_1277_);
v___x_1287_ = lean_ptr_addr(v_key_1284_);
v___x_1288_ = lean_usize_dec_eq(v___x_1286_, v___x_1287_);
if (v___x_1288_ == 0)
{
lean_object* v___x_1289_; 
v___x_1289_ = lean_box(0);
return v___x_1289_;
}
else
{
lean_object* v___x_1290_; 
lean_inc(v_val_1285_);
v___x_1290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1290_, 0, v_val_1285_);
return v___x_1290_;
}
}
case 1:
{
lean_object* v_node_1291_; size_t v___x_1292_; size_t v___x_1293_; 
v_node_1291_ = lean_ctor_get(v___x_1283_, 0);
v___x_1292_ = ((size_t)5ULL);
v___x_1293_ = lean_usize_shift_right(v_x_1276_, v___x_1292_);
v_x_1275_ = v_node_1291_;
v_x_1276_ = v___x_1293_;
goto _start;
}
case 2:
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_box(0);
return v___x_1295_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1296_; lean_object* v_vs_1297_; lean_object* v___x_1298_; size_t v_i_1299_; lean_object* v___x_1300_; 
v_ks_1296_ = lean_ctor_get(v_x_1275_, 0);
v_vs_1297_ = lean_ctor_get(v_x_1275_, 1);
v___x_1298_ = lean_box(0);
v_i_1299_ = ((size_t)0ULL);
v___x_1300_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_ks_1296_, v_vs_1297_, v_x_1277_, v___x_1298_, v_i_1299_);
return v___x_1300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg___boxed(lean_object* v_x_1301_, lean_object* v_x_1302_, lean_object* v_x_1303_){
_start:
{
size_t v_x_12154__boxed_1304_; lean_object* v_res_1305_; 
v_x_12154__boxed_1304_ = lean_unbox_usize(v_x_1302_);
lean_dec(v_x_1302_);
v_res_1305_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1301_, v_x_12154__boxed_1304_, v_x_1303_);
lean_dec_ref(v_x_1303_);
lean_dec_ref(v_x_1301_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(lean_object* v_x_1306_, lean_object* v_x_1307_){
_start:
{
size_t v___x_1308_; size_t v___x_1309_; size_t v___x_1310_; uint64_t v___x_1311_; size_t v___x_1312_; lean_object* v___x_1313_; 
v___x_1308_ = lean_ptr_addr(v_x_1307_);
v___x_1309_ = ((size_t)3ULL);
v___x_1310_ = lean_usize_shift_right(v___x_1308_, v___x_1309_);
v___x_1311_ = lean_usize_to_uint64(v___x_1310_);
v___x_1312_ = lean_uint64_to_usize(v___x_1311_);
v___x_1313_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1306_, v___x_1312_, v_x_1307_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg___boxed(lean_object* v_x_1314_, lean_object* v_x_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1314_, v_x_1315_);
lean_dec_ref(v_x_1315_);
lean_dec_ref(v_x_1314_);
return v_res_1316_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1326_ = lean_box(0);
v___x_1327_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4));
v___x_1328_ = l_Lean_mkConst(v___x_1327_, v___x_1326_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue(lean_object* v_c_1329_, lean_object* v_e_1330_, lean_object* v_u_1331_, lean_object* v_v_1332_, lean_object* v_k_x27_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_){
_start:
{
lean_object* v_h_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___x_1374_; 
v___x_1374_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1331_, v_v_1332_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_);
if (lean_ptr_tag(v___x_1374_) == 0)
{
lean_object* v_a_1375_; lean_object* v___x_1376_; 
v_a_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_a_1375_);
lean_dec_ref_known(v___x_1374_, 1);
v___x_1376_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1331_, v_v_1332_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_);
if (lean_ptr_tag(v___x_1376_) == 0)
{
lean_object* v_a_1377_; lean_object* v___x_1378_; 
v_a_1377_ = lean_ctor_get(v___x_1376_, 0);
lean_inc(v_a_1377_);
lean_dec_ref_known(v___x_1376_, 1);
v___x_1378_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1331_, v_a_1334_, v_a_1335_, v_a_1343_);
if (lean_ptr_tag(v___x_1378_) == 0)
{
lean_object* v_a_1379_; lean_object* v___x_1380_; 
v_a_1379_ = lean_ctor_get(v___x_1378_, 0);
lean_inc(v_a_1379_);
lean_dec_ref_known(v___x_1378_, 1);
v___x_1380_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1332_, v_a_1334_, v_a_1335_, v_a_1343_);
if (lean_ptr_tag(v___x_1380_) == 0)
{
lean_object* v_a_1381_; lean_object* v___x_1382_; 
v_a_1381_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_a_1381_);
lean_dec_ref_known(v___x_1380_, 1);
v___x_1382_ = l_Lean_Meta_Grind_Order_mkPropagateEqTrueProof(v_a_1379_, v_a_1381_, v_a_1375_, v_a_1377_, v_k_x27_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_);
lean_dec(v_a_1375_);
if (lean_ptr_tag(v___x_1382_) == 0)
{
lean_object* v_h_x3f_1383_; 
v_h_x3f_1383_ = lean_ctor_get(v_c_1329_, 4);
lean_inc(v_h_x3f_1383_);
if (lean_obj_tag(v_h_x3f_1383_) == 1)
{
lean_object* v_a_1384_; lean_object* v_e_1385_; lean_object* v_val_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v_a_1384_ = lean_ctor_get(v___x_1382_, 0);
lean_inc(v_a_1384_);
lean_dec_ref_known(v___x_1382_, 1);
v_e_1385_ = lean_ctor_get(v_c_1329_, 3);
lean_inc_ref(v_e_1385_);
lean_dec_ref(v_c_1329_);
v_val_1386_ = lean_ctor_get(v_h_x3f_1383_, 0);
lean_inc(v_val_1386_);
lean_dec_ref_known(v_h_x3f_1383_, 1);
v___x_1387_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1330_);
v___x_1388_ = l_Lean_mkApp4(v___x_1387_, v_e_1330_, v_e_1385_, v_val_1386_, v_a_1384_);
v_h_1347_ = v___x_1388_;
v___y_1348_ = v_a_1335_;
v___y_1349_ = v_a_1337_;
v___y_1350_ = v_a_1339_;
v___y_1351_ = v_a_1341_;
v___y_1352_ = v_a_1342_;
v___y_1353_ = v_a_1343_;
v___y_1354_ = v_a_1344_;
goto v___jp_1346_;
}
else
{
lean_object* v_a_1389_; 
lean_dec(v_h_x3f_1383_);
lean_dec_ref(v_c_1329_);
v_a_1389_ = lean_ctor_get(v___x_1382_, 0);
lean_inc(v_a_1389_);
lean_dec_ref_known(v___x_1382_, 1);
v_h_1347_ = v_a_1389_;
v___y_1348_ = v_a_1335_;
v___y_1349_ = v_a_1337_;
v___y_1350_ = v_a_1339_;
v___y_1351_ = v_a_1341_;
v___y_1352_ = v_a_1342_;
v___y_1353_ = v_a_1343_;
v___y_1354_ = v_a_1344_;
goto v___jp_1346_;
}
}
else
{
lean_object* v_a_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1397_; 
lean_dec_ref(v_e_1330_);
lean_dec_ref(v_c_1329_);
v_a_1390_ = lean_ctor_get(v___x_1382_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1392_ = v___x_1382_;
v_isShared_1393_ = v_isSharedCheck_1397_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_a_1390_);
lean_dec(v___x_1382_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1397_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1395_; 
if (v_isShared_1393_ == 0)
{
v___x_1395_ = v___x_1392_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_a_1390_);
v___x_1395_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
return v___x_1395_;
}
}
}
}
else
{
lean_object* v_a_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1405_; 
lean_dec(v_a_1379_);
lean_dec(v_a_1377_);
lean_dec(v_a_1375_);
lean_dec_ref(v_e_1330_);
lean_dec_ref(v_c_1329_);
v_a_1398_ = lean_ctor_get(v___x_1380_, 0);
v_isSharedCheck_1405_ = !lean_is_exclusive(v___x_1380_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1400_ = v___x_1380_;
v_isShared_1401_ = v_isSharedCheck_1405_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_a_1398_);
lean_dec(v___x_1380_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1405_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1403_; 
if (v_isShared_1401_ == 0)
{
v___x_1403_ = v___x_1400_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_a_1398_);
v___x_1403_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
return v___x_1403_;
}
}
}
}
else
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1413_; 
lean_dec(v_a_1377_);
lean_dec(v_a_1375_);
lean_dec_ref(v_e_1330_);
lean_dec_ref(v_c_1329_);
v_a_1406_ = lean_ctor_get(v___x_1378_, 0);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___x_1378_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1408_ = v___x_1378_;
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1378_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1411_; 
if (v_isShared_1409_ == 0)
{
v___x_1411_ = v___x_1408_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_a_1406_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
}
}
else
{
lean_object* v_a_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1421_; 
lean_dec(v_a_1375_);
lean_dec_ref(v_e_1330_);
lean_dec_ref(v_c_1329_);
v_a_1414_ = lean_ctor_get(v___x_1376_, 0);
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1376_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1416_ = v___x_1376_;
v_isShared_1417_ = v_isSharedCheck_1421_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_a_1414_);
lean_dec(v___x_1376_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1421_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v___x_1419_; 
if (v_isShared_1417_ == 0)
{
v___x_1419_ = v___x_1416_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v_a_1414_);
v___x_1419_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
return v___x_1419_;
}
}
}
}
else
{
lean_object* v_a_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1429_; 
lean_dec_ref(v_e_1330_);
lean_dec_ref(v_c_1329_);
v_a_1422_ = lean_ctor_get(v___x_1374_, 0);
v_isSharedCheck_1429_ = !lean_is_exclusive(v___x_1374_);
if (v_isSharedCheck_1429_ == 0)
{
v___x_1424_ = v___x_1374_;
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_a_1422_);
lean_dec(v___x_1374_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___x_1427_; 
if (v_isShared_1425_ == 0)
{
v___x_1427_ = v___x_1424_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_a_1422_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
}
v___jp_1346_:
{
lean_object* v___x_1355_; 
v___x_1355_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1348_, v___y_1353_);
if (lean_ptr_tag(v___x_1355_) == 0)
{
lean_object* v_a_1356_; lean_object* v_termMapInv_1357_; lean_object* v___x_1358_; 
v_a_1356_ = lean_ctor_get(v___x_1355_, 0);
lean_inc(v_a_1356_);
lean_dec_ref_known(v___x_1355_, 1);
v_termMapInv_1357_ = lean_ctor_get(v_a_1356_, 4);
lean_inc_ref(v_termMapInv_1357_);
lean_dec(v_a_1356_);
v___x_1358_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1357_, v_e_1330_);
lean_dec_ref(v_termMapInv_1357_);
if (lean_obj_tag(v___x_1358_) == 1)
{
lean_object* v_val_1359_; lean_object* v_fst_1360_; lean_object* v_snd_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v_val_1359_ = lean_ctor_get(v___x_1358_, 0);
lean_inc(v_val_1359_);
lean_dec_ref_known(v___x_1358_, 1);
v_fst_1360_ = lean_ctor_get(v_val_1359_, 0);
lean_inc_n(v_fst_1360_, 2);
v_snd_1361_ = lean_ctor_get(v_val_1359_, 1);
lean_inc(v_snd_1361_);
lean_dec(v_val_1359_);
v___x_1362_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1363_ = l_Lean_mkApp4(v___x_1362_, v_fst_1360_, v_e_1330_, v_snd_1361_, v_h_1347_);
v___x_1364_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1360_, v___x_1363_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_);
return v___x_1364_;
}
else
{
lean_object* v___x_1365_; 
lean_dec(v___x_1358_);
v___x_1365_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1330_, v_h_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_);
return v___x_1365_;
}
}
else
{
lean_object* v_a_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1373_; 
lean_dec_ref(v_h_1347_);
lean_dec_ref(v_e_1330_);
v_a_1366_ = lean_ctor_get(v___x_1355_, 0);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___x_1355_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1368_ = v___x_1355_;
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_a_1366_);
lean_dec(v___x_1355_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1371_; 
if (v_isShared_1369_ == 0)
{
v___x_1371_ = v___x_1368_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_a_1366_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___boxed(lean_object** _args){
lean_object* v_c_1430_ = _args[0];
lean_object* v_e_1431_ = _args[1];
lean_object* v_u_1432_ = _args[2];
lean_object* v_v_1433_ = _args[3];
lean_object* v_k_x27_1434_ = _args[4];
lean_object* v_a_1435_ = _args[5];
lean_object* v_a_1436_ = _args[6];
lean_object* v_a_1437_ = _args[7];
lean_object* v_a_1438_ = _args[8];
lean_object* v_a_1439_ = _args[9];
lean_object* v_a_1440_ = _args[10];
lean_object* v_a_1441_ = _args[11];
lean_object* v_a_1442_ = _args[12];
lean_object* v_a_1443_ = _args[13];
lean_object* v_a_1444_ = _args[14];
lean_object* v_a_1445_ = _args[15];
lean_object* v_a_1446_ = _args[16];
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1430_, v_e_1431_, v_u_1432_, v_v_1433_, v_k_x27_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_);
lean_dec(v_a_1445_);
lean_dec_ref(v_a_1444_);
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1442_);
lean_dec(v_a_1441_);
lean_dec_ref(v_a_1440_);
lean_dec(v_a_1439_);
lean_dec_ref(v_a_1438_);
lean_dec(v_a_1437_);
lean_dec(v_a_1436_);
lean_dec(v_a_1435_);
lean_dec_ref(v_k_x27_1434_);
lean_dec(v_v_1433_);
lean_dec(v_u_1432_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(lean_object* v_00_u03b2_1448_, lean_object* v_x_1449_, lean_object* v_x_1450_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1449_, v_x_1450_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___boxed(lean_object* v_00_u03b2_1452_, lean_object* v_x_1453_, lean_object* v_x_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(v_00_u03b2_1452_, v_x_1453_, v_x_1454_);
lean_dec_ref(v_x_1454_);
lean_dec_ref(v_x_1453_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(lean_object* v_00_u03b2_1456_, lean_object* v_x_1457_, size_t v_x_1458_, lean_object* v_x_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1457_, v_x_1458_, v_x_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1461_, lean_object* v_x_1462_, lean_object* v_x_1463_, lean_object* v_x_1464_){
_start:
{
size_t v_x_12442__boxed_1465_; lean_object* v_res_1466_; 
v_x_12442__boxed_1465_ = lean_unbox_usize(v_x_1463_);
lean_dec(v_x_1463_);
v_res_1466_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(v_00_u03b2_1461_, v_x_1462_, v_x_12442__boxed_1465_, v_x_1464_);
lean_dec_ref(v_x_1464_);
lean_dec_ref(v_x_1462_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1467_, lean_object* v_keys_1468_, lean_object* v_vals_1469_, lean_object* v_heq_1470_, lean_object* v_k_1471_, lean_object* v_miss_1472_, size_t v_i_1473_){
_start:
{
lean_object* v___x_1474_; 
v___x_1474_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1468_, v_vals_1469_, v_k_1471_, v_miss_1472_, v_i_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1475_, lean_object* v_keys_1476_, lean_object* v_vals_1477_, lean_object* v_heq_1478_, lean_object* v_k_1479_, lean_object* v_miss_1480_, lean_object* v_i_1481_){
_start:
{
size_t v_i_boxed_1482_; lean_object* v_res_1483_; 
v_i_boxed_1482_ = lean_unbox_usize(v_i_1481_);
lean_dec(v_i_1481_);
v_res_1483_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(v_00_u03b2_1475_, v_keys_1476_, v_vals_1477_, v_heq_1478_, v_k_1479_, v_miss_1480_, v_i_boxed_1482_);
lean_dec(v_miss_1480_);
lean_dec_ref(v_k_1479_);
lean_dec_ref(v_vals_1477_);
lean_dec_ref(v_keys_1476_);
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(lean_object* v_msg_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_){
_start:
{
lean_object* v___x_1497_; lean_object* v___f_1498_; lean_object* v___x_5226__overap_1499_; lean_object* v___x_1500_; 
v___x_1497_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0);
v___f_1498_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1498_, 0, v___x_1497_);
v___x_5226__overap_1499_ = lean_panic_fn_borrowed(v___f_1498_, v_msg_1484_);
lean_dec_ref(v___f_1498_);
lean_inc(v___y_1495_);
lean_inc_ref(v___y_1494_);
lean_inc(v___y_1493_);
lean_inc_ref(v___y_1492_);
lean_inc(v___y_1491_);
lean_inc_ref(v___y_1490_);
lean_inc(v___y_1489_);
lean_inc_ref(v___y_1488_);
lean_inc(v___y_1487_);
lean_inc(v___y_1486_);
lean_inc(v___y_1485_);
v___x_1500_ = lean_apply_12(v___x_5226__overap_1499_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, lean_box(0));
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0___boxed(lean_object* v_msg_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v_res_1514_; 
v_res_1514_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v_msg_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v___y_1504_);
lean_dec(v___y_1503_);
lean_dec(v___y_1502_);
return v_res_1514_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2(void){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1517_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1518_ = lean_unsigned_to_nat(2u);
v___x_1519_ = lean_unsigned_to_nat(91u);
v___x_1520_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0));
v___x_1521_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1522_ = l_mkPanicMessageWithDecl(v___x_1521_, v___x_1520_, v___x_1519_, v___x_1518_, v___x_1517_);
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue(lean_object* v_c_1523_, lean_object* v_e_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_){
_start:
{
lean_object* v_h_1538_; lean_object* v___y_1539_; lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v_u_1565_; lean_object* v_v_1566_; lean_object* v_e_1567_; lean_object* v_h_x3f_1568_; lean_object* v___x_1569_; 
v_u_1565_ = lean_ctor_get(v_c_1523_, 0);
v_v_1566_ = lean_ctor_get(v_c_1523_, 1);
v_e_1567_ = lean_ctor_get(v_c_1523_, 3);
lean_inc_ref(v_e_1567_);
v_h_x3f_1568_ = lean_ctor_get(v_c_1523_, 4);
lean_inc(v_h_x3f_1568_);
v___x_1569_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1565_, v_a_1525_, v_a_1526_, v_a_1534_);
if (lean_ptr_tag(v___x_1569_) == 0)
{
lean_object* v_a_1570_; uint8_t v___x_1571_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_a_1570_);
lean_dec_ref_known(v___x_1569_, 1);
v___x_1571_ = lean_nat_dec_eq(v_u_1565_, v_v_1566_);
if (v___x_1571_ == 0)
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
lean_dec(v_a_1570_);
lean_dec(v_h_x3f_1568_);
lean_dec_ref(v_e_1567_);
lean_dec_ref(v_e_1524_);
lean_dec_ref(v_c_1523_);
v___x_1572_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2, &l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2);
v___x_1573_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1572_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_);
return v___x_1573_;
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1523_);
lean_dec_ref(v_c_1523_);
v___x_1575_ = l_Lean_Meta_Grind_Order_mkPropagateSelfEqTrueProof(v_a_1570_, v___x_1574_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_);
lean_dec_ref(v___x_1574_);
if (lean_ptr_tag(v___x_1575_) == 0)
{
if (lean_obj_tag(v_h_x3f_1568_) == 1)
{
lean_object* v_a_1576_; lean_object* v_val_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
v_a_1576_ = lean_ctor_get(v___x_1575_, 0);
lean_inc(v_a_1576_);
lean_dec_ref_known(v___x_1575_, 1);
v_val_1577_ = lean_ctor_get(v_h_x3f_1568_, 0);
lean_inc(v_val_1577_);
lean_dec_ref_known(v_h_x3f_1568_, 1);
v___x_1578_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1524_);
v___x_1579_ = l_Lean_mkApp4(v___x_1578_, v_e_1524_, v_e_1567_, v_val_1577_, v_a_1576_);
v_h_1538_ = v___x_1579_;
v___y_1539_ = v_a_1526_;
v___y_1540_ = v_a_1528_;
v___y_1541_ = v_a_1530_;
v___y_1542_ = v_a_1532_;
v___y_1543_ = v_a_1533_;
v___y_1544_ = v_a_1534_;
v___y_1545_ = v_a_1535_;
goto v___jp_1537_;
}
else
{
lean_object* v_a_1580_; 
lean_dec(v_h_x3f_1568_);
lean_dec_ref(v_e_1567_);
v_a_1580_ = lean_ctor_get(v___x_1575_, 0);
lean_inc(v_a_1580_);
lean_dec_ref_known(v___x_1575_, 1);
v_h_1538_ = v_a_1580_;
v___y_1539_ = v_a_1526_;
v___y_1540_ = v_a_1528_;
v___y_1541_ = v_a_1530_;
v___y_1542_ = v_a_1532_;
v___y_1543_ = v_a_1533_;
v___y_1544_ = v_a_1534_;
v___y_1545_ = v_a_1535_;
goto v___jp_1537_;
}
}
else
{
lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1588_; 
lean_dec(v_h_x3f_1568_);
lean_dec_ref(v_e_1567_);
lean_dec_ref(v_e_1524_);
v_a_1581_ = lean_ctor_get(v___x_1575_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1575_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1583_ = v___x_1575_;
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_dec(v___x_1575_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v___x_1586_; 
if (v_isShared_1584_ == 0)
{
v___x_1586_ = v___x_1583_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_a_1581_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
}
}
}
else
{
lean_object* v_a_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1596_; 
lean_dec(v_h_x3f_1568_);
lean_dec_ref(v_e_1567_);
lean_dec_ref(v_e_1524_);
lean_dec_ref(v_c_1523_);
v_a_1589_ = lean_ctor_get(v___x_1569_, 0);
v_isSharedCheck_1596_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1591_ = v___x_1569_;
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_a_1589_);
lean_dec(v___x_1569_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
if (v_isShared_1592_ == 0)
{
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_a_1589_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
v___jp_1537_:
{
lean_object* v___x_1546_; 
v___x_1546_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1539_, v___y_1544_);
if (lean_ptr_tag(v___x_1546_) == 0)
{
lean_object* v_a_1547_; lean_object* v_termMapInv_1548_; lean_object* v___x_1549_; 
v_a_1547_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_a_1547_);
lean_dec_ref_known(v___x_1546_, 1);
v_termMapInv_1548_ = lean_ctor_get(v_a_1547_, 4);
lean_inc_ref(v_termMapInv_1548_);
lean_dec(v_a_1547_);
v___x_1549_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1548_, v_e_1524_);
lean_dec_ref(v_termMapInv_1548_);
if (lean_obj_tag(v___x_1549_) == 1)
{
lean_object* v_val_1550_; lean_object* v_fst_1551_; lean_object* v_snd_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
v_val_1550_ = lean_ctor_get(v___x_1549_, 0);
lean_inc(v_val_1550_);
lean_dec_ref_known(v___x_1549_, 1);
v_fst_1551_ = lean_ctor_get(v_val_1550_, 0);
lean_inc_n(v_fst_1551_, 2);
v_snd_1552_ = lean_ctor_get(v_val_1550_, 1);
lean_inc(v_snd_1552_);
lean_dec(v_val_1550_);
v___x_1553_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1554_ = l_Lean_mkApp4(v___x_1553_, v_fst_1551_, v_e_1524_, v_snd_1552_, v_h_1538_);
v___x_1555_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1551_, v___x_1554_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
return v___x_1555_;
}
else
{
lean_object* v___x_1556_; 
lean_dec(v___x_1549_);
v___x_1556_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1524_, v_h_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
return v___x_1556_;
}
}
else
{
lean_object* v_a_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1564_; 
lean_dec_ref(v_h_1538_);
lean_dec_ref(v_e_1524_);
v_a_1557_ = lean_ctor_get(v___x_1546_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1546_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1559_ = v___x_1546_;
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_a_1557_);
lean_dec(v___x_1546_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1562_; 
if (v_isShared_1560_ == 0)
{
v___x_1562_ = v___x_1559_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_a_1557_);
v___x_1562_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
return v___x_1562_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___boxed(lean_object* v_c_1597_, lean_object* v_e_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_){
_start:
{
lean_object* v_res_1611_; 
v_res_1611_ = l_Lean_Meta_Grind_Order_propagateSelfEqTrue(v_c_1597_, v_e_1598_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_);
lean_dec(v_a_1609_);
lean_dec_ref(v_a_1608_);
lean_dec(v_a_1607_);
lean_dec_ref(v_a_1606_);
lean_dec(v_a_1605_);
lean_dec_ref(v_a_1604_);
lean_dec(v_a_1603_);
lean_dec_ref(v_a_1602_);
lean_dec(v_a_1601_);
lean_dec(v_a_1600_);
lean_dec(v_a_1599_);
return v_res_1611_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2(void){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1618_ = lean_box(0);
v___x_1619_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1));
v___x_1620_ = l_Lean_mkConst(v___x_1619_, v___x_1618_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse(lean_object* v_c_1621_, lean_object* v_e_1622_, lean_object* v_u_1623_, lean_object* v_v_1624_, lean_object* v_k_x27_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_){
_start:
{
lean_object* v_h_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___x_1666_; 
v___x_1666_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1623_, v_v_1624_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_);
if (lean_ptr_tag(v___x_1666_) == 0)
{
lean_object* v_a_1667_; lean_object* v___x_1668_; 
v_a_1667_ = lean_ctor_get(v___x_1666_, 0);
lean_inc(v_a_1667_);
lean_dec_ref_known(v___x_1666_, 1);
v___x_1668_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1623_, v_v_1624_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_);
if (lean_ptr_tag(v___x_1668_) == 0)
{
lean_object* v_a_1669_; lean_object* v___x_1670_; 
v_a_1669_ = lean_ctor_get(v___x_1668_, 0);
lean_inc(v_a_1669_);
lean_dec_ref_known(v___x_1668_, 1);
v___x_1670_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1623_, v_a_1626_, v_a_1627_, v_a_1635_);
if (lean_ptr_tag(v___x_1670_) == 0)
{
lean_object* v_a_1671_; lean_object* v___x_1672_; 
v_a_1671_ = lean_ctor_get(v___x_1670_, 0);
lean_inc(v_a_1671_);
lean_dec_ref_known(v___x_1670_, 1);
v___x_1672_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1624_, v_a_1626_, v_a_1627_, v_a_1635_);
if (lean_ptr_tag(v___x_1672_) == 0)
{
lean_object* v_a_1673_; lean_object* v___x_1674_; 
v_a_1673_ = lean_ctor_get(v___x_1672_, 0);
lean_inc(v_a_1673_);
lean_dec_ref_known(v___x_1672_, 1);
v___x_1674_ = l_Lean_Meta_Grind_Order_mkPropagateEqFalseProof(v_a_1671_, v_a_1673_, v_a_1667_, v_a_1669_, v_k_x27_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_);
lean_dec(v_a_1667_);
if (lean_ptr_tag(v___x_1674_) == 0)
{
lean_object* v_h_x3f_1675_; 
v_h_x3f_1675_ = lean_ctor_get(v_c_1621_, 4);
lean_inc(v_h_x3f_1675_);
if (lean_obj_tag(v_h_x3f_1675_) == 1)
{
lean_object* v_a_1676_; lean_object* v_e_1677_; lean_object* v_val_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v_a_1676_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_a_1676_);
lean_dec_ref_known(v___x_1674_, 1);
v_e_1677_ = lean_ctor_get(v_c_1621_, 3);
lean_inc_ref(v_e_1677_);
lean_dec_ref(v_c_1621_);
v_val_1678_ = lean_ctor_get(v_h_x3f_1675_, 0);
lean_inc(v_val_1678_);
lean_dec_ref_known(v_h_x3f_1675_, 1);
v___x_1679_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1622_);
v___x_1680_ = l_Lean_mkApp4(v___x_1679_, v_e_1622_, v_e_1677_, v_val_1678_, v_a_1676_);
v_h_1639_ = v___x_1680_;
v___y_1640_ = v_a_1627_;
v___y_1641_ = v_a_1629_;
v___y_1642_ = v_a_1631_;
v___y_1643_ = v_a_1633_;
v___y_1644_ = v_a_1634_;
v___y_1645_ = v_a_1635_;
v___y_1646_ = v_a_1636_;
goto v___jp_1638_;
}
else
{
lean_object* v_a_1681_; 
lean_dec(v_h_x3f_1675_);
lean_dec_ref(v_c_1621_);
v_a_1681_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_a_1681_);
lean_dec_ref_known(v___x_1674_, 1);
v_h_1639_ = v_a_1681_;
v___y_1640_ = v_a_1627_;
v___y_1641_ = v_a_1629_;
v___y_1642_ = v_a_1631_;
v___y_1643_ = v_a_1633_;
v___y_1644_ = v_a_1634_;
v___y_1645_ = v_a_1635_;
v___y_1646_ = v_a_1636_;
goto v___jp_1638_;
}
}
else
{
lean_object* v_a_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1689_; 
lean_dec_ref(v_e_1622_);
lean_dec_ref(v_c_1621_);
v_a_1682_ = lean_ctor_get(v___x_1674_, 0);
v_isSharedCheck_1689_ = !lean_is_exclusive(v___x_1674_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1684_ = v___x_1674_;
v_isShared_1685_ = v_isSharedCheck_1689_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_a_1682_);
lean_dec(v___x_1674_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1689_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v___x_1687_; 
if (v_isShared_1685_ == 0)
{
v___x_1687_ = v___x_1684_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v_a_1682_);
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
else
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1697_; 
lean_dec(v_a_1671_);
lean_dec(v_a_1669_);
lean_dec(v_a_1667_);
lean_dec_ref(v_e_1622_);
lean_dec_ref(v_c_1621_);
v_a_1690_ = lean_ctor_get(v___x_1672_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1672_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1692_ = v___x_1672_;
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v___x_1672_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1695_; 
if (v_isShared_1693_ == 0)
{
v___x_1695_ = v___x_1692_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_a_1690_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
else
{
lean_object* v_a_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1705_; 
lean_dec(v_a_1669_);
lean_dec(v_a_1667_);
lean_dec_ref(v_e_1622_);
lean_dec_ref(v_c_1621_);
v_a_1698_ = lean_ctor_get(v___x_1670_, 0);
v_isSharedCheck_1705_ = !lean_is_exclusive(v___x_1670_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1700_ = v___x_1670_;
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_a_1698_);
lean_dec(v___x_1670_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1703_; 
if (v_isShared_1701_ == 0)
{
v___x_1703_ = v___x_1700_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_a_1698_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
return v___x_1703_;
}
}
}
}
else
{
lean_object* v_a_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1713_; 
lean_dec(v_a_1667_);
lean_dec_ref(v_e_1622_);
lean_dec_ref(v_c_1621_);
v_a_1706_ = lean_ctor_get(v___x_1668_, 0);
v_isSharedCheck_1713_ = !lean_is_exclusive(v___x_1668_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1708_ = v___x_1668_;
v_isShared_1709_ = v_isSharedCheck_1713_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_a_1706_);
lean_dec(v___x_1668_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1713_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1711_; 
if (v_isShared_1709_ == 0)
{
v___x_1711_ = v___x_1708_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_a_1706_);
v___x_1711_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
return v___x_1711_;
}
}
}
}
else
{
lean_object* v_a_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1721_; 
lean_dec_ref(v_e_1622_);
lean_dec_ref(v_c_1621_);
v_a_1714_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1721_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1716_ = v___x_1666_;
v_isShared_1717_ = v_isSharedCheck_1721_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_a_1714_);
lean_dec(v___x_1666_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1721_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___x_1719_; 
if (v_isShared_1717_ == 0)
{
v___x_1719_ = v___x_1716_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_a_1714_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
}
}
}
v___jp_1638_:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1640_, v___y_1645_);
if (lean_ptr_tag(v___x_1647_) == 0)
{
lean_object* v_a_1648_; lean_object* v_termMapInv_1649_; lean_object* v___x_1650_; 
v_a_1648_ = lean_ctor_get(v___x_1647_, 0);
lean_inc(v_a_1648_);
lean_dec_ref_known(v___x_1647_, 1);
v_termMapInv_1649_ = lean_ctor_get(v_a_1648_, 4);
lean_inc_ref(v_termMapInv_1649_);
lean_dec(v_a_1648_);
v___x_1650_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1649_, v_e_1622_);
lean_dec_ref(v_termMapInv_1649_);
if (lean_obj_tag(v___x_1650_) == 1)
{
lean_object* v_val_1651_; lean_object* v_fst_1652_; lean_object* v_snd_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v_val_1651_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_val_1651_);
lean_dec_ref_known(v___x_1650_, 1);
v_fst_1652_ = lean_ctor_get(v_val_1651_, 0);
lean_inc_n(v_fst_1652_, 2);
v_snd_1653_ = lean_ctor_get(v_val_1651_, 1);
lean_inc(v_snd_1653_);
lean_dec(v_val_1651_);
v___x_1654_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1655_ = l_Lean_mkApp4(v___x_1654_, v_fst_1652_, v_e_1622_, v_snd_1653_, v_h_1639_);
v___x_1656_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1652_, v___x_1655_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
return v___x_1656_;
}
else
{
lean_object* v___x_1657_; 
lean_dec(v___x_1650_);
v___x_1657_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1622_, v_h_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
return v___x_1657_;
}
}
else
{
lean_object* v_a_1658_; lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1665_; 
lean_dec_ref(v_h_1639_);
lean_dec_ref(v_e_1622_);
v_a_1658_ = lean_ctor_get(v___x_1647_, 0);
v_isSharedCheck_1665_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1665_ == 0)
{
v___x_1660_ = v___x_1647_;
v_isShared_1661_ = v_isSharedCheck_1665_;
goto v_resetjp_1659_;
}
else
{
lean_inc(v_a_1658_);
lean_dec(v___x_1647_);
v___x_1660_ = lean_box(0);
v_isShared_1661_ = v_isSharedCheck_1665_;
goto v_resetjp_1659_;
}
v_resetjp_1659_:
{
lean_object* v___x_1663_; 
if (v_isShared_1661_ == 0)
{
v___x_1663_ = v___x_1660_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v_a_1658_);
v___x_1663_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
return v___x_1663_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___boxed(lean_object** _args){
lean_object* v_c_1722_ = _args[0];
lean_object* v_e_1723_ = _args[1];
lean_object* v_u_1724_ = _args[2];
lean_object* v_v_1725_ = _args[3];
lean_object* v_k_x27_1726_ = _args[4];
lean_object* v_a_1727_ = _args[5];
lean_object* v_a_1728_ = _args[6];
lean_object* v_a_1729_ = _args[7];
lean_object* v_a_1730_ = _args[8];
lean_object* v_a_1731_ = _args[9];
lean_object* v_a_1732_ = _args[10];
lean_object* v_a_1733_ = _args[11];
lean_object* v_a_1734_ = _args[12];
lean_object* v_a_1735_ = _args[13];
lean_object* v_a_1736_ = _args[14];
lean_object* v_a_1737_ = _args[15];
lean_object* v_a_1738_ = _args[16];
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1722_, v_e_1723_, v_u_1724_, v_v_1725_, v_k_x27_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_, v_a_1731_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_);
lean_dec(v_a_1737_);
lean_dec_ref(v_a_1736_);
lean_dec(v_a_1735_);
lean_dec_ref(v_a_1734_);
lean_dec(v_a_1733_);
lean_dec_ref(v_a_1732_);
lean_dec(v_a_1731_);
lean_dec_ref(v_a_1730_);
lean_dec(v_a_1729_);
lean_dec(v_a_1728_);
lean_dec(v_a_1727_);
lean_dec_ref(v_k_x27_1726_);
lean_dec(v_v_1725_);
lean_dec(v_u_1724_);
return v_res_1739_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1(void){
_start:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1741_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1742_ = lean_unsigned_to_nat(2u);
v___x_1743_ = lean_unsigned_to_nat(117u);
v___x_1744_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0));
v___x_1745_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1746_ = l_mkPanicMessageWithDecl(v___x_1745_, v___x_1744_, v___x_1743_, v___x_1742_, v___x_1741_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse(lean_object* v_c_1747_, lean_object* v_e_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_){
_start:
{
lean_object* v_h_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v_u_1789_; lean_object* v_v_1790_; lean_object* v_e_1791_; lean_object* v_h_x3f_1792_; lean_object* v___x_1793_; 
v_u_1789_ = lean_ctor_get(v_c_1747_, 0);
v_v_1790_ = lean_ctor_get(v_c_1747_, 1);
v_e_1791_ = lean_ctor_get(v_c_1747_, 3);
lean_inc_ref(v_e_1791_);
v_h_x3f_1792_ = lean_ctor_get(v_c_1747_, 4);
lean_inc(v_h_x3f_1792_);
v___x_1793_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1789_, v_a_1749_, v_a_1750_, v_a_1758_);
if (lean_ptr_tag(v___x_1793_) == 0)
{
lean_object* v_a_1794_; uint8_t v___x_1795_; 
v_a_1794_ = lean_ctor_get(v___x_1793_, 0);
lean_inc(v_a_1794_);
lean_dec_ref_known(v___x_1793_, 1);
v___x_1795_ = lean_nat_dec_eq(v_u_1789_, v_v_1790_);
if (v___x_1795_ == 0)
{
lean_object* v___x_1796_; lean_object* v___x_1797_; 
lean_dec(v_a_1794_);
lean_dec(v_h_x3f_1792_);
lean_dec_ref(v_e_1791_);
lean_dec_ref(v_e_1748_);
lean_dec_ref(v_c_1747_);
v___x_1796_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1, &l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1);
v___x_1797_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1796_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_);
return v___x_1797_;
}
else
{
lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1798_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1747_);
lean_dec_ref(v_c_1747_);
v___x_1799_ = l_Lean_Meta_Grind_Order_mkPropagateSelfEqFalseProof(v_a_1794_, v___x_1798_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_);
lean_dec_ref(v___x_1798_);
if (lean_ptr_tag(v___x_1799_) == 0)
{
if (lean_obj_tag(v_h_x3f_1792_) == 1)
{
lean_object* v_a_1800_; lean_object* v_val_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v_a_1800_ = lean_ctor_get(v___x_1799_, 0);
lean_inc(v_a_1800_);
lean_dec_ref_known(v___x_1799_, 1);
v_val_1801_ = lean_ctor_get(v_h_x3f_1792_, 0);
lean_inc(v_val_1801_);
lean_dec_ref_known(v_h_x3f_1792_, 1);
v___x_1802_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1748_);
v___x_1803_ = l_Lean_mkApp4(v___x_1802_, v_e_1748_, v_e_1791_, v_val_1801_, v_a_1800_);
v_h_1762_ = v___x_1803_;
v___y_1763_ = v_a_1750_;
v___y_1764_ = v_a_1752_;
v___y_1765_ = v_a_1754_;
v___y_1766_ = v_a_1756_;
v___y_1767_ = v_a_1757_;
v___y_1768_ = v_a_1758_;
v___y_1769_ = v_a_1759_;
goto v___jp_1761_;
}
else
{
lean_object* v_a_1804_; 
lean_dec(v_h_x3f_1792_);
lean_dec_ref(v_e_1791_);
v_a_1804_ = lean_ctor_get(v___x_1799_, 0);
lean_inc(v_a_1804_);
lean_dec_ref_known(v___x_1799_, 1);
v_h_1762_ = v_a_1804_;
v___y_1763_ = v_a_1750_;
v___y_1764_ = v_a_1752_;
v___y_1765_ = v_a_1754_;
v___y_1766_ = v_a_1756_;
v___y_1767_ = v_a_1757_;
v___y_1768_ = v_a_1758_;
v___y_1769_ = v_a_1759_;
goto v___jp_1761_;
}
}
else
{
lean_object* v_a_1805_; lean_object* v___x_1807_; uint8_t v_isShared_1808_; uint8_t v_isSharedCheck_1812_; 
lean_dec(v_h_x3f_1792_);
lean_dec_ref(v_e_1791_);
lean_dec_ref(v_e_1748_);
v_a_1805_ = lean_ctor_get(v___x_1799_, 0);
v_isSharedCheck_1812_ = !lean_is_exclusive(v___x_1799_);
if (v_isSharedCheck_1812_ == 0)
{
v___x_1807_ = v___x_1799_;
v_isShared_1808_ = v_isSharedCheck_1812_;
goto v_resetjp_1806_;
}
else
{
lean_inc(v_a_1805_);
lean_dec(v___x_1799_);
v___x_1807_ = lean_box(0);
v_isShared_1808_ = v_isSharedCheck_1812_;
goto v_resetjp_1806_;
}
v_resetjp_1806_:
{
lean_object* v___x_1810_; 
if (v_isShared_1808_ == 0)
{
v___x_1810_ = v___x_1807_;
goto v_reusejp_1809_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v_a_1805_);
v___x_1810_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1809_;
}
v_reusejp_1809_:
{
return v___x_1810_;
}
}
}
}
}
else
{
lean_object* v_a_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1820_; 
lean_dec(v_h_x3f_1792_);
lean_dec_ref(v_e_1791_);
lean_dec_ref(v_e_1748_);
lean_dec_ref(v_c_1747_);
v_a_1813_ = lean_ctor_get(v___x_1793_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___x_1793_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1815_ = v___x_1793_;
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_a_1813_);
lean_dec(v___x_1793_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1818_; 
if (v_isShared_1816_ == 0)
{
v___x_1818_ = v___x_1815_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v_a_1813_);
v___x_1818_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
return v___x_1818_;
}
}
}
v___jp_1761_:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1763_, v___y_1768_);
if (lean_ptr_tag(v___x_1770_) == 0)
{
lean_object* v_a_1771_; lean_object* v_termMapInv_1772_; lean_object* v___x_1773_; 
v_a_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_a_1771_);
lean_dec_ref_known(v___x_1770_, 1);
v_termMapInv_1772_ = lean_ctor_get(v_a_1771_, 4);
lean_inc_ref(v_termMapInv_1772_);
lean_dec(v_a_1771_);
v___x_1773_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1772_, v_e_1748_);
lean_dec_ref(v_termMapInv_1772_);
if (lean_obj_tag(v___x_1773_) == 1)
{
lean_object* v_val_1774_; lean_object* v_fst_1775_; lean_object* v_snd_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v_val_1774_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_val_1774_);
lean_dec_ref_known(v___x_1773_, 1);
v_fst_1775_ = lean_ctor_get(v_val_1774_, 0);
lean_inc_n(v_fst_1775_, 2);
v_snd_1776_ = lean_ctor_get(v_val_1774_, 1);
lean_inc(v_snd_1776_);
lean_dec(v_val_1774_);
v___x_1777_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1778_ = l_Lean_mkApp4(v___x_1777_, v_fst_1775_, v_e_1748_, v_snd_1776_, v_h_1762_);
v___x_1779_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1775_, v___x_1778_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
return v___x_1779_;
}
else
{
lean_object* v___x_1780_; 
lean_dec(v___x_1773_);
v___x_1780_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1748_, v_h_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
return v___x_1780_;
}
}
else
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1788_; 
lean_dec_ref(v_h_1762_);
lean_dec_ref(v_e_1748_);
v_a_1781_ = lean_ctor_get(v___x_1770_, 0);
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1770_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1783_ = v___x_1770_;
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v___x_1770_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1786_; 
if (v_isShared_1784_ == 0)
{
v___x_1786_ = v___x_1783_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_a_1781_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___boxed(lean_object* v_c_1821_, lean_object* v_e_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = l_Lean_Meta_Grind_Order_propagateSelfEqFalse(v_c_1821_, v_e_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_);
lean_dec(v_a_1833_);
lean_dec_ref(v_a_1832_);
lean_dec(v_a_1831_);
lean_dec_ref(v_a_1830_);
lean_dec(v_a_1829_);
lean_dec_ref(v_a_1828_);
lean_dec(v_a_1827_);
lean_dec_ref(v_a_1826_);
lean_dec(v_a_1825_);
lean_dec(v_a_1824_);
lean_dec(v_a_1823_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(lean_object* v_e_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_){
_start:
{
lean_object* v___x_1840_; 
v___x_1840_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_1837_, v_a_1838_);
if (lean_ptr_tag(v___x_1840_) == 0)
{
lean_object* v_a_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1850_; 
v_a_1841_ = lean_ctor_get(v___x_1840_, 0);
v_isSharedCheck_1850_ = !lean_is_exclusive(v___x_1840_);
if (v_isSharedCheck_1850_ == 0)
{
v___x_1843_ = v___x_1840_;
v_isShared_1844_ = v_isSharedCheck_1850_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_a_1841_);
lean_dec(v___x_1840_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1850_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v_termMapInv_1845_; lean_object* v___x_1846_; lean_object* v___x_1848_; 
v_termMapInv_1845_ = lean_ctor_get(v_a_1841_, 4);
lean_inc_ref(v_termMapInv_1845_);
lean_dec(v_a_1841_);
v___x_1846_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1845_, v_e_1836_);
lean_dec_ref(v_termMapInv_1845_);
if (v_isShared_1844_ == 0)
{
lean_ctor_set(v___x_1843_, 0, v___x_1846_);
v___x_1848_ = v___x_1843_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v___x_1846_);
v___x_1848_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
return v___x_1848_;
}
}
}
else
{
lean_object* v_a_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1858_; 
v_a_1851_ = lean_ctor_get(v___x_1840_, 0);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1840_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1853_ = v___x_1840_;
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_a_1851_);
lean_dec(v___x_1840_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1856_; 
if (v_isShared_1854_ == 0)
{
v___x_1856_ = v___x_1853_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_a_1851_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg___boxed(lean_object* v_e_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1859_, v_a_1860_, v_a_1861_);
lean_dec_ref(v_a_1861_);
lean_dec(v_a_1860_);
lean_dec_ref(v_e_1859_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(lean_object* v_e_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_){
_start:
{
lean_object* v___x_1876_; 
v___x_1876_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1864_, v_a_1865_, v_a_1873_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___boxed(lean_object* v_e_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_){
_start:
{
lean_object* v_res_1889_; 
v_res_1889_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(v_e_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_);
lean_dec(v_a_1887_);
lean_dec_ref(v_a_1886_);
lean_dec(v_a_1885_);
lean_dec_ref(v_a_1884_);
lean_dec(v_a_1883_);
lean_dec_ref(v_a_1882_);
lean_dec(v_a_1881_);
lean_dec_ref(v_a_1880_);
lean_dec(v_a_1879_);
lean_dec(v_a_1878_);
lean_dec_ref(v_e_1877_);
return v_res_1889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___lam__0(lean_object* v_s_1890_){
_start:
{
lean_object* v_id_1891_; lean_object* v_nodes_1892_; lean_object* v_nodeMap_1893_; lean_object* v_cnstrs_1894_; lean_object* v_cnstrsOf_1895_; lean_object* v_cnstrPeers_1896_; lean_object* v_zero_x3f_1897_; lean_object* v_fixed_1898_; lean_object* v_sources_1899_; lean_object* v_targets_1900_; lean_object* v_proofs_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1909_; 
v_id_1891_ = lean_ctor_get(v_s_1890_, 0);
v_nodes_1892_ = lean_ctor_get(v_s_1890_, 1);
v_nodeMap_1893_ = lean_ctor_get(v_s_1890_, 2);
v_cnstrs_1894_ = lean_ctor_get(v_s_1890_, 3);
v_cnstrsOf_1895_ = lean_ctor_get(v_s_1890_, 4);
v_cnstrPeers_1896_ = lean_ctor_get(v_s_1890_, 5);
v_zero_x3f_1897_ = lean_ctor_get(v_s_1890_, 6);
v_fixed_1898_ = lean_ctor_get(v_s_1890_, 7);
v_sources_1899_ = lean_ctor_get(v_s_1890_, 8);
v_targets_1900_ = lean_ctor_get(v_s_1890_, 9);
v_proofs_1901_ = lean_ctor_get(v_s_1890_, 10);
v_isSharedCheck_1909_ = !lean_is_exclusive(v_s_1890_);
if (v_isSharedCheck_1909_ == 0)
{
lean_object* v_unused_1910_; 
v_unused_1910_ = lean_ctor_get(v_s_1890_, 11);
lean_dec(v_unused_1910_);
v___x_1903_ = v_s_1890_;
v_isShared_1904_ = v_isSharedCheck_1909_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_proofs_1901_);
lean_inc(v_targets_1900_);
lean_inc(v_sources_1899_);
lean_inc(v_fixed_1898_);
lean_inc(v_zero_x3f_1897_);
lean_inc(v_cnstrPeers_1896_);
lean_inc(v_cnstrsOf_1895_);
lean_inc(v_cnstrs_1894_);
lean_inc(v_nodeMap_1893_);
lean_inc(v_nodes_1892_);
lean_inc(v_id_1891_);
lean_dec(v_s_1890_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1909_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; lean_object* v___x_1907_; 
v___x_1905_ = lean_box(0);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 11, v___x_1905_);
v___x_1907_ = v___x_1903_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_id_1891_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_nodes_1892_);
lean_ctor_set(v_reuseFailAlloc_1908_, 2, v_nodeMap_1893_);
lean_ctor_set(v_reuseFailAlloc_1908_, 3, v_cnstrs_1894_);
lean_ctor_set(v_reuseFailAlloc_1908_, 4, v_cnstrsOf_1895_);
lean_ctor_set(v_reuseFailAlloc_1908_, 5, v_cnstrPeers_1896_);
lean_ctor_set(v_reuseFailAlloc_1908_, 6, v_zero_x3f_1897_);
lean_ctor_set(v_reuseFailAlloc_1908_, 7, v_fixed_1898_);
lean_ctor_set(v_reuseFailAlloc_1908_, 8, v_sources_1899_);
lean_ctor_set(v_reuseFailAlloc_1908_, 9, v_targets_1900_);
lean_ctor_set(v_reuseFailAlloc_1908_, 10, v_proofs_1901_);
lean_ctor_set(v_reuseFailAlloc_1908_, 11, v___x_1905_);
v___x_1907_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
return v___x_1907_;
}
}
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1917_ = lean_box(0);
v___x_1918_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1));
v___x_1919_ = l_Lean_mkConst(v___x_1918_, v___x_1917_);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(lean_object* v_as_x27_1920_, lean_object* v_b_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
if (!lean_is_scalar(v_as_x27_1920_))
{
lean_object* v_head_1935_; lean_object* v_tail_1936_; lean_object* v___x_1937_; 
v_head_1935_ = lean_ctor_get(v_as_x27_1920_, 0);
v_tail_1936_ = lean_ctor_get(v_as_x27_1920_, 1);
v___x_1937_ = lean_box(0);
switch(lean_obj_tag(v_head_1935_))
{
case 0:
{
lean_object* v_c_1938_; lean_object* v_e_1939_; lean_object* v_u_1940_; lean_object* v_v_1941_; lean_object* v_k_x27_1942_; lean_object* v___x_1943_; 
v_c_1938_ = lean_ctor_get(v_head_1935_, 0);
v_e_1939_ = lean_ctor_get(v_head_1935_, 1);
v_u_1940_ = lean_ctor_get(v_head_1935_, 2);
v_v_1941_ = lean_ctor_get(v_head_1935_, 3);
v_k_x27_1942_ = lean_ctor_get(v_head_1935_, 4);
lean_inc_ref(v_e_1939_);
lean_inc_ref(v_c_1938_);
v___x_1943_ = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1938_, v_e_1939_, v_u_1940_, v_v_1941_, v_k_x27_1942_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
if (lean_ptr_tag(v___x_1943_) == 0)
{
lean_dec_ref_known(v___x_1943_, 1);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
else
{
return v___x_1943_;
}
}
case 1:
{
lean_object* v_c_1945_; lean_object* v_e_1946_; lean_object* v_u_1947_; lean_object* v_v_1948_; lean_object* v_k_x27_1949_; lean_object* v___x_1950_; 
v_c_1945_ = lean_ctor_get(v_head_1935_, 0);
v_e_1946_ = lean_ctor_get(v_head_1935_, 1);
v_u_1947_ = lean_ctor_get(v_head_1935_, 2);
v_v_1948_ = lean_ctor_get(v_head_1935_, 3);
v_k_x27_1949_ = lean_ctor_get(v_head_1935_, 4);
lean_inc_ref(v_e_1946_);
lean_inc_ref(v_c_1945_);
v___x_1950_ = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1945_, v_e_1946_, v_u_1947_, v_v_1948_, v_k_x27_1949_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
if (lean_ptr_tag(v___x_1950_) == 0)
{
lean_dec_ref_known(v___x_1950_, 1);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
else
{
return v___x_1950_;
}
}
case 2:
{
lean_object* v_u_1952_; lean_object* v_v_1953_; lean_object* v___x_1954_; 
v_u_1952_ = lean_ctor_get(v_head_1935_, 0);
v_v_1953_ = lean_ctor_get(v_head_1935_, 1);
v___x_1954_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1952_, v___y_1922_, v___y_1923_, v___y_1931_);
if (lean_ptr_tag(v___x_1954_) == 0)
{
lean_object* v_a_1955_; lean_object* v___x_1956_; 
v_a_1955_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_a_1955_);
lean_dec_ref_known(v___x_1954_, 1);
v___x_1956_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1953_, v___y_1922_, v___y_1923_, v___y_1931_);
if (lean_ptr_tag(v___x_1956_) == 0)
{
lean_object* v_a_1957_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v___y_1964_; lean_object* v___y_1965_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___x_2082_; 
v_a_1957_ = lean_ctor_get(v___x_1956_, 0);
lean_inc(v_a_1957_);
lean_dec_ref_known(v___x_1956_, 1);
v___x_2082_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_1955_, v___y_1923_);
if (lean_ptr_tag(v___x_2082_) == 0)
{
lean_object* v_a_2083_; uint8_t v___x_2084_; 
v_a_2083_ = lean_ctor_get(v___x_2082_, 0);
lean_inc(v_a_2083_);
lean_dec_ref_known(v___x_2082_, 1);
v___x_2084_ = lean_unbox(v_a_2083_);
lean_dec(v_a_2083_);
if (v___x_2084_ == 0)
{
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
v___y_1964_ = v___y_1927_;
v___y_1965_ = v___y_1928_;
v___y_1966_ = v___y_1929_;
v___y_1967_ = v___y_1930_;
v___y_1968_ = v___y_1931_;
v___y_1969_ = v___y_1932_;
goto v___jp_1958_;
}
else
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_1957_, v___y_1923_);
if (lean_ptr_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; uint8_t v___x_2087_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_a_2086_);
lean_dec_ref_known(v___x_2085_, 1);
v___x_2087_ = lean_unbox(v_a_2086_);
lean_dec(v_a_2086_);
if (v___x_2087_ == 0)
{
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
v___y_1964_ = v___y_1927_;
v___y_1965_ = v___y_1928_;
v___y_1966_ = v___y_1929_;
v___y_1967_ = v___y_1930_;
v___y_1968_ = v___y_1931_;
v___y_1969_ = v___y_1932_;
goto v___jp_1958_;
}
else
{
lean_object* v___x_2088_; 
v___x_2088_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_1955_, v_a_1957_, v___y_1923_);
if (lean_ptr_tag(v___x_2088_) == 0)
{
lean_object* v_a_2089_; uint8_t v___x_2090_; 
v_a_2089_ = lean_ctor_get(v___x_2088_, 0);
lean_inc(v_a_2089_);
lean_dec_ref_known(v___x_2088_, 1);
v___x_2090_ = lean_unbox(v_a_2089_);
if (v___x_2090_ == 0)
{
lean_object* v___x_2091_; 
v___x_2091_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1952_, v_v_1953_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
if (lean_ptr_tag(v___x_2091_) == 0)
{
lean_object* v_a_2092_; lean_object* v___x_2093_; 
v_a_2092_ = lean_ctor_get(v___x_2091_, 0);
lean_inc(v_a_2092_);
lean_dec_ref_known(v___x_2091_, 1);
v___x_2093_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1953_, v_u_1952_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
if (lean_ptr_tag(v___x_2093_) == 0)
{
lean_object* v_a_2094_; lean_object* v___x_2095_; 
v_a_2094_ = lean_ctor_get(v___x_2093_, 0);
lean_inc(v_a_2094_);
lean_dec_ref_known(v___x_2093_, 1);
lean_inc(v_a_1957_);
lean_inc(v_a_1955_);
v___x_2095_ = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v_a_1955_, v_a_1957_, v_a_2092_, v_a_2094_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
if (lean_ptr_tag(v___x_2095_) == 0)
{
lean_object* v_a_2096_; uint8_t v___x_2097_; lean_object* v___x_2098_; 
v_a_2096_ = lean_ctor_get(v___x_2095_, 0);
lean_inc(v_a_2096_);
lean_dec_ref_known(v___x_2095_, 1);
v___x_2097_ = lean_unbox(v_a_2089_);
lean_dec(v_a_2089_);
lean_inc(v_a_1957_);
lean_inc(v_a_1955_);
v___x_2098_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_a_1955_, v_a_1957_, v_a_2096_, v___x_2097_, v___y_1923_, v___y_1925_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
if (lean_ptr_tag(v___x_2098_) == 0)
{
lean_dec_ref_known(v___x_2098_, 1);
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
v___y_1964_ = v___y_1927_;
v___y_1965_ = v___y_1928_;
v___y_1966_ = v___y_1929_;
v___y_1967_ = v___y_1930_;
v___y_1968_ = v___y_1931_;
v___y_1969_ = v___y_1932_;
goto v___jp_1958_;
}
else
{
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
return v___x_2098_;
}
}
else
{
lean_object* v_a_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2106_; 
lean_dec(v_a_2089_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2099_ = lean_ctor_get(v___x_2095_, 0);
v_isSharedCheck_2106_ = !lean_is_exclusive(v___x_2095_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2101_ = v___x_2095_;
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_a_2099_);
lean_dec(v___x_2095_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
lean_object* v___x_2104_; 
if (v_isShared_2102_ == 0)
{
v___x_2104_ = v___x_2101_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_a_2099_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
}
}
else
{
lean_object* v_a_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2114_; 
lean_dec(v_a_2092_);
lean_dec(v_a_2089_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2107_ = lean_ctor_get(v___x_2093_, 0);
v_isSharedCheck_2114_ = !lean_is_exclusive(v___x_2093_);
if (v_isSharedCheck_2114_ == 0)
{
v___x_2109_ = v___x_2093_;
v_isShared_2110_ = v_isSharedCheck_2114_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_a_2107_);
lean_dec(v___x_2093_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2114_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v___x_2112_; 
if (v_isShared_2110_ == 0)
{
v___x_2112_ = v___x_2109_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v_a_2107_);
v___x_2112_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
return v___x_2112_;
}
}
}
}
else
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2122_; 
lean_dec(v_a_2089_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2115_ = lean_ctor_get(v___x_2091_, 0);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2091_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2117_ = v___x_2091_;
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2091_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2122_;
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
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_a_2115_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
else
{
lean_dec(v_a_2089_);
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
v___y_1964_ = v___y_1927_;
v___y_1965_ = v___y_1928_;
v___y_1966_ = v___y_1929_;
v___y_1967_ = v___y_1930_;
v___y_1968_ = v___y_1931_;
v___y_1969_ = v___y_1932_;
goto v___jp_1958_;
}
}
else
{
lean_object* v_a_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2130_; 
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2123_ = lean_ctor_get(v___x_2088_, 0);
v_isSharedCheck_2130_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_2125_ = v___x_2088_;
v_isShared_2126_ = v_isSharedCheck_2130_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_a_2123_);
lean_dec(v___x_2088_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2130_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2128_; 
if (v_isShared_2126_ == 0)
{
v___x_2128_ = v___x_2125_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_a_2123_);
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
lean_object* v_a_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2138_; 
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2131_ = lean_ctor_get(v___x_2085_, 0);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_2085_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2133_ = v___x_2085_;
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_a_2131_);
lean_dec(v___x_2085_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v___x_2136_; 
if (v_isShared_2134_ == 0)
{
v___x_2136_ = v___x_2133_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_a_2131_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
}
else
{
lean_object* v_a_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2146_; 
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2139_ = lean_ctor_get(v___x_2082_, 0);
v_isSharedCheck_2146_ = !lean_is_exclusive(v___x_2082_);
if (v_isSharedCheck_2146_ == 0)
{
v___x_2141_ = v___x_2082_;
v_isShared_2142_ = v_isSharedCheck_2146_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_a_2139_);
lean_dec(v___x_2082_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2146_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2144_; 
if (v_isShared_2142_ == 0)
{
v___x_2144_ = v___x_2141_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v_a_2139_);
v___x_2144_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
return v___x_2144_;
}
}
}
v___jp_1958_:
{
lean_object* v___x_1970_; 
v___x_1970_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_a_1955_, v___y_1960_, v___y_1968_);
if (lean_ptr_tag(v___x_1970_) == 0)
{
lean_object* v_a_1971_; 
v_a_1971_ = lean_ctor_get(v___x_1970_, 0);
lean_inc(v_a_1971_);
lean_dec_ref_known(v___x_1970_, 1);
if (lean_obj_tag(v_a_1971_) == 1)
{
lean_object* v_val_1972_; lean_object* v_fst_1973_; lean_object* v_snd_1974_; lean_object* v___x_1975_; 
v_val_1972_ = lean_ctor_get(v_a_1971_, 0);
lean_inc(v_val_1972_);
lean_dec_ref_known(v_a_1971_, 1);
v_fst_1973_ = lean_ctor_get(v_val_1972_, 0);
lean_inc(v_fst_1973_);
v_snd_1974_ = lean_ctor_get(v_val_1972_, 1);
lean_inc(v_snd_1974_);
lean_dec(v_val_1972_);
v___x_1975_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_a_1957_, v___y_1960_, v___y_1968_);
if (lean_ptr_tag(v___x_1975_) == 0)
{
lean_object* v_a_1976_; 
v_a_1976_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_1976_);
lean_dec_ref_known(v___x_1975_, 1);
if (lean_obj_tag(v_a_1976_) == 1)
{
lean_object* v_val_1977_; lean_object* v_fst_1978_; lean_object* v_snd_1979_; lean_object* v___x_1980_; 
v_val_1977_ = lean_ctor_get(v_a_1976_, 0);
lean_inc(v_val_1977_);
lean_dec_ref_known(v_a_1976_, 1);
v_fst_1978_ = lean_ctor_get(v_val_1977_, 0);
lean_inc(v_fst_1978_);
v_snd_1979_ = lean_ctor_get(v_val_1977_, 1);
lean_inc(v_snd_1979_);
lean_dec(v_val_1977_);
v___x_1980_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1973_, v___y_1960_);
if (lean_ptr_tag(v___x_1980_) == 0)
{
lean_object* v_a_1981_; uint8_t v___x_1982_; 
v_a_1981_ = lean_ctor_get(v___x_1980_, 0);
lean_inc(v_a_1981_);
lean_dec_ref_known(v___x_1980_, 1);
v___x_1982_ = lean_unbox(v_a_1981_);
lean_dec(v_a_1981_);
if (v___x_1982_ == 0)
{
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
else
{
lean_object* v___x_1984_; 
v___x_1984_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1978_, v___y_1960_);
if (lean_ptr_tag(v___x_1984_) == 0)
{
lean_object* v_a_1985_; uint8_t v___x_1986_; 
v_a_1985_ = lean_ctor_get(v___x_1984_, 0);
lean_inc(v_a_1985_);
lean_dec_ref_known(v___x_1984_, 1);
v___x_1986_ = lean_unbox(v_a_1985_);
lean_dec(v_a_1985_);
if (v___x_1986_ == 0)
{
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
else
{
lean_object* v___x_1988_; 
v___x_1988_ = l_Lean_Meta_Grind_isEqv___redArg(v_fst_1973_, v_fst_1978_, v___y_1960_);
if (lean_ptr_tag(v___x_1988_) == 0)
{
lean_object* v_a_1989_; uint8_t v___x_1990_; 
v_a_1989_ = lean_ctor_get(v___x_1988_, 0);
lean_inc(v_a_1989_);
lean_dec_ref_known(v___x_1988_, 1);
v___x_1990_ = lean_unbox(v_a_1989_);
if (v___x_1990_ == 0)
{
lean_object* v___x_1991_; 
v___x_1991_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1952_, v_v_1953_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
if (lean_ptr_tag(v___x_1991_) == 0)
{
lean_object* v_a_1992_; lean_object* v___x_1993_; 
v_a_1992_ = lean_ctor_get(v___x_1991_, 0);
lean_inc(v_a_1992_);
lean_dec_ref_known(v___x_1991_, 1);
v___x_1993_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1953_, v_u_1952_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
if (lean_ptr_tag(v___x_1993_) == 0)
{
lean_object* v_a_1994_; lean_object* v___x_1995_; 
v_a_1994_ = lean_ctor_get(v___x_1993_, 0);
lean_inc(v_a_1994_);
lean_dec_ref_known(v___x_1993_, 1);
lean_inc(v_a_1957_);
lean_inc(v_a_1955_);
v___x_1995_ = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v_a_1955_, v_a_1957_, v_a_1992_, v_a_1994_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
if (lean_ptr_tag(v___x_1995_) == 0)
{
lean_object* v_a_1996_; lean_object* v___x_1997_; 
v_a_1996_ = lean_ctor_get(v___x_1995_, 0);
lean_inc(v_a_1996_);
lean_dec_ref_known(v___x_1995_, 1);
lean_inc(v_a_1955_);
v___x_1997_ = lean_infer_type(v_a_1955_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
if (lean_ptr_tag(v___x_1997_) == 0)
{
lean_object* v_a_1998_; lean_object* v___x_1999_; uint8_t v___x_2000_; 
v_a_1998_ = lean_ctor_get(v___x_1997_, 0);
lean_inc(v_a_1998_);
lean_dec_ref_known(v___x_1997_, 1);
v___x_1999_ = l_Lean_Int_mkType;
v___x_2000_ = lean_expr_eqv(v_a_1998_, v___x_1999_);
lean_dec(v_a_1998_);
if (v___x_2000_ == 0)
{
lean_dec(v_a_1996_);
lean_dec(v_a_1989_);
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
else
{
lean_object* v___x_2002_; lean_object* v___x_2003_; uint8_t v___x_2004_; lean_object* v___x_2005_; 
v___x_2002_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2);
lean_inc(v_fst_1978_);
lean_inc(v_fst_1973_);
v___x_2003_ = l_Lean_mkApp7(v___x_2002_, v_fst_1973_, v_fst_1978_, v_a_1955_, v_a_1957_, v_snd_1974_, v_snd_1979_, v_a_1996_);
v___x_2004_ = lean_unbox(v_a_1989_);
lean_dec(v_a_1989_);
v___x_2005_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_fst_1973_, v_fst_1978_, v___x_2003_, v___x_2004_, v___y_1960_, v___y_1962_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
if (lean_ptr_tag(v___x_2005_) == 0)
{
lean_dec_ref_known(v___x_2005_, 1);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
else
{
return v___x_2005_;
}
}
}
else
{
lean_object* v_a_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2014_; 
lean_dec(v_a_1996_);
lean_dec(v_a_1989_);
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2007_ = lean_ctor_get(v___x_1997_, 0);
v_isSharedCheck_2014_ = !lean_is_exclusive(v___x_1997_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_2009_ = v___x_1997_;
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_a_2007_);
lean_dec(v___x_1997_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2014_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2012_; 
if (v_isShared_2010_ == 0)
{
v___x_2012_ = v___x_2009_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_a_2007_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
}
else
{
lean_object* v_a_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2022_; 
lean_dec(v_a_1989_);
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2015_ = lean_ctor_get(v___x_1995_, 0);
v_isSharedCheck_2022_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2017_ = v___x_1995_;
v_isShared_2018_ = v_isSharedCheck_2022_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_a_2015_);
lean_dec(v___x_1995_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2022_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2020_; 
if (v_isShared_2018_ == 0)
{
v___x_2020_ = v___x_2017_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v_a_2015_);
v___x_2020_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
return v___x_2020_;
}
}
}
}
else
{
lean_object* v_a_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2030_; 
lean_dec(v_a_1992_);
lean_dec(v_a_1989_);
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2023_ = lean_ctor_get(v___x_1993_, 0);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2025_ = v___x_1993_;
v_isShared_2026_ = v_isSharedCheck_2030_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_a_2023_);
lean_dec(v___x_1993_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2030_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___x_2028_; 
if (v_isShared_2026_ == 0)
{
v___x_2028_ = v___x_2025_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_a_2023_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
return v___x_2028_;
}
}
}
}
else
{
lean_object* v_a_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2038_; 
lean_dec(v_a_1989_);
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2031_ = lean_ctor_get(v___x_1991_, 0);
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_1991_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2033_ = v___x_1991_;
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_a_2031_);
lean_dec(v___x_1991_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2036_; 
if (v_isShared_2034_ == 0)
{
v___x_2036_ = v___x_2033_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_a_2031_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
}
}
else
{
lean_dec(v_a_1989_);
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
}
else
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2047_; 
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2040_ = lean_ctor_get(v___x_1988_, 0);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_1988_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2042_ = v___x_1988_;
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_1988_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2045_; 
if (v_isShared_2043_ == 0)
{
v___x_2045_ = v___x_2042_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_a_2040_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
}
}
}
else
{
lean_object* v_a_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2055_; 
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2048_ = lean_ctor_get(v___x_1984_, 0);
v_isSharedCheck_2055_ = !lean_is_exclusive(v___x_1984_);
if (v_isSharedCheck_2055_ == 0)
{
v___x_2050_ = v___x_1984_;
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_a_2048_);
lean_dec(v___x_1984_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2055_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___x_2053_; 
if (v_isShared_2051_ == 0)
{
v___x_2053_ = v___x_2050_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v_a_2048_);
v___x_2053_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
return v___x_2053_;
}
}
}
}
}
else
{
lean_object* v_a_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2063_; 
lean_dec(v_snd_1979_);
lean_dec(v_fst_1978_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2056_ = lean_ctor_get(v___x_1980_, 0);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___x_1980_);
if (v_isSharedCheck_2063_ == 0)
{
v___x_2058_ = v___x_1980_;
v_isShared_2059_ = v_isSharedCheck_2063_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_a_2056_);
lean_dec(v___x_1980_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2063_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___x_2061_; 
if (v_isShared_2059_ == 0)
{
v___x_2061_ = v___x_2058_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_a_2056_);
v___x_2061_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
return v___x_2061_;
}
}
}
}
else
{
lean_dec(v_a_1976_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
}
else
{
lean_object* v_a_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2072_; 
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2065_ = lean_ctor_get(v___x_1975_, 0);
v_isSharedCheck_2072_ = !lean_is_exclusive(v___x_1975_);
if (v_isSharedCheck_2072_ == 0)
{
v___x_2067_ = v___x_1975_;
v_isShared_2068_ = v_isSharedCheck_2072_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_a_2065_);
lean_dec(v___x_1975_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2072_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___x_2070_; 
if (v_isShared_2068_ == 0)
{
v___x_2070_ = v___x_2067_;
goto v_reusejp_2069_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v_a_2065_);
v___x_2070_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2069_;
}
v_reusejp_2069_:
{
return v___x_2070_;
}
}
}
}
else
{
lean_dec(v_a_1971_);
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_as_x27_1920_ = v_tail_1936_;
v_b_1921_ = v___x_1937_;
goto _start;
}
}
else
{
lean_object* v_a_2074_; lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2081_; 
lean_dec(v_a_1957_);
lean_dec(v_a_1955_);
v_a_2074_ = lean_ctor_get(v___x_1970_, 0);
v_isSharedCheck_2081_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2076_ = v___x_1970_;
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
else
{
lean_inc(v_a_2074_);
lean_dec(v___x_1970_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2081_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v___x_2079_; 
if (v_isShared_2077_ == 0)
{
v___x_2079_ = v___x_2076_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v_a_2074_);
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
else
{
lean_object* v_a_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2154_; 
lean_dec(v_a_1955_);
v_a_2147_ = lean_ctor_get(v___x_1956_, 0);
v_isSharedCheck_2154_ = !lean_is_exclusive(v___x_1956_);
if (v_isSharedCheck_2154_ == 0)
{
v___x_2149_ = v___x_1956_;
v_isShared_2150_ = v_isSharedCheck_2154_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_a_2147_);
lean_dec(v___x_1956_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2154_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v___x_2152_; 
if (v_isShared_2150_ == 0)
{
v___x_2152_ = v___x_2149_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v_a_2147_);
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
else
{
lean_object* v_a_2155_; lean_object* v___x_2157_; uint8_t v_isShared_2158_; uint8_t v_isSharedCheck_2162_; 
v_a_2155_ = lean_ctor_get(v___x_1954_, 0);
v_isSharedCheck_2162_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_2162_ == 0)
{
v___x_2157_ = v___x_1954_;
v_isShared_2158_ = v_isSharedCheck_2162_;
goto v_resetjp_2156_;
}
else
{
lean_inc(v_a_2155_);
lean_dec(v___x_1954_);
v___x_2157_ = lean_box(0);
v_isShared_2158_ = v_isSharedCheck_2162_;
goto v_resetjp_2156_;
}
v_resetjp_2156_:
{
lean_object* v___x_2160_; 
if (v_isShared_2158_ == 0)
{
v___x_2160_ = v___x_2157_;
goto v_reusejp_2159_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v_a_2155_);
v___x_2160_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2159_;
}
v_reusejp_2159_:
{
return v___x_2160_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1934_; 
v___x_1934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1934_, 0, v_b_1921_);
return v___x_1934_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___boxed(lean_object* v_as_x27_2163_, lean_object* v_b_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
lean_object* v_res_2177_; 
v_res_2177_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_2163_, v_b_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec(v___y_2165_);
lean_dec(v_as_x27_2163_);
return v_res_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_){
_start:
{
lean_object* v___f_2191_; lean_object* v___x_2192_; 
v___f_2191_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0));
v___x_2192_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2179_, v_a_2180_, v_a_2188_);
if (lean_ptr_tag(v___x_2192_) == 0)
{
lean_object* v_a_2193_; lean_object* v_propagate_2194_; lean_object* v___x_2195_; 
v_a_2193_ = lean_ctor_get(v___x_2192_, 0);
lean_inc(v_a_2193_);
lean_dec_ref_known(v___x_2192_, 1);
v_propagate_2194_ = lean_ctor_get(v_a_2193_, 11);
lean_inc(v_propagate_2194_);
lean_dec(v_a_2193_);
v___x_2195_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_2191_, v_a_2179_, v_a_2180_);
if (lean_ptr_tag(v___x_2195_) == 0)
{
lean_object* v___x_2196_; lean_object* v___x_2197_; 
lean_dec_ref_known(v___x_2195_, 1);
v___x_2196_ = lean_box(0);
v___x_2197_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_propagate_2194_, v___x_2196_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_, v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_);
lean_dec(v_propagate_2194_);
if (lean_ptr_tag(v___x_2197_) == 0)
{
lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2204_; 
v_isSharedCheck_2204_ = !lean_is_exclusive(v___x_2197_);
if (v_isSharedCheck_2204_ == 0)
{
lean_object* v_unused_2205_; 
v_unused_2205_ = lean_ctor_get(v___x_2197_, 0);
lean_dec(v_unused_2205_);
v___x_2199_ = v___x_2197_;
v_isShared_2200_ = v_isSharedCheck_2204_;
goto v_resetjp_2198_;
}
else
{
lean_dec(v___x_2197_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2204_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v___x_2202_; 
if (v_isShared_2200_ == 0)
{
lean_ctor_set(v___x_2199_, 0, v___x_2196_);
v___x_2202_ = v___x_2199_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v___x_2196_);
v___x_2202_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
return v___x_2202_;
}
}
}
else
{
return v___x_2197_;
}
}
else
{
lean_dec(v_propagate_2194_);
return v___x_2195_;
}
}
else
{
lean_object* v_a_2206_; lean_object* v___x_2208_; uint8_t v_isShared_2209_; uint8_t v_isSharedCheck_2213_; 
v_a_2206_ = lean_ctor_get(v___x_2192_, 0);
v_isSharedCheck_2213_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2213_ == 0)
{
v___x_2208_ = v___x_2192_;
v_isShared_2209_ = v_isSharedCheck_2213_;
goto v_resetjp_2207_;
}
else
{
lean_inc(v_a_2206_);
lean_dec(v___x_2192_);
v___x_2208_ = lean_box(0);
v_isShared_2209_ = v_isSharedCheck_2213_;
goto v_resetjp_2207_;
}
v_resetjp_2207_:
{
lean_object* v___x_2211_; 
if (v_isShared_2209_ == 0)
{
v___x_2211_ = v___x_2208_;
goto v_reusejp_2210_;
}
else
{
lean_object* v_reuseFailAlloc_2212_; 
v_reuseFailAlloc_2212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2212_, 0, v_a_2206_);
v___x_2211_ = v_reuseFailAlloc_2212_;
goto v_reusejp_2210_;
}
v_reusejp_2210_:
{
return v___x_2211_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___boxed(lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_){
_start:
{
lean_object* v_res_2226_; 
v_res_2226_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_, v_a_2224_);
lean_dec(v_a_2224_);
lean_dec_ref(v_a_2223_);
lean_dec(v_a_2222_);
lean_dec_ref(v_a_2221_);
lean_dec(v_a_2220_);
lean_dec_ref(v_a_2219_);
lean_dec(v_a_2218_);
lean_dec_ref(v_a_2217_);
lean_dec(v_a_2216_);
lean_dec(v_a_2215_);
lean_dec(v_a_2214_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(lean_object* v_as_2227_, lean_object* v_as_x27_2228_, lean_object* v_b_2229_, lean_object* v_a_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v___x_2243_; 
v___x_2243_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_2228_, v_b_2229_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
return v___x_2243_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___boxed(lean_object* v_as_2244_, lean_object* v_as_x27_2245_, lean_object* v_b_2246_, lean_object* v_a_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_){
_start:
{
lean_object* v_res_2260_; 
v_res_2260_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(v_as_2244_, v_as_x27_2245_, v_b_2246_, v_a_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_, v___y_2258_);
lean_dec(v___y_2258_);
lean_dec_ref(v___y_2257_);
lean_dec(v___y_2256_);
lean_dec_ref(v___y_2255_);
lean_dec(v___y_2254_);
lean_dec_ref(v___y_2253_);
lean_dec(v___y_2252_);
lean_dec_ref(v___y_2251_);
lean_dec(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec(v_as_x27_2245_);
lean_dec(v_as_2244_);
return v_res_2260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(lean_object* v_e_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_){
_start:
{
lean_object* v___x_2269_; 
v___x_2269_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2262_, v_a_2266_);
if (lean_ptr_tag(v___x_2269_) == 0)
{
lean_object* v_a_2270_; lean_object* v_termMapInv_2271_; lean_object* v___x_2272_; 
v_a_2270_ = lean_ctor_get(v___x_2269_, 0);
lean_inc(v_a_2270_);
lean_dec_ref_known(v___x_2269_, 1);
v_termMapInv_2271_ = lean_ctor_get(v_a_2270_, 4);
lean_inc_ref(v_termMapInv_2271_);
lean_dec(v_a_2270_);
v___x_2272_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2271_, v_e_2261_);
lean_dec_ref(v_termMapInv_2271_);
if (lean_obj_tag(v___x_2272_) == 1)
{
lean_object* v_val_2273_; lean_object* v_fst_2274_; lean_object* v___x_2275_; 
lean_dec_ref(v_e_2261_);
v_val_2273_ = lean_ctor_get(v___x_2272_, 0);
lean_inc(v_val_2273_);
lean_dec_ref_known(v___x_2272_, 1);
v_fst_2274_ = lean_ctor_get(v_val_2273_, 0);
lean_inc(v_fst_2274_);
lean_dec(v_val_2273_);
v___x_2275_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_2274_, v_a_2262_);
if (lean_ptr_tag(v___x_2275_) == 0)
{
lean_object* v_a_2276_; uint8_t v___x_2277_; 
v_a_2276_ = lean_ctor_get(v___x_2275_, 0);
v___x_2277_ = lean_unbox(v_a_2276_);
if (v___x_2277_ == 0)
{
lean_dec(v_fst_2274_);
return v___x_2275_;
}
else
{
lean_object* v___x_2278_; 
lean_dec_ref_known(v___x_2275_, 1);
v___x_2278_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_fst_2274_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, v_a_2266_, v_a_2267_);
return v___x_2278_;
}
}
else
{
lean_dec(v_fst_2274_);
return v___x_2275_;
}
}
else
{
lean_object* v___x_2279_; 
lean_dec(v___x_2272_);
v___x_2279_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2261_, v_a_2262_);
if (lean_ptr_tag(v___x_2279_) == 0)
{
lean_object* v_a_2280_; uint8_t v___x_2281_; 
v_a_2280_ = lean_ctor_get(v___x_2279_, 0);
v___x_2281_ = lean_unbox(v_a_2280_);
if (v___x_2281_ == 0)
{
lean_dec_ref(v_e_2261_);
return v___x_2279_;
}
else
{
lean_object* v___x_2282_; 
lean_dec_ref_known(v___x_2279_, 1);
v___x_2282_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, v_a_2266_, v_a_2267_);
return v___x_2282_;
}
}
else
{
lean_dec_ref(v_e_2261_);
return v___x_2279_;
}
}
}
else
{
lean_object* v_a_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2290_; 
lean_dec_ref(v_e_2261_);
v_a_2283_ = lean_ctor_get(v___x_2269_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2269_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2285_ = v___x_2269_;
v_isShared_2286_ = v_isSharedCheck_2290_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_a_2283_);
lean_dec(v___x_2269_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2290_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___x_2288_; 
if (v_isShared_2286_ == 0)
{
v___x_2288_ = v___x_2285_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_a_2283_);
v___x_2288_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
return v___x_2288_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg___boxed(lean_object* v_e_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
lean_dec(v_a_2297_);
lean_dec_ref(v_a_2296_);
lean_dec(v_a_2295_);
lean_dec_ref(v_a_2294_);
lean_dec_ref(v_a_2293_);
lean_dec(v_a_2292_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(lean_object* v_e_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_){
_start:
{
lean_object* v___x_2313_; 
v___x_2313_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2300_, v_a_2302_, v_a_2306_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_);
return v___x_2313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___boxed(lean_object* v_e_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_){
_start:
{
lean_object* v_res_2327_; 
v_res_2327_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(v_e_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_, v_a_2323_, v_a_2324_, v_a_2325_);
lean_dec(v_a_2325_);
lean_dec_ref(v_a_2324_);
lean_dec(v_a_2323_);
lean_dec_ref(v_a_2322_);
lean_dec(v_a_2321_);
lean_dec_ref(v_a_2320_);
lean_dec(v_a_2319_);
lean_dec_ref(v_a_2318_);
lean_dec(v_a_2317_);
lean_dec(v_a_2316_);
lean_dec(v_a_2315_);
return v_res_2327_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2(void){
_start:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2334_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_2335_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_2336_ = l_Lean_Name_append(v___x_2335_, v___x_2334_);
return v___x_2336_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4(void){
_start:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2338_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__3));
v___x_2339_ = l_Lean_stringToMessageData(v___x_2338_);
return v___x_2339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(lean_object* v_u_2341_, lean_object* v_v_2342_, lean_object* v_k_2343_, lean_object* v_c_2344_, lean_object* v_e_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_){
_start:
{
lean_object* v___x_2358_; 
lean_inc_ref(v_e_2345_);
v___x_2358_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2345_, v_a_2347_, v_a_2351_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_);
if (lean_ptr_tag(v___x_2358_) == 0)
{
lean_object* v_a_2359_; lean_object* v___x_2361_; uint8_t v_isShared_2362_; uint8_t v_isSharedCheck_2458_; 
v_a_2359_ = lean_ctor_get(v___x_2358_, 0);
v_isSharedCheck_2458_ = !lean_is_exclusive(v___x_2358_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2361_ = v___x_2358_;
v_isShared_2362_ = v_isSharedCheck_2458_;
goto v_resetjp_2360_;
}
else
{
lean_inc(v_a_2359_);
lean_dec(v___x_2358_);
v___x_2361_ = lean_box(0);
v_isShared_2362_ = v_isSharedCheck_2458_;
goto v_resetjp_2360_;
}
v_resetjp_2360_:
{
uint8_t v___x_2363_; 
v___x_2363_ = lean_unbox(v_a_2359_);
lean_dec(v_a_2359_);
if (v___x_2363_ == 0)
{
lean_object* v_toCold_2364_; lean_object* v_options_2365_; lean_object* v_inheritedTraceOptions_2366_; uint8_t v_hasTrace_2367_; lean_object* v___x_2368_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2374_; lean_object* v___y_2375_; lean_object* v___y_2376_; lean_object* v___y_2377_; lean_object* v___y_2378_; lean_object* v___y_2379_; lean_object* v___y_2380_; 
v_toCold_2364_ = lean_ctor_get(v_a_2355_, 0);
v_options_2365_ = lean_ctor_get(v_toCold_2364_, 2);
v_inheritedTraceOptions_2366_ = lean_ctor_get(v_toCold_2364_, 11);
v_hasTrace_2367_ = lean_ctor_get_uint8(v_options_2365_, sizeof(void*)*1);
v___x_2368_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_2344_);
if (v_hasTrace_2367_ == 0)
{
v___y_2370_ = v_a_2346_;
v___y_2371_ = v_a_2347_;
v___y_2372_ = v_a_2348_;
v___y_2373_ = v_a_2349_;
v___y_2374_ = v_a_2350_;
v___y_2375_ = v_a_2351_;
v___y_2376_ = v_a_2352_;
v___y_2377_ = v_a_2353_;
v___y_2378_ = v_a_2354_;
v___y_2379_ = v_a_2355_;
v___y_2380_ = v_a_2356_;
goto v___jp_2369_;
}
else
{
lean_object* v___x_2388_; lean_object* v___x_2389_; uint8_t v___x_2390_; 
v___x_2388_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_2389_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2);
v___x_2390_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2366_, v_options_2365_, v___x_2389_);
if (v___x_2390_ == 0)
{
v___y_2370_ = v_a_2346_;
v___y_2371_ = v_a_2347_;
v___y_2372_ = v_a_2348_;
v___y_2373_ = v_a_2349_;
v___y_2374_ = v_a_2350_;
v___y_2375_ = v_a_2351_;
v___y_2376_ = v_a_2352_;
v___y_2377_ = v_a_2353_;
v___y_2378_ = v_a_2354_;
v___y_2379_ = v_a_2355_;
v___y_2380_ = v_a_2356_;
goto v___jp_2369_;
}
else
{
lean_object* v___x_2391_; 
v___x_2391_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2341_, v_a_2346_, v_a_2347_, v_a_2355_);
if (lean_ptr_tag(v___x_2391_) == 0)
{
lean_object* v_a_2392_; lean_object* v___x_2393_; 
v_a_2392_ = lean_ctor_get(v___x_2391_, 0);
lean_inc(v_a_2392_);
lean_dec_ref_known(v___x_2391_, 1);
v___x_2393_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2342_, v_a_2346_, v_a_2347_, v_a_2355_);
if (lean_ptr_tag(v___x_2393_) == 0)
{
lean_object* v_a_2394_; lean_object* v___x_2395_; 
v_a_2394_ = lean_ctor_get(v___x_2393_, 0);
lean_inc(v_a_2394_);
lean_dec_ref_known(v___x_2393_, 1);
v___x_2395_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_2344_, v_a_2346_, v_a_2347_, v_a_2355_);
if (lean_ptr_tag(v___x_2395_) == 0)
{
lean_object* v_a_2396_; lean_object* v_k_2397_; uint8_t v_strict_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___y_2415_; 
v_a_2396_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_a_2396_);
lean_dec_ref_known(v___x_2395_, 1);
v_k_2397_ = lean_ctor_get(v_k_2343_, 0);
v_strict_2398_ = lean_ctor_get_uint8(v_k_2343_, sizeof(void*)*1);
v___x_2399_ = l_Lean_MessageData_ofExpr(v_a_2392_);
v___x_2400_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2410_, 0, v___x_2399_);
lean_ctor_set(v___x_2410_, 1, v___x_2400_);
v___x_2411_ = l_Lean_MessageData_ofExpr(v_a_2394_);
v___x_2412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2410_);
lean_ctor_set(v___x_2412_, 1, v___x_2411_);
v___x_2413_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2412_);
lean_ctor_set(v___x_2413_, 1, v___x_2400_);
if (v_strict_2398_ == 0)
{
lean_object* v___x_2426_; 
v___x_2426_ = l_Int_repr(v_k_2397_);
v___y_2415_ = v___x_2426_;
goto v___jp_2414_;
}
else
{
lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; 
v___x_2427_ = l_Int_repr(v_k_2397_);
v___x_2428_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2429_ = lean_string_append(v___x_2427_, v___x_2428_);
v___y_2415_ = v___x_2429_;
goto v___jp_2414_;
}
v___jp_2401_:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___x_2404_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2404_, 0, v___y_2403_);
v___x_2405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2404_);
v___x_2406_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2406_, 0, v___y_2402_);
lean_ctor_set(v___x_2406_, 1, v___x_2405_);
v___x_2407_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2406_);
lean_ctor_set(v___x_2407_, 1, v___x_2400_);
v___x_2408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2407_);
lean_ctor_set(v___x_2408_, 1, v_a_2396_);
v___x_2409_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_2388_, v___x_2408_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_);
if (lean_ptr_tag(v___x_2409_) == 0)
{
lean_dec_ref_known(v___x_2409_, 1);
v___y_2370_ = v_a_2346_;
v___y_2371_ = v_a_2347_;
v___y_2372_ = v_a_2348_;
v___y_2373_ = v_a_2349_;
v___y_2374_ = v_a_2350_;
v___y_2375_ = v_a_2351_;
v___y_2376_ = v_a_2352_;
v___y_2377_ = v_a_2353_;
v___y_2378_ = v_a_2354_;
v___y_2379_ = v_a_2355_;
v___y_2380_ = v_a_2356_;
goto v___jp_2369_;
}
else
{
lean_dec_ref(v___x_2368_);
lean_del_object(v___x_2361_);
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_c_2344_);
lean_dec(v_v_2342_);
lean_dec(v_u_2341_);
return v___x_2409_;
}
}
v___jp_2414_:
{
lean_object* v_k_2416_; uint8_t v_strict_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; 
v_k_2416_ = lean_ctor_get(v___x_2368_, 0);
v_strict_2417_ = lean_ctor_get_uint8(v___x_2368_, sizeof(void*)*1);
v___x_2418_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2418_, 0, v___y_2415_);
v___x_2419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2418_);
v___x_2420_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2413_);
lean_ctor_set(v___x_2420_, 1, v___x_2419_);
v___x_2421_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2421_, 0, v___x_2420_);
lean_ctor_set(v___x_2421_, 1, v___x_2400_);
if (v_strict_2417_ == 0)
{
lean_object* v___x_2422_; 
v___x_2422_ = l_Int_repr(v_k_2416_);
v___y_2402_ = v___x_2421_;
v___y_2403_ = v___x_2422_;
goto v___jp_2401_;
}
else
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; 
v___x_2423_ = l_Int_repr(v_k_2416_);
v___x_2424_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2425_ = lean_string_append(v___x_2423_, v___x_2424_);
v___y_2402_ = v___x_2421_;
v___y_2403_ = v___x_2425_;
goto v___jp_2401_;
}
}
}
else
{
lean_object* v_a_2430_; lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2437_; 
lean_dec(v_a_2394_);
lean_dec(v_a_2392_);
lean_dec_ref(v___x_2368_);
lean_del_object(v___x_2361_);
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_c_2344_);
lean_dec(v_v_2342_);
lean_dec(v_u_2341_);
v_a_2430_ = lean_ctor_get(v___x_2395_, 0);
v_isSharedCheck_2437_ = !lean_is_exclusive(v___x_2395_);
if (v_isSharedCheck_2437_ == 0)
{
v___x_2432_ = v___x_2395_;
v_isShared_2433_ = v_isSharedCheck_2437_;
goto v_resetjp_2431_;
}
else
{
lean_inc(v_a_2430_);
lean_dec(v___x_2395_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2437_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v___x_2435_; 
if (v_isShared_2433_ == 0)
{
v___x_2435_ = v___x_2432_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2436_; 
v_reuseFailAlloc_2436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2436_, 0, v_a_2430_);
v___x_2435_ = v_reuseFailAlloc_2436_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
return v___x_2435_;
}
}
}
}
else
{
lean_object* v_a_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2445_; 
lean_dec(v_a_2392_);
lean_dec_ref(v___x_2368_);
lean_del_object(v___x_2361_);
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_c_2344_);
lean_dec(v_v_2342_);
lean_dec(v_u_2341_);
v_a_2438_ = lean_ctor_get(v___x_2393_, 0);
v_isSharedCheck_2445_ = !lean_is_exclusive(v___x_2393_);
if (v_isSharedCheck_2445_ == 0)
{
v___x_2440_ = v___x_2393_;
v_isShared_2441_ = v_isSharedCheck_2445_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_a_2438_);
lean_dec(v___x_2393_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2445_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
lean_object* v___x_2443_; 
if (v_isShared_2441_ == 0)
{
v___x_2443_ = v___x_2440_;
goto v_reusejp_2442_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v_a_2438_);
v___x_2443_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2442_;
}
v_reusejp_2442_:
{
return v___x_2443_;
}
}
}
}
else
{
lean_object* v_a_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2453_; 
lean_dec_ref(v___x_2368_);
lean_del_object(v___x_2361_);
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_c_2344_);
lean_dec(v_v_2342_);
lean_dec(v_u_2341_);
v_a_2446_ = lean_ctor_get(v___x_2391_, 0);
v_isSharedCheck_2453_ = !lean_is_exclusive(v___x_2391_);
if (v_isSharedCheck_2453_ == 0)
{
v___x_2448_ = v___x_2391_;
v_isShared_2449_ = v_isSharedCheck_2453_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_a_2446_);
lean_dec(v___x_2391_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2453_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v___x_2451_; 
if (v_isShared_2449_ == 0)
{
v___x_2451_ = v___x_2448_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2452_; 
v_reuseFailAlloc_2452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2452_, 0, v_a_2446_);
v___x_2451_ = v_reuseFailAlloc_2452_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
return v___x_2451_;
}
}
}
}
}
v___jp_2369_:
{
uint8_t v___x_2381_; 
v___x_2381_ = l_Lean_Meta_Grind_Order_instDecidableLEWeight(v_k_2343_, v___x_2368_);
if (v___x_2381_ == 0)
{
lean_object* v___x_2382_; lean_object* v___x_2384_; 
lean_dec_ref(v___x_2368_);
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_c_2344_);
lean_dec(v_v_2342_);
lean_dec(v_u_2341_);
v___x_2382_ = lean_box(0);
if (v_isShared_2362_ == 0)
{
lean_ctor_set(v___x_2361_, 0, v___x_2382_);
v___x_2384_ = v___x_2361_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2382_);
v___x_2384_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
return v___x_2384_;
}
}
else
{
lean_object* v___x_2386_; lean_object* v___x_2387_; 
lean_del_object(v___x_2361_);
v___x_2386_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2386_, 0, v_c_2344_);
lean_ctor_set(v___x_2386_, 1, v_e_2345_);
lean_ctor_set(v___x_2386_, 2, v_u_2341_);
lean_ctor_set(v___x_2386_, 3, v_v_2342_);
lean_ctor_set(v___x_2386_, 4, v___x_2368_);
v___x_2387_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2386_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_);
return v___x_2387_;
}
}
}
else
{
lean_object* v___x_2454_; lean_object* v___x_2456_; 
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_c_2344_);
lean_dec(v_v_2342_);
lean_dec(v_u_2341_);
v___x_2454_ = lean_box(0);
if (v_isShared_2362_ == 0)
{
lean_ctor_set(v___x_2361_, 0, v___x_2454_);
v___x_2456_ = v___x_2361_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2454_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
else
{
lean_object* v_a_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2466_; 
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_c_2344_);
lean_dec(v_v_2342_);
lean_dec(v_u_2341_);
v_a_2459_ = lean_ctor_get(v___x_2358_, 0);
v_isSharedCheck_2466_ = !lean_is_exclusive(v___x_2358_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2461_ = v___x_2358_;
v_isShared_2462_ = v_isSharedCheck_2466_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_a_2459_);
lean_dec(v___x_2358_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2466_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2464_; 
if (v_isShared_2462_ == 0)
{
v___x_2464_ = v___x_2461_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v_a_2459_);
v___x_2464_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
return v___x_2464_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___boxed(lean_object** _args){
lean_object* v_u_2467_ = _args[0];
lean_object* v_v_2468_ = _args[1];
lean_object* v_k_2469_ = _args[2];
lean_object* v_c_2470_ = _args[3];
lean_object* v_e_2471_ = _args[4];
lean_object* v_a_2472_ = _args[5];
lean_object* v_a_2473_ = _args[6];
lean_object* v_a_2474_ = _args[7];
lean_object* v_a_2475_ = _args[8];
lean_object* v_a_2476_ = _args[9];
lean_object* v_a_2477_ = _args[10];
lean_object* v_a_2478_ = _args[11];
lean_object* v_a_2479_ = _args[12];
lean_object* v_a_2480_ = _args[13];
lean_object* v_a_2481_ = _args[14];
lean_object* v_a_2482_ = _args[15];
lean_object* v_a_2483_ = _args[16];
_start:
{
lean_object* v_res_2484_; 
v_res_2484_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_2467_, v_v_2468_, v_k_2469_, v_c_2470_, v_e_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_);
lean_dec(v_a_2482_);
lean_dec_ref(v_a_2481_);
lean_dec(v_a_2480_);
lean_dec_ref(v_a_2479_);
lean_dec(v_a_2478_);
lean_dec_ref(v_a_2477_);
lean_dec(v_a_2476_);
lean_dec_ref(v_a_2475_);
lean_dec(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec(v_a_2472_);
lean_dec_ref(v_k_2469_);
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(lean_object* v_e_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_){
_start:
{
lean_object* v___x_2493_; 
v___x_2493_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2486_, v_a_2490_);
if (lean_ptr_tag(v___x_2493_) == 0)
{
lean_object* v_a_2494_; lean_object* v_termMapInv_2495_; lean_object* v___x_2496_; 
v_a_2494_ = lean_ctor_get(v___x_2493_, 0);
lean_inc(v_a_2494_);
lean_dec_ref_known(v___x_2493_, 1);
v_termMapInv_2495_ = lean_ctor_get(v_a_2494_, 4);
lean_inc_ref(v_termMapInv_2495_);
lean_dec(v_a_2494_);
v___x_2496_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2495_, v_e_2485_);
lean_dec_ref(v_termMapInv_2495_);
if (lean_obj_tag(v___x_2496_) == 1)
{
lean_object* v_val_2497_; lean_object* v_fst_2498_; lean_object* v___x_2499_; 
lean_dec_ref(v_e_2485_);
v_val_2497_ = lean_ctor_get(v___x_2496_, 0);
lean_inc(v_val_2497_);
lean_dec_ref_known(v___x_2496_, 1);
v_fst_2498_ = lean_ctor_get(v_val_2497_, 0);
lean_inc(v_fst_2498_);
lean_dec(v_val_2497_);
v___x_2499_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_2498_, v_a_2486_);
if (lean_ptr_tag(v___x_2499_) == 0)
{
lean_object* v_a_2500_; uint8_t v___x_2501_; 
v_a_2500_ = lean_ctor_get(v___x_2499_, 0);
v___x_2501_ = lean_unbox(v_a_2500_);
if (v___x_2501_ == 0)
{
lean_dec(v_fst_2498_);
return v___x_2499_;
}
else
{
lean_object* v___x_2502_; 
lean_dec_ref_known(v___x_2499_, 1);
v___x_2502_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_fst_2498_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_);
return v___x_2502_;
}
}
else
{
lean_dec(v_fst_2498_);
return v___x_2499_;
}
}
else
{
lean_object* v___x_2503_; 
lean_dec(v___x_2496_);
v___x_2503_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2485_, v_a_2486_);
if (lean_ptr_tag(v___x_2503_) == 0)
{
lean_object* v_a_2504_; uint8_t v___x_2505_; 
v_a_2504_ = lean_ctor_get(v___x_2503_, 0);
v___x_2505_ = lean_unbox(v_a_2504_);
if (v___x_2505_ == 0)
{
lean_dec_ref(v_e_2485_);
return v___x_2503_;
}
else
{
lean_object* v___x_2506_; 
lean_dec_ref_known(v___x_2503_, 1);
v___x_2506_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_2485_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_);
return v___x_2506_;
}
}
else
{
lean_dec_ref(v_e_2485_);
return v___x_2503_;
}
}
}
else
{
lean_object* v_a_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2514_; 
lean_dec_ref(v_e_2485_);
v_a_2507_ = lean_ctor_get(v___x_2493_, 0);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2493_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2509_ = v___x_2493_;
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_a_2507_);
lean_dec(v___x_2493_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2512_; 
if (v_isShared_2510_ == 0)
{
v___x_2512_ = v___x_2509_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_a_2507_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg___boxed(lean_object* v_e_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_){
_start:
{
lean_object* v_res_2523_; 
v_res_2523_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2515_, v_a_2516_, v_a_2517_, v_a_2518_, v_a_2519_, v_a_2520_, v_a_2521_);
lean_dec(v_a_2521_);
lean_dec_ref(v_a_2520_);
lean_dec(v_a_2519_);
lean_dec_ref(v_a_2518_);
lean_dec_ref(v_a_2517_);
lean_dec(v_a_2516_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(lean_object* v_e_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_){
_start:
{
lean_object* v___x_2537_; 
v___x_2537_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2524_, v_a_2526_, v_a_2530_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_);
return v___x_2537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___boxed(lean_object* v_e_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_){
_start:
{
lean_object* v_res_2551_; 
v_res_2551_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(v_e_2538_, v_a_2539_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_, v_a_2544_, v_a_2545_, v_a_2546_, v_a_2547_, v_a_2548_, v_a_2549_);
lean_dec(v_a_2549_);
lean_dec_ref(v_a_2548_);
lean_dec(v_a_2547_);
lean_dec_ref(v_a_2546_);
lean_dec(v_a_2545_);
lean_dec_ref(v_a_2544_);
lean_dec(v_a_2543_);
lean_dec_ref(v_a_2542_);
lean_dec(v_a_2541_);
lean_dec(v_a_2540_);
lean_dec(v_a_2539_);
return v_res_2551_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2(void){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2558_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2559_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_2560_ = l_Lean_Name_append(v___x_2559_, v___x_2558_);
return v___x_2560_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4(void){
_start:
{
lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2562_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__3));
v___x_2563_ = l_Lean_stringToMessageData(v___x_2562_);
return v___x_2563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(lean_object* v_u_2564_, lean_object* v_v_2565_, lean_object* v_k_2566_, lean_object* v_c_2567_, lean_object* v_e_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_){
_start:
{
lean_object* v___x_2581_; 
lean_inc_ref(v_e_2568_);
v___x_2581_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2568_, v_a_2570_, v_a_2574_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_);
if (lean_ptr_tag(v___x_2581_) == 0)
{
lean_object* v_a_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2683_; 
v_a_2582_ = lean_ctor_get(v___x_2581_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v___x_2581_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2584_ = v___x_2581_;
v_isShared_2585_ = v_isSharedCheck_2683_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_a_2582_);
lean_dec(v___x_2581_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2683_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
uint8_t v___x_2586_; 
v___x_2586_ = lean_unbox(v_a_2582_);
lean_dec(v_a_2582_);
if (v___x_2586_ == 0)
{
lean_object* v_toCold_2587_; lean_object* v_options_2588_; lean_object* v_inheritedTraceOptions_2589_; uint8_t v_hasTrace_2590_; lean_object* v___x_2591_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; 
v_toCold_2587_ = lean_ctor_get(v_a_2578_, 0);
v_options_2588_ = lean_ctor_get(v_toCold_2587_, 2);
v_inheritedTraceOptions_2589_ = lean_ctor_get(v_toCold_2587_, 11);
v_hasTrace_2590_ = lean_ctor_get_uint8(v_options_2588_, sizeof(void*)*1);
v___x_2591_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_2567_);
if (v_hasTrace_2590_ == 0)
{
v___y_2593_ = v_a_2569_;
v___y_2594_ = v_a_2570_;
v___y_2595_ = v_a_2571_;
v___y_2596_ = v_a_2572_;
v___y_2597_ = v_a_2573_;
v___y_2598_ = v_a_2574_;
v___y_2599_ = v_a_2575_;
v___y_2600_ = v_a_2576_;
v___y_2601_ = v_a_2577_;
v___y_2602_ = v_a_2578_;
v___y_2603_ = v_a_2579_;
goto v___jp_2592_;
}
else
{
lean_object* v___x_2612_; lean_object* v___x_2613_; uint8_t v___x_2614_; 
v___x_2612_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2613_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2);
v___x_2614_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2589_, v_options_2588_, v___x_2613_);
if (v___x_2614_ == 0)
{
v___y_2593_ = v_a_2569_;
v___y_2594_ = v_a_2570_;
v___y_2595_ = v_a_2571_;
v___y_2596_ = v_a_2572_;
v___y_2597_ = v_a_2573_;
v___y_2598_ = v_a_2574_;
v___y_2599_ = v_a_2575_;
v___y_2600_ = v_a_2576_;
v___y_2601_ = v_a_2577_;
v___y_2602_ = v_a_2578_;
v___y_2603_ = v_a_2579_;
goto v___jp_2592_;
}
else
{
lean_object* v___x_2615_; 
v___x_2615_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2564_, v_a_2569_, v_a_2570_, v_a_2578_);
if (lean_ptr_tag(v___x_2615_) == 0)
{
lean_object* v_a_2616_; lean_object* v___x_2617_; 
v_a_2616_ = lean_ctor_get(v___x_2615_, 0);
lean_inc(v_a_2616_);
lean_dec_ref_known(v___x_2615_, 1);
v___x_2617_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2565_, v_a_2569_, v_a_2570_, v_a_2578_);
if (lean_ptr_tag(v___x_2617_) == 0)
{
lean_object* v_a_2618_; lean_object* v___x_2619_; 
v_a_2618_ = lean_ctor_get(v___x_2617_, 0);
lean_inc(v_a_2618_);
lean_dec_ref_known(v___x_2617_, 1);
v___x_2619_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_2567_, v_a_2569_, v_a_2570_, v_a_2578_);
if (lean_ptr_tag(v___x_2619_) == 0)
{
lean_object* v_a_2620_; lean_object* v___y_2622_; lean_object* v___y_2623_; lean_object* v_k_2631_; uint8_t v_strict_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___y_2640_; 
v_a_2620_ = lean_ctor_get(v___x_2619_, 0);
lean_inc(v_a_2620_);
lean_dec_ref_known(v___x_2619_, 1);
v_k_2631_ = lean_ctor_get(v_k_2566_, 0);
v_strict_2632_ = lean_ctor_get_uint8(v_k_2566_, sizeof(void*)*1);
v___x_2633_ = l_Lean_MessageData_ofExpr(v_a_2616_);
v___x_2634_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2635_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2633_);
lean_ctor_set(v___x_2635_, 1, v___x_2634_);
v___x_2636_ = l_Lean_MessageData_ofExpr(v_a_2618_);
v___x_2637_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2635_);
lean_ctor_set(v___x_2637_, 1, v___x_2636_);
v___x_2638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2637_);
lean_ctor_set(v___x_2638_, 1, v___x_2634_);
if (v_strict_2632_ == 0)
{
lean_object* v___x_2651_; 
v___x_2651_ = l_Int_repr(v_k_2631_);
v___y_2640_ = v___x_2651_;
goto v___jp_2639_;
}
else
{
lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; 
v___x_2652_ = l_Int_repr(v_k_2631_);
v___x_2653_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2654_ = lean_string_append(v___x_2652_, v___x_2653_);
v___y_2640_ = v___x_2654_;
goto v___jp_2639_;
}
v___jp_2621_:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2624_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2624_, 0, v___y_2623_);
v___x_2625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2625_, 0, v___x_2624_);
v___x_2626_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2626_, 0, v___y_2622_);
lean_ctor_set(v___x_2626_, 1, v___x_2625_);
v___x_2627_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4);
v___x_2628_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2626_);
lean_ctor_set(v___x_2628_, 1, v___x_2627_);
v___x_2629_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2628_);
lean_ctor_set(v___x_2629_, 1, v_a_2620_);
v___x_2630_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_2612_, v___x_2629_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_);
if (lean_ptr_tag(v___x_2630_) == 0)
{
lean_dec_ref_known(v___x_2630_, 1);
v___y_2593_ = v_a_2569_;
v___y_2594_ = v_a_2570_;
v___y_2595_ = v_a_2571_;
v___y_2596_ = v_a_2572_;
v___y_2597_ = v_a_2573_;
v___y_2598_ = v_a_2574_;
v___y_2599_ = v_a_2575_;
v___y_2600_ = v_a_2576_;
v___y_2601_ = v_a_2577_;
v___y_2602_ = v_a_2578_;
v___y_2603_ = v_a_2579_;
goto v___jp_2592_;
}
else
{
lean_dec_ref(v___x_2591_);
lean_del_object(v___x_2584_);
lean_dec_ref(v_e_2568_);
lean_dec_ref(v_c_2567_);
lean_dec(v_v_2565_);
lean_dec(v_u_2564_);
return v___x_2630_;
}
}
v___jp_2639_:
{
lean_object* v_k_2641_; uint8_t v_strict_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; 
v_k_2641_ = lean_ctor_get(v___x_2591_, 0);
v_strict_2642_ = lean_ctor_get_uint8(v___x_2591_, sizeof(void*)*1);
v___x_2643_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2643_, 0, v___y_2640_);
v___x_2644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2643_);
v___x_2645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2645_, 0, v___x_2638_);
lean_ctor_set(v___x_2645_, 1, v___x_2644_);
v___x_2646_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
lean_ctor_set(v___x_2646_, 1, v___x_2634_);
if (v_strict_2642_ == 0)
{
lean_object* v___x_2647_; 
v___x_2647_ = l_Int_repr(v_k_2641_);
v___y_2622_ = v___x_2646_;
v___y_2623_ = v___x_2647_;
goto v___jp_2621_;
}
else
{
lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2648_ = l_Int_repr(v_k_2641_);
v___x_2649_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2650_ = lean_string_append(v___x_2648_, v___x_2649_);
v___y_2622_ = v___x_2646_;
v___y_2623_ = v___x_2650_;
goto v___jp_2621_;
}
}
}
else
{
lean_object* v_a_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2662_; 
lean_dec(v_a_2618_);
lean_dec(v_a_2616_);
lean_dec_ref(v___x_2591_);
lean_del_object(v___x_2584_);
lean_dec_ref(v_e_2568_);
lean_dec_ref(v_c_2567_);
lean_dec(v_v_2565_);
lean_dec(v_u_2564_);
v_a_2655_ = lean_ctor_get(v___x_2619_, 0);
v_isSharedCheck_2662_ = !lean_is_exclusive(v___x_2619_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2657_ = v___x_2619_;
v_isShared_2658_ = v_isSharedCheck_2662_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_a_2655_);
lean_dec(v___x_2619_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2662_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v___x_2660_; 
if (v_isShared_2658_ == 0)
{
v___x_2660_ = v___x_2657_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v_a_2655_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
return v___x_2660_;
}
}
}
}
else
{
lean_object* v_a_2663_; lean_object* v___x_2665_; uint8_t v_isShared_2666_; uint8_t v_isSharedCheck_2670_; 
lean_dec(v_a_2616_);
lean_dec_ref(v___x_2591_);
lean_del_object(v___x_2584_);
lean_dec_ref(v_e_2568_);
lean_dec_ref(v_c_2567_);
lean_dec(v_v_2565_);
lean_dec(v_u_2564_);
v_a_2663_ = lean_ctor_get(v___x_2617_, 0);
v_isSharedCheck_2670_ = !lean_is_exclusive(v___x_2617_);
if (v_isSharedCheck_2670_ == 0)
{
v___x_2665_ = v___x_2617_;
v_isShared_2666_ = v_isSharedCheck_2670_;
goto v_resetjp_2664_;
}
else
{
lean_inc(v_a_2663_);
lean_dec(v___x_2617_);
v___x_2665_ = lean_box(0);
v_isShared_2666_ = v_isSharedCheck_2670_;
goto v_resetjp_2664_;
}
v_resetjp_2664_:
{
lean_object* v___x_2668_; 
if (v_isShared_2666_ == 0)
{
v___x_2668_ = v___x_2665_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v_a_2663_);
v___x_2668_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
return v___x_2668_;
}
}
}
}
else
{
lean_object* v_a_2671_; lean_object* v___x_2673_; uint8_t v_isShared_2674_; uint8_t v_isSharedCheck_2678_; 
lean_dec_ref(v___x_2591_);
lean_del_object(v___x_2584_);
lean_dec_ref(v_e_2568_);
lean_dec_ref(v_c_2567_);
lean_dec(v_v_2565_);
lean_dec(v_u_2564_);
v_a_2671_ = lean_ctor_get(v___x_2615_, 0);
v_isSharedCheck_2678_ = !lean_is_exclusive(v___x_2615_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2673_ = v___x_2615_;
v_isShared_2674_ = v_isSharedCheck_2678_;
goto v_resetjp_2672_;
}
else
{
lean_inc(v_a_2671_);
lean_dec(v___x_2615_);
v___x_2673_ = lean_box(0);
v_isShared_2674_ = v_isSharedCheck_2678_;
goto v_resetjp_2672_;
}
v_resetjp_2672_:
{
lean_object* v___x_2676_; 
if (v_isShared_2674_ == 0)
{
v___x_2676_ = v___x_2673_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v_a_2671_);
v___x_2676_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
return v___x_2676_;
}
}
}
}
}
v___jp_2592_:
{
lean_object* v___x_2604_; uint8_t v___x_2605_; 
lean_inc_ref(v___x_2591_);
v___x_2604_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_2566_, v___x_2591_);
v___x_2605_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_2604_);
lean_dec_ref(v___x_2604_);
if (v___x_2605_ == 0)
{
lean_object* v___x_2606_; lean_object* v___x_2608_; 
lean_dec_ref(v___x_2591_);
lean_dec_ref(v_e_2568_);
lean_dec_ref(v_c_2567_);
lean_dec(v_v_2565_);
lean_dec(v_u_2564_);
v___x_2606_ = lean_box(0);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 0, v___x_2606_);
v___x_2608_ = v___x_2584_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2606_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
else
{
lean_object* v___x_2610_; lean_object* v___x_2611_; 
lean_del_object(v___x_2584_);
v___x_2610_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_2610_, 0, v_c_2567_);
lean_ctor_set(v___x_2610_, 1, v_e_2568_);
lean_ctor_set(v___x_2610_, 2, v_u_2564_);
lean_ctor_set(v___x_2610_, 3, v_v_2565_);
lean_ctor_set(v___x_2610_, 4, v___x_2591_);
v___x_2611_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2610_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_, v___y_2602_, v___y_2603_);
return v___x_2611_;
}
}
}
else
{
lean_object* v___x_2679_; lean_object* v___x_2681_; 
lean_dec_ref(v_e_2568_);
lean_dec_ref(v_c_2567_);
lean_dec(v_v_2565_);
lean_dec(v_u_2564_);
v___x_2679_ = lean_box(0);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 0, v___x_2679_);
v___x_2681_ = v___x_2584_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v___x_2679_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
}
else
{
lean_object* v_a_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2691_; 
lean_dec_ref(v_e_2568_);
lean_dec_ref(v_c_2567_);
lean_dec(v_v_2565_);
lean_dec(v_u_2564_);
v_a_2684_ = lean_ctor_get(v___x_2581_, 0);
v_isSharedCheck_2691_ = !lean_is_exclusive(v___x_2581_);
if (v_isSharedCheck_2691_ == 0)
{
v___x_2686_ = v___x_2581_;
v_isShared_2687_ = v_isSharedCheck_2691_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_a_2684_);
lean_dec(v___x_2581_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2691_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2689_; 
if (v_isShared_2687_ == 0)
{
v___x_2689_ = v___x_2686_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v_a_2684_);
v___x_2689_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
return v___x_2689_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___boxed(lean_object** _args){
lean_object* v_u_2692_ = _args[0];
lean_object* v_v_2693_ = _args[1];
lean_object* v_k_2694_ = _args[2];
lean_object* v_c_2695_ = _args[3];
lean_object* v_e_2696_ = _args[4];
lean_object* v_a_2697_ = _args[5];
lean_object* v_a_2698_ = _args[6];
lean_object* v_a_2699_ = _args[7];
lean_object* v_a_2700_ = _args[8];
lean_object* v_a_2701_ = _args[9];
lean_object* v_a_2702_ = _args[10];
lean_object* v_a_2703_ = _args[11];
lean_object* v_a_2704_ = _args[12];
lean_object* v_a_2705_ = _args[13];
lean_object* v_a_2706_ = _args[14];
lean_object* v_a_2707_ = _args[15];
lean_object* v_a_2708_ = _args[16];
_start:
{
lean_object* v_res_2709_; 
v_res_2709_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_2692_, v_v_2693_, v_k_2694_, v_c_2695_, v_e_2696_, v_a_2697_, v_a_2698_, v_a_2699_, v_a_2700_, v_a_2701_, v_a_2702_, v_a_2703_, v_a_2704_, v_a_2705_, v_a_2706_, v_a_2707_);
lean_dec(v_a_2707_);
lean_dec_ref(v_a_2706_);
lean_dec(v_a_2705_);
lean_dec_ref(v_a_2704_);
lean_dec(v_a_2703_);
lean_dec_ref(v_a_2702_);
lean_dec(v_a_2701_);
lean_dec_ref(v_a_2700_);
lean_dec(v_a_2699_);
lean_dec(v_a_2698_);
lean_dec(v_a_2697_);
lean_dec_ref(v_k_2694_);
return v_res_2709_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(lean_object* v_f_2710_, lean_object* v_x_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_){
_start:
{
lean_object* v_fst_2724_; lean_object* v_snd_2725_; lean_object* v___x_2726_; 
v_fst_2724_ = lean_ctor_get(v_x_2711_, 0);
lean_inc(v_fst_2724_);
v_snd_2725_ = lean_ctor_get(v_x_2711_, 1);
lean_inc(v_snd_2725_);
lean_dec_ref(v_x_2711_);
lean_inc(v___y_2722_);
lean_inc_ref(v___y_2721_);
lean_inc(v___y_2720_);
lean_inc_ref(v___y_2719_);
lean_inc(v___y_2718_);
lean_inc_ref(v___y_2717_);
lean_inc(v___y_2716_);
lean_inc_ref(v___y_2715_);
lean_inc(v___y_2714_);
lean_inc(v___y_2713_);
lean_inc(v___y_2712_);
v___x_2726_ = lean_apply_14(v_f_2710_, v_fst_2724_, v_snd_2725_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, lean_box(0));
return v___x_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed(lean_object* v_f_2727_, lean_object* v_x_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_){
_start:
{
lean_object* v_res_2741_; 
v_res_2741_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(v_f_2727_, v_x_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_);
lean_dec(v___y_2739_);
lean_dec_ref(v___y_2738_);
lean_dec(v___y_2737_);
lean_dec_ref(v___y_2736_);
lean_dec(v___y_2735_);
lean_dec_ref(v___y_2734_);
lean_dec(v___y_2733_);
lean_dec_ref(v___y_2732_);
lean_dec(v___y_2731_);
lean_dec(v___y_2730_);
lean_dec(v___y_2729_);
return v_res_2741_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0(void){
_start:
{
lean_object* v___x_2742_; 
v___x_2742_ = l_instMonadEIO___redArg();
return v___x_2742_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1(void){
_start:
{
lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2743_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0);
v___x_2744_ = l_StateRefT_x27_instMonad___redArg(v___x_2743_);
return v___x_2744_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8(void){
_start:
{
lean_object* v___x_2752_; lean_object* v___f_2753_; 
v___x_2752_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_2753_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2753_, 0, v___x_2752_);
return v___f_2753_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9(void){
_start:
{
lean_object* v___f_2754_; lean_object* v___f_2755_; 
v___f_2754_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8);
v___f_2755_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2755_, 0, v___f_2754_);
lean_closure_set(v___f_2755_, 1, v___f_2754_);
return v___f_2755_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(lean_object* v_u_2756_, lean_object* v_v_2757_, lean_object* v_f_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_){
_start:
{
lean_object* v___x_2771_; lean_object* v_toApplicative_2772_; lean_object* v_toFunctor_2773_; lean_object* v_toSeq_2774_; lean_object* v_toSeqLeft_2775_; lean_object* v_toSeqRight_2776_; lean_object* v___f_2777_; lean_object* v___f_2778_; lean_object* v___f_2779_; lean_object* v___f_2780_; lean_object* v___x_2781_; lean_object* v___f_2782_; lean_object* v___f_2783_; lean_object* v___f_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v_toApplicative_2788_; lean_object* v___x_2790_; uint8_t v_isShared_2791_; uint8_t v_isSharedCheck_2849_; 
v___x_2771_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1);
v_toApplicative_2772_ = lean_ctor_get(v___x_2771_, 0);
v_toFunctor_2773_ = lean_ctor_get(v_toApplicative_2772_, 0);
v_toSeq_2774_ = lean_ctor_get(v_toApplicative_2772_, 2);
v_toSeqLeft_2775_ = lean_ctor_get(v_toApplicative_2772_, 3);
v_toSeqRight_2776_ = lean_ctor_get(v_toApplicative_2772_, 4);
v___f_2777_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__2));
v___f_2778_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__3));
lean_inc_ref_n(v_toFunctor_2773_, 2);
v___f_2779_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2779_, 0, v_toFunctor_2773_);
v___f_2780_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2780_, 0, v_toFunctor_2773_);
v___x_2781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2781_, 0, v___f_2779_);
lean_ctor_set(v___x_2781_, 1, v___f_2780_);
lean_inc(v_toSeqRight_2776_);
v___f_2782_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2782_, 0, v_toSeqRight_2776_);
lean_inc(v_toSeqLeft_2775_);
v___f_2783_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2783_, 0, v_toSeqLeft_2775_);
lean_inc(v_toSeq_2774_);
v___f_2784_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2784_, 0, v_toSeq_2774_);
v___x_2785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2781_);
lean_ctor_set(v___x_2785_, 1, v___f_2777_);
lean_ctor_set(v___x_2785_, 2, v___f_2784_);
lean_ctor_set(v___x_2785_, 3, v___f_2783_);
lean_ctor_set(v___x_2785_, 4, v___f_2782_);
v___x_2786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2786_, 0, v___x_2785_);
lean_ctor_set(v___x_2786_, 1, v___f_2778_);
v___x_2787_ = l_StateRefT_x27_instMonad___redArg(v___x_2786_);
v_toApplicative_2788_ = lean_ctor_get(v___x_2787_, 0);
v_isSharedCheck_2849_ = !lean_is_exclusive(v___x_2787_);
if (v_isSharedCheck_2849_ == 0)
{
lean_object* v_unused_2850_; 
v_unused_2850_ = lean_ctor_get(v___x_2787_, 1);
lean_dec(v_unused_2850_);
v___x_2790_ = v___x_2787_;
v_isShared_2791_ = v_isSharedCheck_2849_;
goto v_resetjp_2789_;
}
else
{
lean_inc(v_toApplicative_2788_);
lean_dec(v___x_2787_);
v___x_2790_ = lean_box(0);
v_isShared_2791_ = v_isSharedCheck_2849_;
goto v_resetjp_2789_;
}
v_resetjp_2789_:
{
lean_object* v_toFunctor_2792_; lean_object* v_toSeq_2793_; lean_object* v_toSeqLeft_2794_; lean_object* v_toSeqRight_2795_; lean_object* v___x_2797_; uint8_t v_isShared_2798_; uint8_t v_isSharedCheck_2847_; 
v_toFunctor_2792_ = lean_ctor_get(v_toApplicative_2788_, 0);
v_toSeq_2793_ = lean_ctor_get(v_toApplicative_2788_, 2);
v_toSeqLeft_2794_ = lean_ctor_get(v_toApplicative_2788_, 3);
v_toSeqRight_2795_ = lean_ctor_get(v_toApplicative_2788_, 4);
v_isSharedCheck_2847_ = !lean_is_exclusive(v_toApplicative_2788_);
if (v_isSharedCheck_2847_ == 0)
{
lean_object* v_unused_2848_; 
v_unused_2848_ = lean_ctor_get(v_toApplicative_2788_, 1);
lean_dec(v_unused_2848_);
v___x_2797_ = v_toApplicative_2788_;
v_isShared_2798_ = v_isSharedCheck_2847_;
goto v_resetjp_2796_;
}
else
{
lean_inc(v_toSeqRight_2795_);
lean_inc(v_toSeqLeft_2794_);
lean_inc(v_toSeq_2793_);
lean_inc(v_toFunctor_2792_);
lean_dec(v_toApplicative_2788_);
v___x_2797_ = lean_box(0);
v_isShared_2798_ = v_isSharedCheck_2847_;
goto v_resetjp_2796_;
}
v_resetjp_2796_:
{
lean_object* v___f_2799_; lean_object* v___f_2800_; lean_object* v___f_2801_; lean_object* v___f_2802_; lean_object* v___f_2803_; lean_object* v___x_2804_; lean_object* v___f_2805_; lean_object* v___f_2806_; lean_object* v___f_2807_; lean_object* v___x_2809_; 
v___f_2799_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2799_, 0, v_f_2758_);
v___f_2800_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__4));
v___f_2801_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__5));
lean_inc_ref(v_toFunctor_2792_);
v___f_2802_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2802_, 0, v_toFunctor_2792_);
v___f_2803_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2803_, 0, v_toFunctor_2792_);
v___x_2804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2804_, 0, v___f_2802_);
lean_ctor_set(v___x_2804_, 1, v___f_2803_);
v___f_2805_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2805_, 0, v_toSeqRight_2795_);
v___f_2806_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2806_, 0, v_toSeqLeft_2794_);
v___f_2807_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2807_, 0, v_toSeq_2793_);
if (v_isShared_2798_ == 0)
{
lean_ctor_set(v___x_2797_, 4, v___f_2805_);
lean_ctor_set(v___x_2797_, 3, v___f_2806_);
lean_ctor_set(v___x_2797_, 2, v___f_2807_);
lean_ctor_set(v___x_2797_, 1, v___f_2800_);
lean_ctor_set(v___x_2797_, 0, v___x_2804_);
v___x_2809_ = v___x_2797_;
goto v_reusejp_2808_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v___x_2804_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v___f_2800_);
lean_ctor_set(v_reuseFailAlloc_2846_, 2, v___f_2807_);
lean_ctor_set(v_reuseFailAlloc_2846_, 3, v___f_2806_);
lean_ctor_set(v_reuseFailAlloc_2846_, 4, v___f_2805_);
v___x_2809_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2808_;
}
v_reusejp_2808_:
{
lean_object* v___x_2811_; 
if (v_isShared_2791_ == 0)
{
lean_ctor_set(v___x_2790_, 1, v___f_2801_);
lean_ctor_set(v___x_2790_, 0, v___x_2809_);
v___x_2811_ = v___x_2790_;
goto v_reusejp_2810_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v___x_2809_);
lean_ctor_set(v_reuseFailAlloc_2845_, 1, v___f_2801_);
v___x_2811_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2810_;
}
v_reusejp_2810_:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___f_2819_; lean_object* v___x_2820_; 
v___x_2812_ = l_StateRefT_x27_instMonad___redArg(v___x_2811_);
v___x_2813_ = l_ReaderT_instMonad___redArg(v___x_2812_);
v___x_2814_ = l_StateRefT_x27_instMonad___redArg(v___x_2813_);
v___x_2815_ = l_ReaderT_instMonad___redArg(v___x_2814_);
v___x_2816_ = l_ReaderT_instMonad___redArg(v___x_2815_);
v___x_2817_ = l_StateRefT_x27_instMonad___redArg(v___x_2816_);
v___x_2818_ = l_ReaderT_instMonad___redArg(v___x_2817_);
v___f_2819_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__7));
v___x_2820_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2759_, v_a_2760_, v_a_2768_);
if (lean_ptr_tag(v___x_2820_) == 0)
{
lean_object* v_a_2821_; lean_object* v___x_2823_; uint8_t v_isShared_2824_; uint8_t v_isSharedCheck_2836_; 
v_a_2821_ = lean_ctor_get(v___x_2820_, 0);
v_isSharedCheck_2836_ = !lean_is_exclusive(v___x_2820_);
if (v_isSharedCheck_2836_ == 0)
{
v___x_2823_ = v___x_2820_;
v_isShared_2824_ = v_isSharedCheck_2836_;
goto v_resetjp_2822_;
}
else
{
lean_inc(v_a_2821_);
lean_dec(v___x_2820_);
v___x_2823_ = lean_box(0);
v_isShared_2824_ = v_isSharedCheck_2836_;
goto v_resetjp_2822_;
}
v_resetjp_2822_:
{
lean_object* v___f_2825_; lean_object* v_cnstrsOf_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___f_2825_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9);
v_cnstrsOf_2826_ = lean_ctor_get(v_a_2821_, 4);
lean_inc_ref(v_cnstrsOf_2826_);
lean_dec(v_a_2821_);
v___x_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2827_, 0, v_u_2756_);
lean_ctor_set(v___x_2827_, 1, v_v_2757_);
v___x_2828_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2825_, v___f_2819_, v_cnstrsOf_2826_, v___x_2827_);
lean_dec_ref(v_cnstrsOf_2826_);
if (lean_obj_tag(v___x_2828_) == 1)
{
lean_object* v_val_2829_; lean_object* v___x_1226__overap_2830_; lean_object* v___x_2831_; 
lean_del_object(v___x_2823_);
v_val_2829_ = lean_ctor_get(v___x_2828_, 0);
lean_inc(v_val_2829_);
lean_dec_ref_known(v___x_2828_, 1);
v___x_1226__overap_2830_ = l_List_forM___redArg(v___x_2818_, v_val_2829_, v___f_2799_);
lean_inc(v_a_2769_);
lean_inc_ref(v_a_2768_);
lean_inc(v_a_2767_);
lean_inc_ref(v_a_2766_);
lean_inc(v_a_2765_);
lean_inc_ref(v_a_2764_);
lean_inc(v_a_2763_);
lean_inc_ref(v_a_2762_);
lean_inc(v_a_2761_);
lean_inc(v_a_2760_);
lean_inc(v_a_2759_);
v___x_2831_ = lean_apply_12(v___x_1226__overap_2830_, v_a_2759_, v_a_2760_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_, v_a_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_, lean_box(0));
return v___x_2831_;
}
else
{
lean_object* v___x_2832_; lean_object* v___x_2834_; 
lean_dec(v___x_2828_);
lean_dec_ref(v___x_2818_);
lean_dec_ref(v___f_2799_);
v___x_2832_ = lean_box(0);
if (v_isShared_2824_ == 0)
{
lean_ctor_set(v___x_2823_, 0, v___x_2832_);
v___x_2834_ = v___x_2823_;
goto v_reusejp_2833_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v___x_2832_);
v___x_2834_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2833_;
}
v_reusejp_2833_:
{
return v___x_2834_;
}
}
}
}
else
{
lean_object* v_a_2837_; lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2844_; 
lean_dec_ref(v___x_2818_);
lean_dec_ref(v___f_2799_);
lean_dec(v_v_2757_);
lean_dec(v_u_2756_);
v_a_2837_ = lean_ctor_get(v___x_2820_, 0);
v_isSharedCheck_2844_ = !lean_is_exclusive(v___x_2820_);
if (v_isSharedCheck_2844_ == 0)
{
v___x_2839_ = v___x_2820_;
v_isShared_2840_ = v_isSharedCheck_2844_;
goto v_resetjp_2838_;
}
else
{
lean_inc(v_a_2837_);
lean_dec(v___x_2820_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2844_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
lean_object* v___x_2842_; 
if (v_isShared_2840_ == 0)
{
v___x_2842_ = v___x_2839_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v_a_2837_);
v___x_2842_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
return v___x_2842_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___boxed(lean_object* v_u_2851_, lean_object* v_v_2852_, lean_object* v_f_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_, lean_object* v_a_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_){
_start:
{
lean_object* v_res_2866_; 
v_res_2866_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(v_u_2851_, v_v_2852_, v_f_2853_, v_a_2854_, v_a_2855_, v_a_2856_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_, v_a_2864_);
lean_dec(v_a_2864_);
lean_dec_ref(v_a_2863_);
lean_dec(v_a_2862_);
lean_dec_ref(v_a_2861_);
lean_dec(v_a_2860_);
lean_dec_ref(v_a_2859_);
lean_dec(v_a_2858_);
lean_dec_ref(v_a_2857_);
lean_dec(v_a_2856_);
lean_dec(v_a_2855_);
lean_dec(v_a_2854_);
return v_res_2866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(lean_object* v_e_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_){
_start:
{
lean_object* v___x_2871_; 
v___x_2871_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2868_, v_a_2869_);
if (lean_ptr_tag(v___x_2871_) == 0)
{
lean_object* v_a_2872_; lean_object* v___x_2874_; uint8_t v_isShared_2875_; uint8_t v_isSharedCheck_2894_; 
v_a_2872_ = lean_ctor_get(v___x_2871_, 0);
v_isSharedCheck_2894_ = !lean_is_exclusive(v___x_2871_);
if (v_isSharedCheck_2894_ == 0)
{
v___x_2874_ = v___x_2871_;
v_isShared_2875_ = v_isSharedCheck_2894_;
goto v_resetjp_2873_;
}
else
{
lean_inc(v_a_2872_);
lean_dec(v___x_2871_);
v___x_2874_ = lean_box(0);
v_isShared_2875_ = v_isSharedCheck_2894_;
goto v_resetjp_2873_;
}
v_resetjp_2873_:
{
lean_object* v_termMapInv_2876_; lean_object* v___x_2877_; 
v_termMapInv_2876_ = lean_ctor_get(v_a_2872_, 4);
lean_inc_ref(v_termMapInv_2876_);
lean_dec(v_a_2872_);
v___x_2877_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2876_, v_e_2867_);
lean_dec_ref(v_termMapInv_2876_);
if (lean_obj_tag(v___x_2877_) == 1)
{
lean_object* v_val_2878_; lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_2889_; 
v_val_2878_ = lean_ctor_get(v___x_2877_, 0);
v_isSharedCheck_2889_ = !lean_is_exclusive(v___x_2877_);
if (v_isSharedCheck_2889_ == 0)
{
v___x_2880_ = v___x_2877_;
v_isShared_2881_ = v_isSharedCheck_2889_;
goto v_resetjp_2879_;
}
else
{
lean_inc(v_val_2878_);
lean_dec(v___x_2877_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_2889_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v_fst_2882_; lean_object* v___x_2884_; 
v_fst_2882_ = lean_ctor_get(v_val_2878_, 0);
lean_inc(v_fst_2882_);
lean_dec(v_val_2878_);
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 0, v_fst_2882_);
v___x_2884_ = v___x_2880_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2888_; 
v_reuseFailAlloc_2888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2888_, 0, v_fst_2882_);
v___x_2884_ = v_reuseFailAlloc_2888_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
lean_object* v___x_2886_; 
if (v_isShared_2875_ == 0)
{
lean_ctor_set(v___x_2874_, 0, v___x_2884_);
v___x_2886_ = v___x_2874_;
goto v_reusejp_2885_;
}
else
{
lean_object* v_reuseFailAlloc_2887_; 
v_reuseFailAlloc_2887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2887_, 0, v___x_2884_);
v___x_2886_ = v_reuseFailAlloc_2887_;
goto v_reusejp_2885_;
}
v_reusejp_2885_:
{
return v___x_2886_;
}
}
}
}
else
{
lean_object* v___x_2890_; lean_object* v___x_2892_; 
lean_dec(v___x_2877_);
v___x_2890_ = lean_box(0);
if (v_isShared_2875_ == 0)
{
lean_ctor_set(v___x_2874_, 0, v___x_2890_);
v___x_2892_ = v___x_2874_;
goto v_reusejp_2891_;
}
else
{
lean_object* v_reuseFailAlloc_2893_; 
v_reuseFailAlloc_2893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2893_, 0, v___x_2890_);
v___x_2892_ = v_reuseFailAlloc_2893_;
goto v_reusejp_2891_;
}
v_reusejp_2891_:
{
return v___x_2892_;
}
}
}
}
else
{
lean_object* v_a_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2902_; 
v_a_2895_ = lean_ctor_get(v___x_2871_, 0);
v_isSharedCheck_2902_ = !lean_is_exclusive(v___x_2871_);
if (v_isSharedCheck_2902_ == 0)
{
v___x_2897_ = v___x_2871_;
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_a_2895_);
lean_dec(v___x_2871_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2900_; 
if (v_isShared_2898_ == 0)
{
v___x_2900_ = v___x_2897_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_a_2895_);
v___x_2900_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
return v___x_2900_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg___boxed(lean_object* v_e_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_){
_start:
{
lean_object* v_res_2907_; 
v_res_2907_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2903_, v_a_2904_, v_a_2905_);
lean_dec_ref(v_a_2905_);
lean_dec(v_a_2904_);
lean_dec_ref(v_e_2903_);
return v_res_2907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(lean_object* v_e_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_, lean_object* v_a_2918_){
_start:
{
lean_object* v___x_2920_; 
v___x_2920_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2908_, v_a_2909_, v_a_2917_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___boxed(lean_object* v_e_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_){
_start:
{
lean_object* v_res_2933_; 
v_res_2933_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(v_e_2921_, v_a_2922_, v_a_2923_, v_a_2924_, v_a_2925_, v_a_2926_, v_a_2927_, v_a_2928_, v_a_2929_, v_a_2930_, v_a_2931_);
lean_dec(v_a_2931_);
lean_dec_ref(v_a_2930_);
lean_dec(v_a_2929_);
lean_dec_ref(v_a_2928_);
lean_dec(v_a_2927_);
lean_dec_ref(v_a_2926_);
lean_dec(v_a_2925_);
lean_dec_ref(v_a_2924_);
lean_dec(v_a_2923_);
lean_dec(v_a_2922_);
lean_dec_ref(v_e_2921_);
return v_res_2933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(lean_object* v_u_2934_, lean_object* v_v_2935_, lean_object* v_a_2936_, lean_object* v_a_2937_, lean_object* v_a_2938_, lean_object* v_a_2939_, lean_object* v_a_2940_, lean_object* v_a_2941_, lean_object* v_a_2942_, lean_object* v_a_2943_, lean_object* v_a_2944_, lean_object* v_a_2945_, lean_object* v_a_2946_){
_start:
{
lean_object* v___x_2951_; 
v___x_2951_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2934_, v_a_2936_, v_a_2937_, v_a_2945_);
if (lean_ptr_tag(v___x_2951_) == 0)
{
lean_object* v_a_2952_; lean_object* v___x_2953_; 
v_a_2952_ = lean_ctor_get(v___x_2951_, 0);
lean_inc(v_a_2952_);
lean_dec_ref_known(v___x_2951_, 1);
v___x_2953_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2935_, v_a_2936_, v_a_2937_, v_a_2945_);
if (lean_ptr_tag(v___x_2953_) == 0)
{
lean_object* v_a_2954_; lean_object* v___x_3037_; 
v_a_2954_ = lean_ctor_get(v___x_2953_, 0);
lean_inc(v_a_2954_);
lean_dec_ref_known(v___x_2953_, 1);
v___x_3037_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_2952_, v_a_2937_);
if (lean_ptr_tag(v___x_3037_) == 0)
{
lean_object* v_a_3038_; uint8_t v___x_3039_; 
v_a_3038_ = lean_ctor_get(v___x_3037_, 0);
lean_inc(v_a_3038_);
lean_dec_ref_known(v___x_3037_, 1);
v___x_3039_ = lean_unbox(v_a_3038_);
lean_dec(v_a_3038_);
if (v___x_3039_ == 0)
{
goto v___jp_2955_;
}
else
{
lean_object* v___x_3040_; 
v___x_3040_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_2954_, v_a_2937_);
if (lean_ptr_tag(v___x_3040_) == 0)
{
lean_object* v_a_3041_; uint8_t v___x_3042_; 
v_a_3041_ = lean_ctor_get(v___x_3040_, 0);
lean_inc(v_a_3041_);
lean_dec_ref_known(v___x_3040_, 1);
v___x_3042_ = lean_unbox(v_a_3041_);
lean_dec(v_a_3041_);
if (v___x_3042_ == 0)
{
goto v___jp_2955_;
}
else
{
lean_object* v___x_3043_; 
v___x_3043_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_2952_, v_a_2954_, v_a_2937_);
lean_dec(v_a_2954_);
lean_dec(v_a_2952_);
if (lean_ptr_tag(v___x_3043_) == 0)
{
lean_object* v_a_3044_; lean_object* v___x_3046_; uint8_t v_isShared_3047_; uint8_t v_isSharedCheck_3055_; 
v_a_3044_ = lean_ctor_get(v___x_3043_, 0);
v_isSharedCheck_3055_ = !lean_is_exclusive(v___x_3043_);
if (v_isSharedCheck_3055_ == 0)
{
v___x_3046_ = v___x_3043_;
v_isShared_3047_ = v_isSharedCheck_3055_;
goto v_resetjp_3045_;
}
else
{
lean_inc(v_a_3044_);
lean_dec(v___x_3043_);
v___x_3046_ = lean_box(0);
v_isShared_3047_ = v_isSharedCheck_3055_;
goto v_resetjp_3045_;
}
v_resetjp_3045_:
{
uint8_t v___x_3048_; 
v___x_3048_ = lean_unbox(v_a_3044_);
lean_dec(v_a_3044_);
if (v___x_3048_ == 0)
{
lean_object* v___x_3049_; lean_object* v___x_3050_; 
lean_del_object(v___x_3046_);
v___x_3049_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3049_, 0, v_u_2934_);
lean_ctor_set(v___x_3049_, 1, v_v_2935_);
v___x_3050_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_3049_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_, v_a_2942_, v_a_2943_, v_a_2944_, v_a_2945_, v_a_2946_);
return v___x_3050_;
}
else
{
lean_object* v___x_3051_; lean_object* v___x_3053_; 
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v___x_3051_ = lean_box(0);
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 0, v___x_3051_);
v___x_3053_ = v___x_3046_;
goto v_reusejp_3052_;
}
else
{
lean_object* v_reuseFailAlloc_3054_; 
v_reuseFailAlloc_3054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3054_, 0, v___x_3051_);
v___x_3053_ = v_reuseFailAlloc_3054_;
goto v_reusejp_3052_;
}
v_reusejp_3052_:
{
return v___x_3053_;
}
}
}
}
else
{
lean_object* v_a_3056_; lean_object* v___x_3058_; uint8_t v_isShared_3059_; uint8_t v_isSharedCheck_3063_; 
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3056_ = lean_ctor_get(v___x_3043_, 0);
v_isSharedCheck_3063_ = !lean_is_exclusive(v___x_3043_);
if (v_isSharedCheck_3063_ == 0)
{
v___x_3058_ = v___x_3043_;
v_isShared_3059_ = v_isSharedCheck_3063_;
goto v_resetjp_3057_;
}
else
{
lean_inc(v_a_3056_);
lean_dec(v___x_3043_);
v___x_3058_ = lean_box(0);
v_isShared_3059_ = v_isSharedCheck_3063_;
goto v_resetjp_3057_;
}
v_resetjp_3057_:
{
lean_object* v___x_3061_; 
if (v_isShared_3059_ == 0)
{
v___x_3061_ = v___x_3058_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v_a_3056_);
v___x_3061_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
return v___x_3061_;
}
}
}
}
}
else
{
lean_object* v_a_3064_; lean_object* v___x_3066_; uint8_t v_isShared_3067_; uint8_t v_isSharedCheck_3071_; 
lean_dec(v_a_2954_);
lean_dec(v_a_2952_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3064_ = lean_ctor_get(v___x_3040_, 0);
v_isSharedCheck_3071_ = !lean_is_exclusive(v___x_3040_);
if (v_isSharedCheck_3071_ == 0)
{
v___x_3066_ = v___x_3040_;
v_isShared_3067_ = v_isSharedCheck_3071_;
goto v_resetjp_3065_;
}
else
{
lean_inc(v_a_3064_);
lean_dec(v___x_3040_);
v___x_3066_ = lean_box(0);
v_isShared_3067_ = v_isSharedCheck_3071_;
goto v_resetjp_3065_;
}
v_resetjp_3065_:
{
lean_object* v___x_3069_; 
if (v_isShared_3067_ == 0)
{
v___x_3069_ = v___x_3066_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v_a_3064_);
v___x_3069_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
return v___x_3069_;
}
}
}
}
}
else
{
lean_object* v_a_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3079_; 
lean_dec(v_a_2954_);
lean_dec(v_a_2952_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3072_ = lean_ctor_get(v___x_3037_, 0);
v_isSharedCheck_3079_ = !lean_is_exclusive(v___x_3037_);
if (v_isSharedCheck_3079_ == 0)
{
v___x_3074_ = v___x_3037_;
v_isShared_3075_ = v_isSharedCheck_3079_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_a_3072_);
lean_dec(v___x_3037_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3079_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v___x_3077_; 
if (v_isShared_3075_ == 0)
{
v___x_3077_ = v___x_3074_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3078_; 
v_reuseFailAlloc_3078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3078_, 0, v_a_3072_);
v___x_3077_ = v_reuseFailAlloc_3078_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
return v___x_3077_;
}
}
}
v___jp_2955_:
{
lean_object* v___x_2956_; 
v___x_2956_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_a_2952_, v_a_2937_, v_a_2945_);
lean_dec(v_a_2952_);
if (lean_ptr_tag(v___x_2956_) == 0)
{
lean_object* v_a_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_3028_; 
v_a_2957_ = lean_ctor_get(v___x_2956_, 0);
v_isSharedCheck_3028_ = !lean_is_exclusive(v___x_2956_);
if (v_isSharedCheck_3028_ == 0)
{
v___x_2959_ = v___x_2956_;
v_isShared_2960_ = v_isSharedCheck_3028_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_a_2957_);
lean_dec(v___x_2956_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_3028_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
if (lean_obj_tag(v_a_2957_) == 1)
{
lean_object* v_val_2961_; lean_object* v___x_2962_; 
lean_del_object(v___x_2959_);
v_val_2961_ = lean_ctor_get(v_a_2957_, 0);
lean_inc(v_val_2961_);
lean_dec_ref_known(v_a_2957_, 1);
v___x_2962_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_a_2954_, v_a_2937_, v_a_2945_);
lean_dec(v_a_2954_);
if (lean_ptr_tag(v___x_2962_) == 0)
{
lean_object* v_a_2963_; lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_3015_; 
v_a_2963_ = lean_ctor_get(v___x_2962_, 0);
v_isSharedCheck_3015_ = !lean_is_exclusive(v___x_2962_);
if (v_isSharedCheck_3015_ == 0)
{
v___x_2965_ = v___x_2962_;
v_isShared_2966_ = v_isSharedCheck_3015_;
goto v_resetjp_2964_;
}
else
{
lean_inc(v_a_2963_);
lean_dec(v___x_2962_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_3015_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
if (lean_obj_tag(v_a_2963_) == 1)
{
lean_object* v_val_2967_; lean_object* v___x_2968_; 
lean_del_object(v___x_2965_);
v_val_2967_ = lean_ctor_get(v_a_2963_, 0);
lean_inc(v_val_2967_);
lean_dec_ref_known(v_a_2963_, 1);
v___x_2968_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2961_, v_a_2937_);
if (lean_ptr_tag(v___x_2968_) == 0)
{
lean_object* v_a_2969_; uint8_t v___x_2970_; 
v_a_2969_ = lean_ctor_get(v___x_2968_, 0);
lean_inc(v_a_2969_);
lean_dec_ref_known(v___x_2968_, 1);
v___x_2970_ = lean_unbox(v_a_2969_);
lean_dec(v_a_2969_);
if (v___x_2970_ == 0)
{
lean_dec(v_val_2967_);
lean_dec(v_val_2961_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
goto v___jp_2948_;
}
else
{
lean_object* v___x_2971_; 
v___x_2971_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2967_, v_a_2937_);
if (lean_ptr_tag(v___x_2971_) == 0)
{
lean_object* v_a_2972_; uint8_t v___x_2973_; 
v_a_2972_ = lean_ctor_get(v___x_2971_, 0);
lean_inc(v_a_2972_);
lean_dec_ref_known(v___x_2971_, 1);
v___x_2973_ = lean_unbox(v_a_2972_);
lean_dec(v_a_2972_);
if (v___x_2973_ == 0)
{
lean_dec(v_val_2967_);
lean_dec(v_val_2961_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
goto v___jp_2948_;
}
else
{
lean_object* v___x_2974_; 
v___x_2974_ = l_Lean_Meta_Grind_isEqv___redArg(v_val_2961_, v_val_2967_, v_a_2937_);
lean_dec(v_val_2967_);
lean_dec(v_val_2961_);
if (lean_ptr_tag(v___x_2974_) == 0)
{
lean_object* v_a_2975_; lean_object* v___x_2977_; uint8_t v_isShared_2978_; uint8_t v_isSharedCheck_2986_; 
v_a_2975_ = lean_ctor_get(v___x_2974_, 0);
v_isSharedCheck_2986_ = !lean_is_exclusive(v___x_2974_);
if (v_isSharedCheck_2986_ == 0)
{
v___x_2977_ = v___x_2974_;
v_isShared_2978_ = v_isSharedCheck_2986_;
goto v_resetjp_2976_;
}
else
{
lean_inc(v_a_2975_);
lean_dec(v___x_2974_);
v___x_2977_ = lean_box(0);
v_isShared_2978_ = v_isSharedCheck_2986_;
goto v_resetjp_2976_;
}
v_resetjp_2976_:
{
uint8_t v___x_2979_; 
v___x_2979_ = lean_unbox(v_a_2975_);
lean_dec(v_a_2975_);
if (v___x_2979_ == 0)
{
lean_object* v___x_2980_; lean_object* v___x_2981_; 
lean_del_object(v___x_2977_);
v___x_2980_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2980_, 0, v_u_2934_);
lean_ctor_set(v___x_2980_, 1, v_v_2935_);
v___x_2981_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2980_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_, v_a_2942_, v_a_2943_, v_a_2944_, v_a_2945_, v_a_2946_);
return v___x_2981_;
}
else
{
lean_object* v___x_2982_; lean_object* v___x_2984_; 
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v___x_2982_ = lean_box(0);
if (v_isShared_2978_ == 0)
{
lean_ctor_set(v___x_2977_, 0, v___x_2982_);
v___x_2984_ = v___x_2977_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2982_);
v___x_2984_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
return v___x_2984_;
}
}
}
}
else
{
lean_object* v_a_2987_; lean_object* v___x_2989_; uint8_t v_isShared_2990_; uint8_t v_isSharedCheck_2994_; 
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_2987_ = lean_ctor_get(v___x_2974_, 0);
v_isSharedCheck_2994_ = !lean_is_exclusive(v___x_2974_);
if (v_isSharedCheck_2994_ == 0)
{
v___x_2989_ = v___x_2974_;
v_isShared_2990_ = v_isSharedCheck_2994_;
goto v_resetjp_2988_;
}
else
{
lean_inc(v_a_2987_);
lean_dec(v___x_2974_);
v___x_2989_ = lean_box(0);
v_isShared_2990_ = v_isSharedCheck_2994_;
goto v_resetjp_2988_;
}
v_resetjp_2988_:
{
lean_object* v___x_2992_; 
if (v_isShared_2990_ == 0)
{
v___x_2992_ = v___x_2989_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v_a_2987_);
v___x_2992_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
return v___x_2992_;
}
}
}
}
}
else
{
lean_object* v_a_2995_; lean_object* v___x_2997_; uint8_t v_isShared_2998_; uint8_t v_isSharedCheck_3002_; 
lean_dec(v_val_2967_);
lean_dec(v_val_2961_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_2995_ = lean_ctor_get(v___x_2971_, 0);
v_isSharedCheck_3002_ = !lean_is_exclusive(v___x_2971_);
if (v_isSharedCheck_3002_ == 0)
{
v___x_2997_ = v___x_2971_;
v_isShared_2998_ = v_isSharedCheck_3002_;
goto v_resetjp_2996_;
}
else
{
lean_inc(v_a_2995_);
lean_dec(v___x_2971_);
v___x_2997_ = lean_box(0);
v_isShared_2998_ = v_isSharedCheck_3002_;
goto v_resetjp_2996_;
}
v_resetjp_2996_:
{
lean_object* v___x_3000_; 
if (v_isShared_2998_ == 0)
{
v___x_3000_ = v___x_2997_;
goto v_reusejp_2999_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v_a_2995_);
v___x_3000_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2999_;
}
v_reusejp_2999_:
{
return v___x_3000_;
}
}
}
}
}
else
{
lean_object* v_a_3003_; lean_object* v___x_3005_; uint8_t v_isShared_3006_; uint8_t v_isSharedCheck_3010_; 
lean_dec(v_val_2967_);
lean_dec(v_val_2961_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3003_ = lean_ctor_get(v___x_2968_, 0);
v_isSharedCheck_3010_ = !lean_is_exclusive(v___x_2968_);
if (v_isSharedCheck_3010_ == 0)
{
v___x_3005_ = v___x_2968_;
v_isShared_3006_ = v_isSharedCheck_3010_;
goto v_resetjp_3004_;
}
else
{
lean_inc(v_a_3003_);
lean_dec(v___x_2968_);
v___x_3005_ = lean_box(0);
v_isShared_3006_ = v_isSharedCheck_3010_;
goto v_resetjp_3004_;
}
v_resetjp_3004_:
{
lean_object* v___x_3008_; 
if (v_isShared_3006_ == 0)
{
v___x_3008_ = v___x_3005_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3009_; 
v_reuseFailAlloc_3009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3009_, 0, v_a_3003_);
v___x_3008_ = v_reuseFailAlloc_3009_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
return v___x_3008_;
}
}
}
}
else
{
lean_object* v___x_3011_; lean_object* v___x_3013_; 
lean_dec(v_a_2963_);
lean_dec(v_val_2961_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v___x_3011_ = lean_box(0);
if (v_isShared_2966_ == 0)
{
lean_ctor_set(v___x_2965_, 0, v___x_3011_);
v___x_3013_ = v___x_2965_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v___x_3011_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
return v___x_3013_;
}
}
}
}
else
{
lean_object* v_a_3016_; lean_object* v___x_3018_; uint8_t v_isShared_3019_; uint8_t v_isSharedCheck_3023_; 
lean_dec(v_val_2961_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3016_ = lean_ctor_get(v___x_2962_, 0);
v_isSharedCheck_3023_ = !lean_is_exclusive(v___x_2962_);
if (v_isSharedCheck_3023_ == 0)
{
v___x_3018_ = v___x_2962_;
v_isShared_3019_ = v_isSharedCheck_3023_;
goto v_resetjp_3017_;
}
else
{
lean_inc(v_a_3016_);
lean_dec(v___x_2962_);
v___x_3018_ = lean_box(0);
v_isShared_3019_ = v_isSharedCheck_3023_;
goto v_resetjp_3017_;
}
v_resetjp_3017_:
{
lean_object* v___x_3021_; 
if (v_isShared_3019_ == 0)
{
v___x_3021_ = v___x_3018_;
goto v_reusejp_3020_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_a_3016_);
v___x_3021_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3020_;
}
v_reusejp_3020_:
{
return v___x_3021_;
}
}
}
}
else
{
lean_object* v___x_3024_; lean_object* v___x_3026_; 
lean_dec(v_a_2957_);
lean_dec(v_a_2954_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v___x_3024_ = lean_box(0);
if (v_isShared_2960_ == 0)
{
lean_ctor_set(v___x_2959_, 0, v___x_3024_);
v___x_3026_ = v___x_2959_;
goto v_reusejp_3025_;
}
else
{
lean_object* v_reuseFailAlloc_3027_; 
v_reuseFailAlloc_3027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3027_, 0, v___x_3024_);
v___x_3026_ = v_reuseFailAlloc_3027_;
goto v_reusejp_3025_;
}
v_reusejp_3025_:
{
return v___x_3026_;
}
}
}
}
else
{
lean_object* v_a_3029_; lean_object* v___x_3031_; uint8_t v_isShared_3032_; uint8_t v_isSharedCheck_3036_; 
lean_dec(v_a_2954_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3029_ = lean_ctor_get(v___x_2956_, 0);
v_isSharedCheck_3036_ = !lean_is_exclusive(v___x_2956_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_3031_ = v___x_2956_;
v_isShared_3032_ = v_isSharedCheck_3036_;
goto v_resetjp_3030_;
}
else
{
lean_inc(v_a_3029_);
lean_dec(v___x_2956_);
v___x_3031_ = lean_box(0);
v_isShared_3032_ = v_isSharedCheck_3036_;
goto v_resetjp_3030_;
}
v_resetjp_3030_:
{
lean_object* v___x_3034_; 
if (v_isShared_3032_ == 0)
{
v___x_3034_ = v___x_3031_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_a_3029_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
}
}
}
else
{
lean_object* v_a_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3087_; 
lean_dec(v_a_2952_);
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3080_ = lean_ctor_get(v___x_2953_, 0);
v_isSharedCheck_3087_ = !lean_is_exclusive(v___x_2953_);
if (v_isSharedCheck_3087_ == 0)
{
v___x_3082_ = v___x_2953_;
v_isShared_3083_ = v_isSharedCheck_3087_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_a_3080_);
lean_dec(v___x_2953_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3087_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___x_3085_; 
if (v_isShared_3083_ == 0)
{
v___x_3085_ = v___x_3082_;
goto v_reusejp_3084_;
}
else
{
lean_object* v_reuseFailAlloc_3086_; 
v_reuseFailAlloc_3086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3086_, 0, v_a_3080_);
v___x_3085_ = v_reuseFailAlloc_3086_;
goto v_reusejp_3084_;
}
v_reusejp_3084_:
{
return v___x_3085_;
}
}
}
}
else
{
lean_object* v_a_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3095_; 
lean_dec(v_v_2935_);
lean_dec(v_u_2934_);
v_a_3088_ = lean_ctor_get(v___x_2951_, 0);
v_isSharedCheck_3095_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_3095_ == 0)
{
v___x_3090_ = v___x_2951_;
v_isShared_3091_ = v_isSharedCheck_3095_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_a_3088_);
lean_dec(v___x_2951_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3095_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v___x_3093_; 
if (v_isShared_3091_ == 0)
{
v___x_3093_ = v___x_3090_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3094_; 
v_reuseFailAlloc_3094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3094_, 0, v_a_3088_);
v___x_3093_ = v_reuseFailAlloc_3094_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
return v___x_3093_;
}
}
}
v___jp_2948_:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2949_ = lean_box(0);
v___x_2950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2949_);
return v___x_2950_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore___boxed(lean_object* v_u_3096_, lean_object* v_v_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v_res_3110_; 
v_res_3110_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3096_, v_v_3097_, v_a_3098_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_);
lean_dec(v_a_3108_);
lean_dec_ref(v_a_3107_);
lean_dec(v_a_3106_);
lean_dec_ref(v_a_3105_);
lean_dec(v_a_3104_);
lean_dec_ref(v_a_3103_);
lean_dec(v_a_3102_);
lean_dec_ref(v_a_3101_);
lean_dec(v_a_3100_);
lean_dec(v_a_3099_);
lean_dec(v_a_3098_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(lean_object* v_u_3111_, lean_object* v_v_3112_, lean_object* v_k_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_, lean_object* v_a_3120_, lean_object* v_a_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_){
_start:
{
uint8_t v___x_3126_; 
v___x_3126_ = lean_nat_dec_eq(v_u_3111_, v_v_3112_);
if (v___x_3126_ == 0)
{
lean_object* v___x_3127_; 
v___x_3127_ = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_, v_a_3119_, v_a_3120_, v_a_3121_, v_a_3122_, v_a_3123_, v_a_3124_);
if (lean_ptr_tag(v___x_3127_) == 0)
{
lean_object* v_a_3128_; lean_object* v___x_3130_; uint8_t v_isShared_3131_; uint8_t v_isSharedCheck_3167_; 
v_a_3128_ = lean_ctor_get(v___x_3127_, 0);
v_isSharedCheck_3167_ = !lean_is_exclusive(v___x_3127_);
if (v_isSharedCheck_3167_ == 0)
{
v___x_3130_ = v___x_3127_;
v_isShared_3131_ = v_isSharedCheck_3167_;
goto v_resetjp_3129_;
}
else
{
lean_inc(v_a_3128_);
lean_dec(v___x_3127_);
v___x_3130_ = lean_box(0);
v_isShared_3131_ = v_isSharedCheck_3167_;
goto v_resetjp_3129_;
}
v_resetjp_3129_:
{
uint8_t v___x_3132_; 
v___x_3132_ = lean_unbox(v_a_3128_);
lean_dec(v_a_3128_);
if (v___x_3132_ == 0)
{
lean_object* v___x_3133_; lean_object* v___x_3135_; 
lean_dec(v_v_3112_);
lean_dec(v_u_3111_);
v___x_3133_ = lean_box(0);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 0, v___x_3133_);
v___x_3135_ = v___x_3130_;
goto v_reusejp_3134_;
}
else
{
lean_object* v_reuseFailAlloc_3136_; 
v_reuseFailAlloc_3136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3136_, 0, v___x_3133_);
v___x_3135_ = v_reuseFailAlloc_3136_;
goto v_reusejp_3134_;
}
v_reusejp_3134_:
{
return v___x_3135_;
}
}
else
{
uint8_t v___x_3137_; 
v___x_3137_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_k_3113_);
if (v___x_3137_ == 0)
{
lean_object* v___x_3138_; lean_object* v___x_3140_; 
lean_dec(v_v_3112_);
lean_dec(v_u_3111_);
v___x_3138_ = lean_box(0);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 0, v___x_3138_);
v___x_3140_ = v___x_3130_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v___x_3138_);
v___x_3140_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
return v___x_3140_;
}
}
else
{
lean_object* v___x_3142_; 
lean_del_object(v___x_3130_);
v___x_3142_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_3112_, v_u_3111_, v_a_3114_, v_a_3115_, v_a_3123_);
if (lean_ptr_tag(v___x_3142_) == 0)
{
lean_object* v_a_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3158_; 
v_a_3143_ = lean_ctor_get(v___x_3142_, 0);
v_isSharedCheck_3158_ = !lean_is_exclusive(v___x_3142_);
if (v_isSharedCheck_3158_ == 0)
{
v___x_3145_ = v___x_3142_;
v_isShared_3146_ = v_isSharedCheck_3158_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_a_3143_);
lean_dec(v___x_3142_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3158_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
if (lean_obj_tag(v_a_3143_) == 1)
{
lean_object* v_val_3147_; uint8_t v___x_3148_; 
v_val_3147_ = lean_ctor_get(v_a_3143_, 0);
lean_inc(v_val_3147_);
lean_dec_ref_known(v_a_3143_, 1);
v___x_3148_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_val_3147_);
lean_dec(v_val_3147_);
if (v___x_3148_ == 0)
{
lean_object* v___x_3149_; lean_object* v___x_3151_; 
lean_dec(v_v_3112_);
lean_dec(v_u_3111_);
v___x_3149_ = lean_box(0);
if (v_isShared_3146_ == 0)
{
lean_ctor_set(v___x_3145_, 0, v___x_3149_);
v___x_3151_ = v___x_3145_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v___x_3149_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
else
{
lean_object* v___x_3153_; 
lean_del_object(v___x_3145_);
v___x_3153_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3111_, v_v_3112_, v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_, v_a_3119_, v_a_3120_, v_a_3121_, v_a_3122_, v_a_3123_, v_a_3124_);
return v___x_3153_;
}
}
else
{
lean_object* v___x_3154_; lean_object* v___x_3156_; 
lean_dec(v_a_3143_);
lean_dec(v_v_3112_);
lean_dec(v_u_3111_);
v___x_3154_ = lean_box(0);
if (v_isShared_3146_ == 0)
{
lean_ctor_set(v___x_3145_, 0, v___x_3154_);
v___x_3156_ = v___x_3145_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v___x_3154_);
v___x_3156_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
return v___x_3156_;
}
}
}
}
else
{
lean_object* v_a_3159_; lean_object* v___x_3161_; uint8_t v_isShared_3162_; uint8_t v_isSharedCheck_3166_; 
lean_dec(v_v_3112_);
lean_dec(v_u_3111_);
v_a_3159_ = lean_ctor_get(v___x_3142_, 0);
v_isSharedCheck_3166_ = !lean_is_exclusive(v___x_3142_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3161_ = v___x_3142_;
v_isShared_3162_ = v_isSharedCheck_3166_;
goto v_resetjp_3160_;
}
else
{
lean_inc(v_a_3159_);
lean_dec(v___x_3142_);
v___x_3161_ = lean_box(0);
v_isShared_3162_ = v_isSharedCheck_3166_;
goto v_resetjp_3160_;
}
v_resetjp_3160_:
{
lean_object* v___x_3164_; 
if (v_isShared_3162_ == 0)
{
v___x_3164_ = v___x_3161_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v_a_3159_);
v___x_3164_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
return v___x_3164_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3175_; 
lean_dec(v_v_3112_);
lean_dec(v_u_3111_);
v_a_3168_ = lean_ctor_get(v___x_3127_, 0);
v_isSharedCheck_3175_ = !lean_is_exclusive(v___x_3127_);
if (v_isSharedCheck_3175_ == 0)
{
v___x_3170_ = v___x_3127_;
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_a_3168_);
lean_dec(v___x_3127_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3173_; 
if (v_isShared_3171_ == 0)
{
v___x_3173_ = v___x_3170_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3174_; 
v_reuseFailAlloc_3174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3174_, 0, v_a_3168_);
v___x_3173_ = v_reuseFailAlloc_3174_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
return v___x_3173_;
}
}
}
}
else
{
lean_object* v___x_3176_; lean_object* v___x_3177_; 
lean_dec(v_v_3112_);
lean_dec(v_u_3111_);
v___x_3176_ = lean_box(0);
v___x_3177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3176_);
return v___x_3177_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq___boxed(lean_object* v_u_3178_, lean_object* v_v_3179_, lean_object* v_k_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_){
_start:
{
lean_object* v_res_3193_; 
v_res_3193_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3178_, v_v_3179_, v_k_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_, v_a_3191_);
lean_dec(v_a_3191_);
lean_dec_ref(v_a_3190_);
lean_dec(v_a_3189_);
lean_dec_ref(v_a_3188_);
lean_dec(v_a_3187_);
lean_dec_ref(v_a_3186_);
lean_dec(v_a_3185_);
lean_dec_ref(v_a_3184_);
lean_dec(v_a_3183_);
lean_dec(v_a_3182_);
lean_dec(v_a_3181_);
lean_dec_ref(v_k_3180_);
return v_res_3193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3194_, lean_object* v_vals_3195_, lean_object* v_k_3196_, lean_object* v_miss_3197_, size_t v_i_3198_){
_start:
{
size_t v___x_3203_; uint8_t v___x_3204_; 
v___x_3203_ = lean_array_size(v_keys_3194_);
v___x_3204_ = lean_usize_dec_lt(v_i_3198_, v___x_3203_);
if (v___x_3204_ == 0)
{
lean_inc(v_miss_3197_);
return v_miss_3197_;
}
else
{
lean_object* v_fst_3205_; lean_object* v_snd_3206_; lean_object* v_key_3207_; lean_object* v_fst_3208_; lean_object* v_snd_3209_; uint8_t v___x_3210_; 
v_fst_3205_ = lean_ctor_get(v_k_3196_, 0);
v_snd_3206_ = lean_ctor_get(v_k_3196_, 1);
v_key_3207_ = lean_array_uget_borrowed(v_keys_3194_, v_i_3198_);
v_fst_3208_ = lean_ctor_get(v_key_3207_, 0);
v_snd_3209_ = lean_ctor_get(v_key_3207_, 1);
v___x_3210_ = lean_nat_dec_eq(v_fst_3205_, v_fst_3208_);
if (v___x_3210_ == 0)
{
goto v___jp_3199_;
}
else
{
uint8_t v___x_3211_; 
v___x_3211_ = lean_nat_dec_eq(v_snd_3206_, v_snd_3209_);
if (v___x_3211_ == 0)
{
goto v___jp_3199_;
}
else
{
lean_object* v___x_3212_; lean_object* v___x_3213_; 
v___x_3212_ = lean_array_uget_borrowed(v_vals_3195_, v_i_3198_);
lean_inc(v___x_3212_);
v___x_3213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3213_, 0, v___x_3212_);
return v___x_3213_;
}
}
}
v___jp_3199_:
{
size_t v___x_3200_; size_t v___x_3201_; 
v___x_3200_ = ((size_t)1ULL);
v___x_3201_ = lean_usize_add(v_i_3198_, v___x_3200_);
v_i_3198_ = v___x_3201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3214_, lean_object* v_vals_3215_, lean_object* v_k_3216_, lean_object* v_miss_3217_, lean_object* v_i_3218_){
_start:
{
size_t v_i_boxed_3219_; lean_object* v_res_3220_; 
v_i_boxed_3219_ = lean_unbox_usize(v_i_3218_);
lean_dec(v_i_3218_);
v_res_3220_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_3214_, v_vals_3215_, v_k_3216_, v_miss_3217_, v_i_boxed_3219_);
lean_dec(v_miss_3217_);
lean_dec_ref(v_k_3216_);
lean_dec_ref(v_vals_3215_);
lean_dec_ref(v_keys_3214_);
return v_res_3220_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(lean_object* v_x_3221_, size_t v_x_3222_, lean_object* v_x_3223_){
_start:
{
if (lean_ptr_tag(v_x_3221_) == 0)
{
lean_object* v_es_3224_; lean_object* v___x_3225_; size_t v___x_3226_; size_t v___x_3227_; lean_object* v_j_3228_; lean_object* v___x_3229_; 
v_es_3224_ = lean_ctor_get(v_x_3221_, 0);
v___x_3225_ = lean_box(2);
v___x_3226_ = ((size_t)31ULL);
v___x_3227_ = lean_usize_land(v_x_3222_, v___x_3226_);
v_j_3228_ = lean_usize_to_nat(v___x_3227_);
v___x_3229_ = lean_array_get_borrowed(v___x_3225_, v_es_3224_, v_j_3228_);
lean_dec(v_j_3228_);
switch(lean_obj_tag(v___x_3229_))
{
case 0:
{
lean_object* v_key_3230_; lean_object* v_val_3231_; lean_object* v_fst_3232_; lean_object* v_snd_3233_; lean_object* v_fst_3234_; lean_object* v_snd_3235_; uint8_t v___x_3236_; 
v_key_3230_ = lean_ctor_get(v___x_3229_, 0);
v_val_3231_ = lean_ctor_get(v___x_3229_, 1);
v_fst_3232_ = lean_ctor_get(v_x_3223_, 0);
v_snd_3233_ = lean_ctor_get(v_x_3223_, 1);
v_fst_3234_ = lean_ctor_get(v_key_3230_, 0);
v_snd_3235_ = lean_ctor_get(v_key_3230_, 1);
v___x_3236_ = lean_nat_dec_eq(v_fst_3232_, v_fst_3234_);
if (v___x_3236_ == 0)
{
lean_object* v___x_3237_; 
v___x_3237_ = lean_box(0);
return v___x_3237_;
}
else
{
uint8_t v___x_3238_; 
v___x_3238_ = lean_nat_dec_eq(v_snd_3233_, v_snd_3235_);
if (v___x_3238_ == 0)
{
lean_object* v___x_3239_; 
v___x_3239_ = lean_box(0);
return v___x_3239_;
}
else
{
lean_object* v___x_3240_; 
lean_inc(v_val_3231_);
v___x_3240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3240_, 0, v_val_3231_);
return v___x_3240_;
}
}
}
case 1:
{
lean_object* v_node_3241_; size_t v___x_3242_; size_t v___x_3243_; 
v_node_3241_ = lean_ctor_get(v___x_3229_, 0);
v___x_3242_ = ((size_t)5ULL);
v___x_3243_ = lean_usize_shift_right(v_x_3222_, v___x_3242_);
v_x_3221_ = v_node_3241_;
v_x_3222_ = v___x_3243_;
goto _start;
}
case 2:
{
lean_object* v___x_3245_; 
v___x_3245_ = lean_box(0);
return v___x_3245_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3246_; lean_object* v_vs_3247_; lean_object* v___x_3248_; size_t v_i_3249_; lean_object* v___x_3250_; 
v_ks_3246_ = lean_ctor_get(v_x_3221_, 0);
v_vs_3247_ = lean_ctor_get(v_x_3221_, 1);
v___x_3248_ = lean_box(0);
v_i_3249_ = ((size_t)0ULL);
v___x_3250_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_ks_3246_, v_vs_3247_, v_x_3223_, v___x_3248_, v_i_3249_);
return v___x_3250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg___boxed(lean_object* v_x_3251_, lean_object* v_x_3252_, lean_object* v_x_3253_){
_start:
{
size_t v_x_3342__boxed_3254_; lean_object* v_res_3255_; 
v_x_3342__boxed_3254_ = lean_unbox_usize(v_x_3252_);
lean_dec(v_x_3252_);
v_res_3255_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3251_, v_x_3342__boxed_3254_, v_x_3253_);
lean_dec_ref(v_x_3253_);
lean_dec_ref(v_x_3251_);
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(lean_object* v_x_3256_, lean_object* v_x_3257_){
_start:
{
lean_object* v_fst_3258_; lean_object* v_snd_3259_; uint64_t v___x_3260_; uint64_t v___x_3261_; uint64_t v___x_3262_; size_t v___x_3263_; lean_object* v___x_3264_; 
v_fst_3258_ = lean_ctor_get(v_x_3257_, 0);
v_snd_3259_ = lean_ctor_get(v_x_3257_, 1);
v___x_3260_ = lean_uint64_of_nat(v_fst_3258_);
v___x_3261_ = lean_uint64_of_nat(v_snd_3259_);
v___x_3262_ = lean_uint64_mix_hash(v___x_3260_, v___x_3261_);
v___x_3263_ = lean_uint64_to_usize(v___x_3262_);
v___x_3264_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3256_, v___x_3263_, v_x_3257_);
return v___x_3264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg___boxed(lean_object* v_x_3265_, lean_object* v_x_3266_){
_start:
{
lean_object* v_res_3267_; 
v_res_3267_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_3265_, v_x_3266_);
lean_dec_ref(v_x_3266_);
lean_dec_ref(v_x_3265_);
return v_res_3267_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(lean_object* v_u_3268_, lean_object* v_v_3269_, lean_object* v_k_3270_, lean_object* v_as_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_){
_start:
{
if (!lean_is_scalar(v_as_3271_))
{
lean_object* v_head_3286_; lean_object* v_tail_3287_; lean_object* v_fst_3288_; lean_object* v_snd_3289_; lean_object* v___x_3290_; 
v_head_3286_ = lean_ctor_get(v_as_3271_, 0);
lean_inc(v_head_3286_);
v_tail_3287_ = lean_ctor_get(v_as_3271_, 1);
lean_inc(v_tail_3287_);
lean_dec_ref_known(v_as_3271_, 2);
v_fst_3288_ = lean_ctor_get(v_head_3286_, 0);
lean_inc(v_fst_3288_);
v_snd_3289_ = lean_ctor_get(v_head_3286_, 1);
lean_inc(v_snd_3289_);
lean_dec(v_head_3286_);
lean_inc(v_v_3269_);
lean_inc(v_u_3268_);
v___x_3290_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_3268_, v_v_3269_, v_k_3270_, v_fst_3288_, v_snd_3289_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_);
if (lean_ptr_tag(v___x_3290_) == 0)
{
lean_dec_ref_known(v___x_3290_, 1);
v_as_3271_ = v_tail_3287_;
goto _start;
}
else
{
lean_dec(v_tail_3287_);
lean_dec(v_v_3269_);
lean_dec(v_u_3268_);
return v___x_3290_;
}
}
else
{
lean_object* v___x_3284_; lean_object* v___x_3285_; 
lean_dec(v_v_3269_);
lean_dec(v_u_3268_);
v___x_3284_ = lean_box(0);
v___x_3285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3285_, 0, v___x_3284_);
return v___x_3285_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1___boxed(lean_object* v_u_3292_, lean_object* v_v_3293_, lean_object* v_k_3294_, lean_object* v_as_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v_res_3308_; 
v_res_3308_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_3292_, v_v_3293_, v_k_3294_, v_as_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_);
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec(v___y_3304_);
lean_dec_ref(v___y_3303_);
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec_ref(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec(v___y_3297_);
lean_dec(v___y_3296_);
lean_dec_ref(v_k_3294_);
return v_res_3308_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(lean_object* v_u_3309_, lean_object* v_v_3310_, lean_object* v_k_3311_, lean_object* v_as_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_){
_start:
{
if (!lean_is_scalar(v_as_3312_))
{
lean_object* v_head_3327_; lean_object* v_tail_3328_; lean_object* v_fst_3329_; lean_object* v_snd_3330_; lean_object* v___x_3331_; 
v_head_3327_ = lean_ctor_get(v_as_3312_, 0);
lean_inc(v_head_3327_);
v_tail_3328_ = lean_ctor_get(v_as_3312_, 1);
lean_inc(v_tail_3328_);
lean_dec_ref_known(v_as_3312_, 2);
v_fst_3329_ = lean_ctor_get(v_head_3327_, 0);
lean_inc(v_fst_3329_);
v_snd_3330_ = lean_ctor_get(v_head_3327_, 1);
lean_inc(v_snd_3330_);
lean_dec(v_head_3327_);
lean_inc(v_v_3310_);
lean_inc(v_u_3309_);
v___x_3331_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_3309_, v_v_3310_, v_k_3311_, v_fst_3329_, v_snd_3330_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_);
if (lean_ptr_tag(v___x_3331_) == 0)
{
lean_dec_ref_known(v___x_3331_, 1);
v_as_3312_ = v_tail_3328_;
goto _start;
}
else
{
lean_dec(v_tail_3328_);
lean_dec(v_v_3310_);
lean_dec(v_u_3309_);
return v___x_3331_;
}
}
else
{
lean_object* v___x_3325_; lean_object* v___x_3326_; 
lean_dec(v_v_3310_);
lean_dec(v_u_3309_);
v___x_3325_ = lean_box(0);
v___x_3326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3326_, 0, v___x_3325_);
return v___x_3326_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2___boxed(lean_object* v_u_3333_, lean_object* v_v_3334_, lean_object* v_k_3335_, lean_object* v_as_3336_, lean_object* v___y_3337_, lean_object* v___y_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_){
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_3333_, v_v_3334_, v_k_3335_, v_as_3336_, v___y_3337_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
lean_dec(v___y_3347_);
lean_dec_ref(v___y_3346_);
lean_dec(v___y_3345_);
lean_dec_ref(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec_ref(v___y_3342_);
lean_dec(v___y_3341_);
lean_dec_ref(v___y_3340_);
lean_dec(v___y_3339_);
lean_dec(v___y_3338_);
lean_dec(v___y_3337_);
lean_dec_ref(v_k_3335_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(lean_object* v_u_3350_, lean_object* v_v_3351_, lean_object* v_k_3352_, lean_object* v_a_3353_, lean_object* v_a_3354_, lean_object* v_a_3355_, lean_object* v_a_3356_, lean_object* v_a_3357_, lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v_a_3360_, lean_object* v_a_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_){
_start:
{
lean_object* v___x_3383_; 
v___x_3383_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3353_, v_a_3354_, v_a_3362_);
if (lean_ptr_tag(v___x_3383_) == 0)
{
lean_object* v_a_3384_; lean_object* v_cnstrsOf_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; 
v_a_3384_ = lean_ctor_get(v___x_3383_, 0);
lean_inc(v_a_3384_);
lean_dec_ref_known(v___x_3383_, 1);
v_cnstrsOf_3385_ = lean_ctor_get(v_a_3384_, 4);
lean_inc_ref(v_cnstrsOf_3385_);
lean_dec(v_a_3384_);
lean_inc(v_v_3351_);
lean_inc(v_u_3350_);
v___x_3386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3386_, 0, v_u_3350_);
lean_ctor_set(v___x_3386_, 1, v_v_3351_);
v___x_3387_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_3385_, v___x_3386_);
lean_dec_ref_known(v___x_3386_, 2);
lean_dec_ref(v_cnstrsOf_3385_);
if (lean_obj_tag(v___x_3387_) == 1)
{
lean_object* v_val_3388_; lean_object* v___x_3389_; 
v_val_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_val_3388_);
lean_dec_ref_known(v___x_3387_, 1);
lean_inc(v_v_3351_);
lean_inc(v_u_3350_);
v___x_3389_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_3350_, v_v_3351_, v_k_3352_, v_val_3388_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_, v_a_3362_, v_a_3363_);
if (lean_ptr_tag(v___x_3389_) == 0)
{
lean_dec_ref_known(v___x_3389_, 1);
goto v___jp_3365_;
}
else
{
lean_dec(v_v_3351_);
lean_dec(v_u_3350_);
return v___x_3389_;
}
}
else
{
lean_dec(v___x_3387_);
goto v___jp_3365_;
}
}
else
{
lean_object* v_a_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3397_; 
lean_dec(v_v_3351_);
lean_dec(v_u_3350_);
v_a_3390_ = lean_ctor_get(v___x_3383_, 0);
v_isSharedCheck_3397_ = !lean_is_exclusive(v___x_3383_);
if (v_isSharedCheck_3397_ == 0)
{
v___x_3392_ = v___x_3383_;
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_a_3390_);
lean_dec(v___x_3383_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3395_; 
if (v_isShared_3393_ == 0)
{
v___x_3395_ = v___x_3392_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_a_3390_);
v___x_3395_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
return v___x_3395_;
}
}
}
v___jp_3365_:
{
lean_object* v___x_3366_; 
v___x_3366_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3353_, v_a_3354_, v_a_3362_);
if (lean_ptr_tag(v___x_3366_) == 0)
{
lean_object* v_a_3367_; lean_object* v_cnstrsOf_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; 
v_a_3367_ = lean_ctor_get(v___x_3366_, 0);
lean_inc(v_a_3367_);
lean_dec_ref_known(v___x_3366_, 1);
v_cnstrsOf_3368_ = lean_ctor_get(v_a_3367_, 4);
lean_inc_ref(v_cnstrsOf_3368_);
lean_dec(v_a_3367_);
lean_inc(v_u_3350_);
lean_inc(v_v_3351_);
v___x_3369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3369_, 0, v_v_3351_);
lean_ctor_set(v___x_3369_, 1, v_u_3350_);
v___x_3370_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_3368_, v___x_3369_);
lean_dec_ref_known(v___x_3369_, 2);
lean_dec_ref(v_cnstrsOf_3368_);
if (lean_obj_tag(v___x_3370_) == 1)
{
lean_object* v_val_3371_; lean_object* v___x_3372_; 
v_val_3371_ = lean_ctor_get(v___x_3370_, 0);
lean_inc(v_val_3371_);
lean_dec_ref_known(v___x_3370_, 1);
lean_inc(v_v_3351_);
lean_inc(v_u_3350_);
v___x_3372_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_3350_, v_v_3351_, v_k_3352_, v_val_3371_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_, v_a_3362_, v_a_3363_);
if (lean_ptr_tag(v___x_3372_) == 0)
{
lean_object* v___x_3373_; 
lean_dec_ref_known(v___x_3372_, 1);
v___x_3373_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3350_, v_v_3351_, v_k_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_, v_a_3362_, v_a_3363_);
return v___x_3373_;
}
else
{
lean_dec(v_v_3351_);
lean_dec(v_u_3350_);
return v___x_3372_;
}
}
else
{
lean_object* v___x_3374_; 
lean_dec(v___x_3370_);
v___x_3374_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3350_, v_v_3351_, v_k_3352_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_, v_a_3362_, v_a_3363_);
return v___x_3374_;
}
}
else
{
lean_object* v_a_3375_; lean_object* v___x_3377_; uint8_t v_isShared_3378_; uint8_t v_isSharedCheck_3382_; 
lean_dec(v_v_3351_);
lean_dec(v_u_3350_);
v_a_3375_ = lean_ctor_get(v___x_3366_, 0);
v_isSharedCheck_3382_ = !lean_is_exclusive(v___x_3366_);
if (v_isSharedCheck_3382_ == 0)
{
v___x_3377_ = v___x_3366_;
v_isShared_3378_ = v_isSharedCheck_3382_;
goto v_resetjp_3376_;
}
else
{
lean_inc(v_a_3375_);
lean_dec(v___x_3366_);
v___x_3377_ = lean_box(0);
v_isShared_3378_ = v_isSharedCheck_3382_;
goto v_resetjp_3376_;
}
v_resetjp_3376_:
{
lean_object* v___x_3380_; 
if (v_isShared_3378_ == 0)
{
v___x_3380_ = v___x_3377_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v_a_3375_);
v___x_3380_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
return v___x_3380_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate___boxed(lean_object* v_u_3398_, lean_object* v_v_3399_, lean_object* v_k_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_, lean_object* v_a_3409_, lean_object* v_a_3410_, lean_object* v_a_3411_, lean_object* v_a_3412_){
_start:
{
lean_object* v_res_3413_; 
v_res_3413_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3398_, v_v_3399_, v_k_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_, v_a_3408_, v_a_3409_, v_a_3410_, v_a_3411_);
lean_dec(v_a_3411_);
lean_dec_ref(v_a_3410_);
lean_dec(v_a_3409_);
lean_dec_ref(v_a_3408_);
lean_dec(v_a_3407_);
lean_dec_ref(v_a_3406_);
lean_dec(v_a_3405_);
lean_dec_ref(v_a_3404_);
lean_dec(v_a_3403_);
lean_dec(v_a_3402_);
lean_dec(v_a_3401_);
lean_dec_ref(v_k_3400_);
return v_res_3413_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(lean_object* v_00_u03b2_3414_, lean_object* v_x_3415_, lean_object* v_x_3416_){
_start:
{
lean_object* v___x_3417_; 
v___x_3417_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_3415_, v_x_3416_);
return v___x_3417_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___boxed(lean_object* v_00_u03b2_3418_, lean_object* v_x_3419_, lean_object* v_x_3420_){
_start:
{
lean_object* v_res_3421_; 
v_res_3421_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(v_00_u03b2_3418_, v_x_3419_, v_x_3420_);
lean_dec_ref(v_x_3420_);
lean_dec_ref(v_x_3419_);
return v_res_3421_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(lean_object* v_00_u03b2_3422_, lean_object* v_x_3423_, size_t v_x_3424_, lean_object* v_x_3425_){
_start:
{
lean_object* v___x_3426_; 
v___x_3426_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3423_, v_x_3424_, v_x_3425_);
return v___x_3426_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3427_, lean_object* v_x_3428_, lean_object* v_x_3429_, lean_object* v_x_3430_){
_start:
{
size_t v_x_3606__boxed_3431_; lean_object* v_res_3432_; 
v_x_3606__boxed_3431_ = lean_unbox_usize(v_x_3429_);
lean_dec(v_x_3429_);
v_res_3432_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(v_00_u03b2_3427_, v_x_3428_, v_x_3606__boxed_3431_, v_x_3430_);
lean_dec_ref(v_x_3430_);
lean_dec_ref(v_x_3428_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3433_, lean_object* v_keys_3434_, lean_object* v_vals_3435_, lean_object* v_heq_3436_, lean_object* v_k_3437_, lean_object* v_miss_3438_, size_t v_i_3439_){
_start:
{
lean_object* v___x_3440_; 
v___x_3440_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_3434_, v_vals_3435_, v_k_3437_, v_miss_3438_, v_i_3439_);
return v___x_3440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3441_, lean_object* v_keys_3442_, lean_object* v_vals_3443_, lean_object* v_heq_3444_, lean_object* v_k_3445_, lean_object* v_miss_3446_, lean_object* v_i_3447_){
_start:
{
size_t v_i_boxed_3448_; lean_object* v_res_3449_; 
v_i_boxed_3448_ = lean_unbox_usize(v_i_3447_);
lean_dec(v_i_3447_);
v_res_3449_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(v_00_u03b2_3441_, v_keys_3442_, v_vals_3443_, v_heq_3444_, v_k_3445_, v_miss_3446_, v_i_boxed_3448_);
lean_dec(v_miss_3446_);
lean_dec_ref(v_k_3445_);
lean_dec_ref(v_vals_3443_);
lean_dec_ref(v_keys_3442_);
return v_res_3449_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_x_3450_, lean_object* v_x_3451_, lean_object* v_x_3452_, lean_object* v_x_3453_){
_start:
{
lean_object* v_ks_3454_; lean_object* v_vs_3455_; lean_object* v___x_3457_; uint8_t v_isShared_3458_; uint8_t v_isSharedCheck_3479_; 
v_ks_3454_ = lean_ctor_get(v_x_3450_, 0);
v_vs_3455_ = lean_ctor_get(v_x_3450_, 1);
v_isSharedCheck_3479_ = !lean_is_exclusive(v_x_3450_);
if (v_isSharedCheck_3479_ == 0)
{
v___x_3457_ = v_x_3450_;
v_isShared_3458_ = v_isSharedCheck_3479_;
goto v_resetjp_3456_;
}
else
{
lean_inc(v_vs_3455_);
lean_inc(v_ks_3454_);
lean_dec(v_x_3450_);
v___x_3457_ = lean_box(0);
v_isShared_3458_ = v_isSharedCheck_3479_;
goto v_resetjp_3456_;
}
v_resetjp_3456_:
{
lean_object* v___x_3459_; uint8_t v___x_3460_; 
v___x_3459_ = lean_array_get_size(v_ks_3454_);
v___x_3460_ = lean_nat_dec_lt(v_x_3451_, v___x_3459_);
if (v___x_3460_ == 0)
{
lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3464_; 
lean_dec(v_x_3451_);
v___x_3461_ = lean_array_push(v_ks_3454_, v_x_3452_);
v___x_3462_ = lean_array_push(v_vs_3455_, v_x_3453_);
if (v_isShared_3458_ == 0)
{
lean_ctor_set(v___x_3457_, 1, v___x_3462_);
lean_ctor_set(v___x_3457_, 0, v___x_3461_);
v___x_3464_ = v___x_3457_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3465_; 
v_reuseFailAlloc_3465_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3465_, 0, v___x_3461_);
lean_ctor_set(v_reuseFailAlloc_3465_, 1, v___x_3462_);
v___x_3464_ = v_reuseFailAlloc_3465_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
return v___x_3464_;
}
}
else
{
lean_object* v_k_x27_3466_; uint8_t v___x_3467_; 
v_k_x27_3466_ = lean_array_fget_borrowed(v_ks_3454_, v_x_3451_);
v___x_3467_ = lean_int_dec_eq(v_x_3452_, v_k_x27_3466_);
if (v___x_3467_ == 0)
{
lean_object* v___x_3469_; 
if (v_isShared_3458_ == 0)
{
v___x_3469_ = v___x_3457_;
goto v_reusejp_3468_;
}
else
{
lean_object* v_reuseFailAlloc_3473_; 
v_reuseFailAlloc_3473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3473_, 0, v_ks_3454_);
lean_ctor_set(v_reuseFailAlloc_3473_, 1, v_vs_3455_);
v___x_3469_ = v_reuseFailAlloc_3473_;
goto v_reusejp_3468_;
}
v_reusejp_3468_:
{
lean_object* v___x_3470_; lean_object* v___x_3471_; 
v___x_3470_ = lean_unsigned_to_nat(1u);
v___x_3471_ = lean_nat_add(v_x_3451_, v___x_3470_);
lean_dec(v_x_3451_);
v_x_3450_ = v___x_3469_;
v_x_3451_ = v___x_3471_;
goto _start;
}
}
else
{
lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3477_; 
v___x_3474_ = lean_array_fset(v_ks_3454_, v_x_3451_, v_x_3452_);
v___x_3475_ = lean_array_fset(v_vs_3455_, v_x_3451_, v_x_3453_);
lean_dec(v_x_3451_);
if (v_isShared_3458_ == 0)
{
lean_ctor_set(v___x_3457_, 1, v___x_3475_);
lean_ctor_set(v___x_3457_, 0, v___x_3474_);
v___x_3477_ = v___x_3457_;
goto v_reusejp_3476_;
}
else
{
lean_object* v_reuseFailAlloc_3478_; 
v_reuseFailAlloc_3478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3478_, 0, v___x_3474_);
lean_ctor_set(v_reuseFailAlloc_3478_, 1, v___x_3475_);
v___x_3477_ = v_reuseFailAlloc_3478_;
goto v_reusejp_3476_;
}
v_reusejp_3476_:
{
return v___x_3477_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(lean_object* v_n_3480_, lean_object* v_k_3481_, lean_object* v_v_3482_){
_start:
{
lean_object* v___x_3483_; lean_object* v___x_3484_; 
v___x_3483_ = lean_unsigned_to_nat(0u);
v___x_3484_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_n_3480_, v___x_3483_, v_k_3481_, v_v_3482_);
return v___x_3484_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_3485_; lean_object* v_intZero_3486_; 
v_natZero_3485_ = lean_unsigned_to_nat(0u);
v_intZero_3486_ = lean_nat_to_int(v_natZero_3485_);
return v_intZero_3486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(lean_object* v_x_3487_, size_t v_x_3488_, size_t v_x_3489_, lean_object* v_x_3490_, lean_object* v_x_3491_){
_start:
{
if (lean_ptr_tag(v_x_3487_) == 0)
{
lean_object* v_es_3492_; size_t v___x_3493_; size_t v___x_3494_; lean_object* v_j_3495_; lean_object* v___x_3496_; uint8_t v___x_3497_; 
v_es_3492_ = lean_ctor_get(v_x_3487_, 0);
v___x_3493_ = ((size_t)31ULL);
v___x_3494_ = lean_usize_land(v_x_3488_, v___x_3493_);
v_j_3495_ = lean_usize_to_nat(v___x_3494_);
v___x_3496_ = lean_array_get_size(v_es_3492_);
v___x_3497_ = lean_nat_dec_lt(v_j_3495_, v___x_3496_);
if (v___x_3497_ == 0)
{
lean_dec(v_j_3495_);
lean_dec(v_x_3491_);
lean_dec(v_x_3490_);
return v_x_3487_;
}
else
{
lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3537_; 
lean_inc_ref(v_es_3492_);
v_isSharedCheck_3537_ = !lean_is_exclusive(v_x_3487_);
if (v_isSharedCheck_3537_ == 0)
{
lean_object* v_unused_3538_; 
v_unused_3538_ = lean_ctor_get(v_x_3487_, 0);
lean_dec(v_unused_3538_);
v___x_3499_ = v_x_3487_;
v_isShared_3500_ = v_isSharedCheck_3537_;
goto v_resetjp_3498_;
}
else
{
lean_dec(v_x_3487_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3537_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
lean_object* v_xs_3501_; lean_object* v_v_3502_; lean_object* v___x_3503_; lean_object* v_xs_x27_3504_; lean_object* v___y_3506_; 
v_xs_3501_ = lean_ensure_exclusive_array(v_es_3492_);
v_v_3502_ = lean_array_fget_borrowed(v_xs_3501_, v_j_3495_);
v___x_3503_ = lean_box(0);
v_xs_x27_3504_ = lean_array_fset_exclusive_no_dec(v_xs_3501_, v_j_3495_, v___x_3503_);
switch(lean_obj_tag(v_v_3502_))
{
case 0:
{
lean_object* v_key_3511_; lean_object* v_val_3512_; lean_object* v___x_3514_; uint8_t v_isShared_3515_; uint8_t v_isSharedCheck_3522_; 
v_key_3511_ = lean_ctor_get(v_v_3502_, 0);
v_val_3512_ = lean_ctor_get(v_v_3502_, 1);
v_isSharedCheck_3522_ = !lean_is_exclusive(v_v_3502_);
if (v_isSharedCheck_3522_ == 0)
{
v___x_3514_ = v_v_3502_;
v_isShared_3515_ = v_isSharedCheck_3522_;
goto v_resetjp_3513_;
}
else
{
lean_inc(v_val_3512_);
lean_inc(v_key_3511_);
lean_dec(v_v_3502_);
v___x_3514_ = lean_box(0);
v_isShared_3515_ = v_isSharedCheck_3522_;
goto v_resetjp_3513_;
}
v_resetjp_3513_:
{
uint8_t v___x_3516_; 
v___x_3516_ = lean_int_dec_eq(v_x_3490_, v_key_3511_);
if (v___x_3516_ == 0)
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
lean_del_object(v___x_3514_);
v___x_3517_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3511_, v_val_3512_, v_x_3490_, v_x_3491_);
v___x_3518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
v___y_3506_ = v___x_3518_;
goto v___jp_3505_;
}
else
{
lean_object* v___x_3520_; 
lean_dec(v_val_3512_);
lean_dec(v_key_3511_);
if (v_isShared_3515_ == 0)
{
lean_ctor_set(v___x_3514_, 1, v_x_3491_);
lean_ctor_set(v___x_3514_, 0, v_x_3490_);
v___x_3520_ = v___x_3514_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3521_; 
v_reuseFailAlloc_3521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3521_, 0, v_x_3490_);
lean_ctor_set(v_reuseFailAlloc_3521_, 1, v_x_3491_);
v___x_3520_ = v_reuseFailAlloc_3521_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
v___y_3506_ = v___x_3520_;
goto v___jp_3505_;
}
}
}
}
case 1:
{
lean_object* v_node_3523_; lean_object* v___x_3525_; uint8_t v_isShared_3526_; uint8_t v_isSharedCheck_3535_; 
v_node_3523_ = lean_ctor_get(v_v_3502_, 0);
v_isSharedCheck_3535_ = !lean_is_exclusive(v_v_3502_);
if (v_isSharedCheck_3535_ == 0)
{
v___x_3525_ = v_v_3502_;
v_isShared_3526_ = v_isSharedCheck_3535_;
goto v_resetjp_3524_;
}
else
{
lean_inc(v_node_3523_);
lean_dec(v_v_3502_);
v___x_3525_ = lean_box(0);
v_isShared_3526_ = v_isSharedCheck_3535_;
goto v_resetjp_3524_;
}
v_resetjp_3524_:
{
size_t v___x_3527_; size_t v___x_3528_; size_t v___x_3529_; size_t v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3533_; 
v___x_3527_ = ((size_t)5ULL);
v___x_3528_ = lean_usize_shift_right(v_x_3488_, v___x_3527_);
v___x_3529_ = ((size_t)1ULL);
v___x_3530_ = lean_usize_add(v_x_3489_, v___x_3529_);
v___x_3531_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_node_3523_, v___x_3528_, v___x_3530_, v_x_3490_, v_x_3491_);
if (v_isShared_3526_ == 0)
{
lean_ctor_set(v___x_3525_, 0, v___x_3531_);
v___x_3533_ = v___x_3525_;
goto v_reusejp_3532_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v___x_3531_);
v___x_3533_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3532_;
}
v_reusejp_3532_:
{
v___y_3506_ = v___x_3533_;
goto v___jp_3505_;
}
}
}
case 2:
{
lean_object* v___x_3536_; 
v___x_3536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3536_, 0, v_x_3490_);
lean_ctor_set(v___x_3536_, 1, v_x_3491_);
v___y_3506_ = v___x_3536_;
goto v___jp_3505_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3505_:
{
lean_object* v___x_3507_; lean_object* v___x_3509_; 
v___x_3507_ = lean_array_fset(v_xs_x27_3504_, v_j_3495_, v___y_3506_);
lean_dec(v_j_3495_);
if (v_isShared_3500_ == 0)
{
lean_ctor_set(v___x_3499_, 0, v___x_3507_);
v___x_3509_ = v___x_3499_;
goto v_reusejp_3508_;
}
else
{
lean_object* v_reuseFailAlloc_3510_; 
v_reuseFailAlloc_3510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3510_, 0, v___x_3507_);
v___x_3509_ = v_reuseFailAlloc_3510_;
goto v_reusejp_3508_;
}
v_reusejp_3508_:
{
return v___x_3509_;
}
}
}
}
}
else
{
lean_object* v_ks_3539_; lean_object* v_vs_3540_; lean_object* v___x_3542_; uint8_t v_isShared_3543_; uint8_t v_isSharedCheck_3558_; 
v_ks_3539_ = lean_ctor_get(v_x_3487_, 0);
v_vs_3540_ = lean_ctor_get(v_x_3487_, 1);
v_isSharedCheck_3558_ = !lean_is_exclusive(v_x_3487_);
if (v_isSharedCheck_3558_ == 0)
{
v___x_3542_ = v_x_3487_;
v_isShared_3543_ = v_isSharedCheck_3558_;
goto v_resetjp_3541_;
}
else
{
lean_inc(v_vs_3540_);
lean_inc(v_ks_3539_);
lean_dec(v_x_3487_);
v___x_3542_ = lean_box(0);
v_isShared_3543_ = v_isSharedCheck_3558_;
goto v_resetjp_3541_;
}
v_resetjp_3541_:
{
lean_object* v___x_3545_; 
if (v_isShared_3543_ == 0)
{
v___x_3545_ = v___x_3542_;
goto v_reusejp_3544_;
}
else
{
lean_object* v_reuseFailAlloc_3557_; 
v_reuseFailAlloc_3557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3557_, 0, v_ks_3539_);
lean_ctor_set(v_reuseFailAlloc_3557_, 1, v_vs_3540_);
v___x_3545_ = v_reuseFailAlloc_3557_;
goto v_reusejp_3544_;
}
v_reusejp_3544_:
{
lean_object* v_newNode_3546_; size_t v___x_3547_; uint8_t v___x_3548_; 
v_newNode_3546_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v___x_3545_, v_x_3490_, v_x_3491_);
v___x_3547_ = ((size_t)7ULL);
v___x_3548_ = lean_usize_dec_le(v___x_3547_, v_x_3489_);
if (v___x_3548_ == 0)
{
lean_object* v___x_3549_; lean_object* v___x_3550_; uint8_t v___x_3551_; 
v___x_3549_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3546_);
v___x_3550_ = lean_unsigned_to_nat(4u);
v___x_3551_ = lean_nat_dec_lt(v___x_3549_, v___x_3550_);
lean_dec(v___x_3549_);
if (v___x_3551_ == 0)
{
lean_object* v_ks_3552_; lean_object* v_vs_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; 
v_ks_3552_ = lean_ctor_get(v_newNode_3546_, 0);
lean_inc_ref(v_ks_3552_);
v_vs_3553_ = lean_ctor_get(v_newNode_3546_, 1);
lean_inc_ref(v_vs_3553_);
lean_dec_ref(v_newNode_3546_);
v___x_3554_ = lean_unsigned_to_nat(0u);
v___x_3555_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0);
v___x_3556_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_x_3489_, v_ks_3552_, v_vs_3553_, v___x_3554_, v___x_3555_);
lean_dec_ref(v_vs_3553_);
lean_dec_ref(v_ks_3552_);
return v___x_3556_;
}
else
{
return v_newNode_3546_;
}
}
else
{
return v_newNode_3546_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(size_t v_depth_3559_, lean_object* v_keys_3560_, lean_object* v_vals_3561_, lean_object* v_i_3562_, lean_object* v_entries_3563_){
_start:
{
lean_object* v___x_3564_; uint8_t v___x_3565_; 
v___x_3564_ = lean_array_get_size(v_keys_3560_);
v___x_3565_ = lean_nat_dec_lt(v_i_3562_, v___x_3564_);
if (v___x_3565_ == 0)
{
lean_dec(v_i_3562_);
return v_entries_3563_;
}
else
{
lean_object* v_k_3566_; lean_object* v_v_3567_; uint64_t v___y_3569_; lean_object* v_intZero_3580_; uint8_t v_isNeg_3581_; 
v_k_3566_ = lean_array_fget_borrowed(v_keys_3560_, v_i_3562_);
v_v_3567_ = lean_array_fget_borrowed(v_vals_3561_, v_i_3562_);
v_intZero_3580_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3581_ = lean_int_dec_lt(v_k_3566_, v_intZero_3580_);
if (v_isNeg_3581_ == 0)
{
lean_object* v_a_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; uint64_t v___x_3585_; 
v_a_3582_ = lean_nat_abs(v_k_3566_);
v___x_3583_ = lean_unsigned_to_nat(2u);
v___x_3584_ = lean_nat_mul(v___x_3583_, v_a_3582_);
lean_dec(v_a_3582_);
v___x_3585_ = lean_uint64_of_nat(v___x_3584_);
lean_dec(v___x_3584_);
v___y_3569_ = v___x_3585_;
goto v___jp_3568_;
}
else
{
lean_object* v_abs_3586_; lean_object* v_one_3587_; lean_object* v_a_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; uint64_t v___x_3592_; 
v_abs_3586_ = lean_nat_abs(v_k_3566_);
v_one_3587_ = lean_unsigned_to_nat(1u);
v_a_3588_ = lean_nat_sub(v_abs_3586_, v_one_3587_);
lean_dec(v_abs_3586_);
v___x_3589_ = lean_unsigned_to_nat(2u);
v___x_3590_ = lean_nat_mul(v___x_3589_, v_a_3588_);
lean_dec(v_a_3588_);
v___x_3591_ = lean_nat_add(v___x_3590_, v_one_3587_);
lean_dec(v___x_3590_);
v___x_3592_ = lean_uint64_of_nat(v___x_3591_);
lean_dec(v___x_3591_);
v___y_3569_ = v___x_3592_;
goto v___jp_3568_;
}
v___jp_3568_:
{
size_t v_h_3570_; size_t v___x_3571_; lean_object* v___x_3572_; size_t v___x_3573_; size_t v___x_3574_; size_t v___x_3575_; size_t v_h_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; 
v_h_3570_ = lean_uint64_to_usize(v___y_3569_);
v___x_3571_ = ((size_t)5ULL);
v___x_3572_ = lean_unsigned_to_nat(1u);
v___x_3573_ = ((size_t)1ULL);
v___x_3574_ = lean_usize_sub(v_depth_3559_, v___x_3573_);
v___x_3575_ = lean_usize_mul(v___x_3571_, v___x_3574_);
v_h_3576_ = lean_usize_shift_right(v_h_3570_, v___x_3575_);
v___x_3577_ = lean_nat_add(v_i_3562_, v___x_3572_);
lean_dec(v_i_3562_);
lean_inc(v_v_3567_);
lean_inc(v_k_3566_);
v___x_3578_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_entries_3563_, v_h_3576_, v_depth_3559_, v_k_3566_, v_v_3567_);
v_i_3562_ = v___x_3577_;
v_entries_3563_ = v___x_3578_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_3593_, lean_object* v_keys_3594_, lean_object* v_vals_3595_, lean_object* v_i_3596_, lean_object* v_entries_3597_){
_start:
{
size_t v_depth_boxed_3598_; lean_object* v_res_3599_; 
v_depth_boxed_3598_ = lean_unbox_usize(v_depth_3593_);
lean_dec(v_depth_3593_);
v_res_3599_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_boxed_3598_, v_keys_3594_, v_vals_3595_, v_i_3596_, v_entries_3597_);
lean_dec_ref(v_vals_3595_);
lean_dec_ref(v_keys_3594_);
return v_res_3599_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg___boxed(lean_object* v_x_3600_, lean_object* v_x_3601_, lean_object* v_x_3602_, lean_object* v_x_3603_, lean_object* v_x_3604_){
_start:
{
size_t v_x_11977__boxed_3605_; size_t v_x_11978__boxed_3606_; lean_object* v_res_3607_; 
v_x_11977__boxed_3605_ = lean_unbox_usize(v_x_3601_);
lean_dec(v_x_3601_);
v_x_11978__boxed_3606_ = lean_unbox_usize(v_x_3602_);
lean_dec(v_x_3602_);
v_res_3607_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3600_, v_x_11977__boxed_3605_, v_x_11978__boxed_3606_, v_x_3603_, v_x_3604_);
return v_res_3607_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(lean_object* v_x_3608_, lean_object* v_x_3609_, lean_object* v_x_3610_){
_start:
{
uint64_t v___y_3612_; lean_object* v_intZero_3616_; uint8_t v_isNeg_3617_; 
v_intZero_3616_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3617_ = lean_int_dec_lt(v_x_3609_, v_intZero_3616_);
if (v_isNeg_3617_ == 0)
{
lean_object* v_a_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; uint64_t v___x_3621_; 
v_a_3618_ = lean_nat_abs(v_x_3609_);
v___x_3619_ = lean_unsigned_to_nat(2u);
v___x_3620_ = lean_nat_mul(v___x_3619_, v_a_3618_);
lean_dec(v_a_3618_);
v___x_3621_ = lean_uint64_of_nat(v___x_3620_);
lean_dec(v___x_3620_);
v___y_3612_ = v___x_3621_;
goto v___jp_3611_;
}
else
{
lean_object* v_abs_3622_; lean_object* v_one_3623_; lean_object* v_a_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; uint64_t v___x_3628_; 
v_abs_3622_ = lean_nat_abs(v_x_3609_);
v_one_3623_ = lean_unsigned_to_nat(1u);
v_a_3624_ = lean_nat_sub(v_abs_3622_, v_one_3623_);
lean_dec(v_abs_3622_);
v___x_3625_ = lean_unsigned_to_nat(2u);
v___x_3626_ = lean_nat_mul(v___x_3625_, v_a_3624_);
lean_dec(v_a_3624_);
v___x_3627_ = lean_nat_add(v___x_3626_, v_one_3623_);
lean_dec(v___x_3626_);
v___x_3628_ = lean_uint64_of_nat(v___x_3627_);
lean_dec(v___x_3627_);
v___y_3612_ = v___x_3628_;
goto v___jp_3611_;
}
v___jp_3611_:
{
size_t v___x_3613_; size_t v___x_3614_; lean_object* v___x_3615_; 
v___x_3613_ = lean_uint64_to_usize(v___y_3612_);
v___x_3614_ = ((size_t)1ULL);
v___x_3615_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3608_, v___x_3613_, v___x_3614_, v_x_3609_, v_x_3610_);
return v___x_3615_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0(lean_object* v_u_3629_, lean_object* v___y_3630_, lean_object* v_k_3631_, lean_object* v_s_3632_){
_start:
{
lean_object* v_id_3633_; lean_object* v_nodes_3634_; lean_object* v_nodeMap_3635_; lean_object* v_cnstrs_3636_; lean_object* v_cnstrsOf_3637_; lean_object* v_cnstrPeers_3638_; lean_object* v_zero_x3f_3639_; lean_object* v_fixed_3640_; lean_object* v_sources_3641_; lean_object* v_targets_3642_; lean_object* v_proofs_3643_; lean_object* v_propagate_3644_; lean_object* v___x_3646_; uint8_t v_isShared_3647_; uint8_t v_isSharedCheck_3653_; 
v_id_3633_ = lean_ctor_get(v_s_3632_, 0);
v_nodes_3634_ = lean_ctor_get(v_s_3632_, 1);
v_nodeMap_3635_ = lean_ctor_get(v_s_3632_, 2);
v_cnstrs_3636_ = lean_ctor_get(v_s_3632_, 3);
v_cnstrsOf_3637_ = lean_ctor_get(v_s_3632_, 4);
v_cnstrPeers_3638_ = lean_ctor_get(v_s_3632_, 5);
v_zero_x3f_3639_ = lean_ctor_get(v_s_3632_, 6);
v_fixed_3640_ = lean_ctor_get(v_s_3632_, 7);
v_sources_3641_ = lean_ctor_get(v_s_3632_, 8);
v_targets_3642_ = lean_ctor_get(v_s_3632_, 9);
v_proofs_3643_ = lean_ctor_get(v_s_3632_, 10);
v_propagate_3644_ = lean_ctor_get(v_s_3632_, 11);
v_isSharedCheck_3653_ = !lean_is_exclusive(v_s_3632_);
if (v_isSharedCheck_3653_ == 0)
{
v___x_3646_ = v_s_3632_;
v_isShared_3647_ = v_isSharedCheck_3653_;
goto v_resetjp_3645_;
}
else
{
lean_inc(v_propagate_3644_);
lean_inc(v_proofs_3643_);
lean_inc(v_targets_3642_);
lean_inc(v_sources_3641_);
lean_inc(v_fixed_3640_);
lean_inc(v_zero_x3f_3639_);
lean_inc(v_cnstrPeers_3638_);
lean_inc(v_cnstrsOf_3637_);
lean_inc(v_cnstrs_3636_);
lean_inc(v_nodeMap_3635_);
lean_inc(v_nodes_3634_);
lean_inc(v_id_3633_);
lean_dec(v_s_3632_);
v___x_3646_ = lean_box(0);
v_isShared_3647_ = v_isSharedCheck_3653_;
goto v_resetjp_3645_;
}
v_resetjp_3645_:
{
lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3651_; 
v___x_3648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3648_, 0, v_u_3629_);
lean_ctor_set(v___x_3648_, 1, v___y_3630_);
v___x_3649_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_fixed_3640_, v_k_3631_, v___x_3648_);
if (v_isShared_3647_ == 0)
{
lean_ctor_set(v___x_3646_, 7, v___x_3649_);
v___x_3651_ = v___x_3646_;
goto v_reusejp_3650_;
}
else
{
lean_object* v_reuseFailAlloc_3652_; 
v_reuseFailAlloc_3652_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_3652_, 0, v_id_3633_);
lean_ctor_set(v_reuseFailAlloc_3652_, 1, v_nodes_3634_);
lean_ctor_set(v_reuseFailAlloc_3652_, 2, v_nodeMap_3635_);
lean_ctor_set(v_reuseFailAlloc_3652_, 3, v_cnstrs_3636_);
lean_ctor_set(v_reuseFailAlloc_3652_, 4, v_cnstrsOf_3637_);
lean_ctor_set(v_reuseFailAlloc_3652_, 5, v_cnstrPeers_3638_);
lean_ctor_set(v_reuseFailAlloc_3652_, 6, v_zero_x3f_3639_);
lean_ctor_set(v_reuseFailAlloc_3652_, 7, v___x_3649_);
lean_ctor_set(v_reuseFailAlloc_3652_, 8, v_sources_3641_);
lean_ctor_set(v_reuseFailAlloc_3652_, 9, v_targets_3642_);
lean_ctor_set(v_reuseFailAlloc_3652_, 10, v_proofs_3643_);
lean_ctor_set(v_reuseFailAlloc_3652_, 11, v_propagate_3644_);
v___x_3651_ = v_reuseFailAlloc_3652_;
goto v_reusejp_3650_;
}
v_reusejp_3650_:
{
return v___x_3651_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(lean_object* v_keys_3654_, lean_object* v_vals_3655_, lean_object* v_k_3656_, lean_object* v_miss_3657_, size_t v_i_3658_){
_start:
{
size_t v___x_3659_; uint8_t v___x_3660_; 
v___x_3659_ = lean_array_size(v_keys_3654_);
v___x_3660_ = lean_usize_dec_lt(v_i_3658_, v___x_3659_);
if (v___x_3660_ == 0)
{
lean_inc(v_miss_3657_);
return v_miss_3657_;
}
else
{
lean_object* v_key_3661_; uint8_t v___x_3662_; 
v_key_3661_ = lean_array_uget_borrowed(v_keys_3654_, v_i_3658_);
v___x_3662_ = lean_int_dec_eq(v_k_3656_, v_key_3661_);
if (v___x_3662_ == 0)
{
size_t v___x_3663_; size_t v___x_3664_; 
v___x_3663_ = ((size_t)1ULL);
v___x_3664_ = lean_usize_add(v_i_3658_, v___x_3663_);
v_i_3658_ = v___x_3664_;
goto _start;
}
else
{
lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3666_ = lean_array_uget_borrowed(v_vals_3655_, v_i_3658_);
lean_inc(v___x_3666_);
v___x_3667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3667_, 0, v___x_3666_);
return v___x_3667_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_keys_3668_, lean_object* v_vals_3669_, lean_object* v_k_3670_, lean_object* v_miss_3671_, lean_object* v_i_3672_){
_start:
{
size_t v_i_boxed_3673_; lean_object* v_res_3674_; 
v_i_boxed_3673_ = lean_unbox_usize(v_i_3672_);
lean_dec(v_i_3672_);
v_res_3674_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3668_, v_vals_3669_, v_k_3670_, v_miss_3671_, v_i_boxed_3673_);
lean_dec(v_miss_3671_);
lean_dec(v_k_3670_);
lean_dec_ref(v_vals_3669_);
lean_dec_ref(v_keys_3668_);
return v_res_3674_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(lean_object* v_x_3675_, size_t v_x_3676_, lean_object* v_x_3677_){
_start:
{
if (lean_ptr_tag(v_x_3675_) == 0)
{
lean_object* v_es_3678_; lean_object* v___x_3679_; size_t v___x_3680_; size_t v___x_3681_; lean_object* v_j_3682_; lean_object* v___x_3683_; 
v_es_3678_ = lean_ctor_get(v_x_3675_, 0);
v___x_3679_ = lean_box(2);
v___x_3680_ = ((size_t)31ULL);
v___x_3681_ = lean_usize_land(v_x_3676_, v___x_3680_);
v_j_3682_ = lean_usize_to_nat(v___x_3681_);
v___x_3683_ = lean_array_get_borrowed(v___x_3679_, v_es_3678_, v_j_3682_);
lean_dec(v_j_3682_);
switch(lean_obj_tag(v___x_3683_))
{
case 0:
{
lean_object* v_key_3684_; lean_object* v_val_3685_; uint8_t v___x_3686_; 
v_key_3684_ = lean_ctor_get(v___x_3683_, 0);
v_val_3685_ = lean_ctor_get(v___x_3683_, 1);
v___x_3686_ = lean_int_dec_eq(v_x_3677_, v_key_3684_);
if (v___x_3686_ == 0)
{
lean_object* v___x_3687_; 
v___x_3687_ = lean_box(0);
return v___x_3687_;
}
else
{
lean_object* v___x_3688_; 
lean_inc(v_val_3685_);
v___x_3688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3688_, 0, v_val_3685_);
return v___x_3688_;
}
}
case 1:
{
lean_object* v_node_3689_; size_t v___x_3690_; size_t v___x_3691_; 
v_node_3689_ = lean_ctor_get(v___x_3683_, 0);
v___x_3690_ = ((size_t)5ULL);
v___x_3691_ = lean_usize_shift_right(v_x_3676_, v___x_3690_);
v_x_3675_ = v_node_3689_;
v_x_3676_ = v___x_3691_;
goto _start;
}
case 2:
{
lean_object* v___x_3693_; 
v___x_3693_ = lean_box(0);
return v___x_3693_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3694_; lean_object* v_vs_3695_; lean_object* v___x_3696_; size_t v_i_3697_; lean_object* v___x_3698_; 
v_ks_3694_ = lean_ctor_get(v_x_3675_, 0);
v_vs_3695_ = lean_ctor_get(v_x_3675_, 1);
v___x_3696_ = lean_box(0);
v_i_3697_ = ((size_t)0ULL);
v___x_3698_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_ks_3694_, v_vs_3695_, v_x_3677_, v___x_3696_, v_i_3697_);
return v___x_3698_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg___boxed(lean_object* v_x_3699_, lean_object* v_x_3700_, lean_object* v_x_3701_){
_start:
{
size_t v_x_12210__boxed_3702_; lean_object* v_res_3703_; 
v_x_12210__boxed_3702_ = lean_unbox_usize(v_x_3700_);
lean_dec(v_x_3700_);
v_res_3703_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3699_, v_x_12210__boxed_3702_, v_x_3701_);
lean_dec(v_x_3701_);
lean_dec_ref(v_x_3699_);
return v_res_3703_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(lean_object* v_x_3704_, lean_object* v_x_3705_){
_start:
{
uint64_t v___y_3707_; lean_object* v_intZero_3710_; uint8_t v_isNeg_3711_; 
v_intZero_3710_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3711_ = lean_int_dec_lt(v_x_3705_, v_intZero_3710_);
if (v_isNeg_3711_ == 0)
{
lean_object* v_a_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; uint64_t v___x_3715_; 
v_a_3712_ = lean_nat_abs(v_x_3705_);
v___x_3713_ = lean_unsigned_to_nat(2u);
v___x_3714_ = lean_nat_mul(v___x_3713_, v_a_3712_);
lean_dec(v_a_3712_);
v___x_3715_ = lean_uint64_of_nat(v___x_3714_);
lean_dec(v___x_3714_);
v___y_3707_ = v___x_3715_;
goto v___jp_3706_;
}
else
{
lean_object* v_abs_3716_; lean_object* v_one_3717_; lean_object* v_a_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; uint64_t v___x_3722_; 
v_abs_3716_ = lean_nat_abs(v_x_3705_);
v_one_3717_ = lean_unsigned_to_nat(1u);
v_a_3718_ = lean_nat_sub(v_abs_3716_, v_one_3717_);
lean_dec(v_abs_3716_);
v___x_3719_ = lean_unsigned_to_nat(2u);
v___x_3720_ = lean_nat_mul(v___x_3719_, v_a_3718_);
lean_dec(v_a_3718_);
v___x_3721_ = lean_nat_add(v___x_3720_, v_one_3717_);
lean_dec(v___x_3720_);
v___x_3722_ = lean_uint64_of_nat(v___x_3721_);
lean_dec(v___x_3721_);
v___y_3707_ = v___x_3722_;
goto v___jp_3706_;
}
v___jp_3706_:
{
size_t v___x_3708_; lean_object* v___x_3709_; 
v___x_3708_ = lean_uint64_to_usize(v___y_3707_);
v___x_3709_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3704_, v___x_3708_, v_x_3705_);
return v___x_3709_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg___boxed(lean_object* v_x_3723_, lean_object* v_x_3724_){
_start:
{
lean_object* v_res_3725_; 
v_res_3725_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3723_, v_x_3724_);
lean_dec(v_x_3724_);
lean_dec_ref(v_x_3723_);
return v_res_3725_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(lean_object* v_u_3726_, lean_object* v_as_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_){
_start:
{
if (!lean_is_scalar(v_as_3727_))
{
lean_object* v_head_3742_; lean_object* v_tail_3743_; lean_object* v___x_3744_; 
v_head_3742_ = lean_ctor_get(v_as_3727_, 0);
lean_inc(v_head_3742_);
v_tail_3743_ = lean_ctor_get(v_as_3727_, 1);
lean_inc(v_tail_3743_);
lean_dec_ref_known(v_as_3727_, 2);
lean_inc(v_u_3726_);
v___x_3744_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3726_, v_head_3742_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_);
if (lean_ptr_tag(v___x_3744_) == 0)
{
lean_dec_ref_known(v___x_3744_, 1);
v_as_3727_ = v_tail_3743_;
goto _start;
}
else
{
lean_dec(v_tail_3743_);
lean_dec(v_u_3726_);
return v___x_3744_;
}
}
else
{
lean_object* v___x_3740_; lean_object* v___x_3741_; 
lean_dec(v_u_3726_);
v___x_3740_ = lean_box(0);
v___x_3741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3741_, 0, v___x_3740_);
return v___x_3741_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1___boxed(lean_object* v_u_3746_, lean_object* v_as_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v_res_3760_; 
v_res_3760_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3746_, v_as_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_, v___y_3757_, v___y_3758_);
lean_dec(v___y_3758_);
lean_dec_ref(v___y_3757_);
lean_dec(v___y_3756_);
lean_dec_ref(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec_ref(v___y_3753_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec(v___y_3750_);
lean_dec(v___y_3749_);
lean_dec(v___y_3748_);
return v_res_3760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(lean_object* v_u_3761_, lean_object* v_z_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_, lean_object* v_a_3770_, lean_object* v_a_3771_, lean_object* v_a_3772_, lean_object* v_a_3773_){
_start:
{
lean_object* v___x_3775_; 
v___x_3775_ = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_, v_a_3770_, v_a_3771_, v_a_3772_, v_a_3773_);
if (lean_ptr_tag(v___x_3775_) == 0)
{
lean_object* v_a_3776_; lean_object* v___x_3778_; uint8_t v_isShared_3779_; uint8_t v_isSharedCheck_3849_; 
v_a_3776_ = lean_ctor_get(v___x_3775_, 0);
v_isSharedCheck_3849_ = !lean_is_exclusive(v___x_3775_);
if (v_isSharedCheck_3849_ == 0)
{
v___x_3778_ = v___x_3775_;
v_isShared_3779_ = v_isSharedCheck_3849_;
goto v_resetjp_3777_;
}
else
{
lean_inc(v_a_3776_);
lean_dec(v___x_3775_);
v___x_3778_ = lean_box(0);
v_isShared_3779_ = v_isSharedCheck_3849_;
goto v_resetjp_3777_;
}
v_resetjp_3777_:
{
uint8_t v___x_3780_; 
v___x_3780_ = lean_unbox(v_a_3776_);
lean_dec(v_a_3776_);
if (v___x_3780_ == 0)
{
lean_object* v___x_3781_; lean_object* v___x_3783_; 
lean_dec(v_u_3761_);
v___x_3781_ = lean_box(0);
if (v_isShared_3779_ == 0)
{
lean_ctor_set(v___x_3778_, 0, v___x_3781_);
v___x_3783_ = v___x_3778_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v___x_3781_);
v___x_3783_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
return v___x_3783_;
}
}
else
{
lean_object* v___x_3785_; 
lean_del_object(v___x_3778_);
v___x_3785_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_3761_, v_z_3762_, v_a_3763_, v_a_3764_, v_a_3772_);
if (lean_ptr_tag(v___x_3785_) == 0)
{
lean_object* v_a_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3840_; 
v_a_3786_ = lean_ctor_get(v___x_3785_, 0);
v_isSharedCheck_3840_ = !lean_is_exclusive(v___x_3785_);
if (v_isSharedCheck_3840_ == 0)
{
v___x_3788_ = v___x_3785_;
v_isShared_3789_ = v_isSharedCheck_3840_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_a_3786_);
lean_dec(v___x_3785_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3840_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
if (lean_obj_tag(v_a_3786_) == 1)
{
lean_object* v_val_3790_; lean_object* v___x_3791_; 
lean_del_object(v___x_3788_);
v_val_3790_ = lean_ctor_get(v_a_3786_, 0);
lean_inc(v_val_3790_);
lean_dec_ref_known(v_a_3786_, 1);
v___x_3791_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_z_3762_, v_u_3761_, v_a_3763_, v_a_3764_, v_a_3772_);
if (lean_ptr_tag(v___x_3791_) == 0)
{
lean_object* v_a_3792_; lean_object* v___x_3794_; uint8_t v_isShared_3795_; uint8_t v_isSharedCheck_3827_; 
v_a_3792_ = lean_ctor_get(v___x_3791_, 0);
v_isSharedCheck_3827_ = !lean_is_exclusive(v___x_3791_);
if (v_isSharedCheck_3827_ == 0)
{
v___x_3794_ = v___x_3791_;
v_isShared_3795_ = v_isSharedCheck_3827_;
goto v_resetjp_3793_;
}
else
{
lean_inc(v_a_3792_);
lean_dec(v___x_3791_);
v___x_3794_ = lean_box(0);
v_isShared_3795_ = v_isSharedCheck_3827_;
goto v_resetjp_3793_;
}
v_resetjp_3793_:
{
if (lean_obj_tag(v_a_3792_) == 1)
{
lean_object* v_val_3796_; lean_object* v___x_3797_; uint8_t v___x_3798_; 
v_val_3796_ = lean_ctor_get(v_a_3792_, 0);
lean_inc(v_val_3796_);
lean_dec_ref_known(v_a_3792_, 1);
v___x_3797_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_3790_, v_val_3796_);
v___x_3798_ = l_Lean_Meta_Grind_Order_Weight_isZero(v___x_3797_);
lean_dec_ref(v___x_3797_);
if (v___x_3798_ == 0)
{
lean_object* v___x_3799_; lean_object* v___x_3801_; 
lean_dec(v_val_3790_);
lean_dec(v_u_3761_);
v___x_3799_ = lean_box(0);
if (v_isShared_3795_ == 0)
{
lean_ctor_set(v___x_3794_, 0, v___x_3799_);
v___x_3801_ = v___x_3794_;
goto v_reusejp_3800_;
}
else
{
lean_object* v_reuseFailAlloc_3802_; 
v_reuseFailAlloc_3802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3802_, 0, v___x_3799_);
v___x_3801_ = v_reuseFailAlloc_3802_;
goto v_reusejp_3800_;
}
v_reusejp_3800_:
{
return v___x_3801_;
}
}
else
{
lean_object* v___x_3803_; 
lean_del_object(v___x_3794_);
v___x_3803_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3763_, v_a_3764_, v_a_3772_);
if (lean_ptr_tag(v___x_3803_) == 0)
{
lean_object* v_a_3804_; lean_object* v_fixed_3805_; lean_object* v_k_3806_; lean_object* v___y_3808_; lean_object* v___x_3812_; 
v_a_3804_ = lean_ctor_get(v___x_3803_, 0);
lean_inc(v_a_3804_);
lean_dec_ref_known(v___x_3803_, 1);
v_fixed_3805_ = lean_ctor_get(v_a_3804_, 7);
lean_inc_ref(v_fixed_3805_);
lean_dec(v_a_3804_);
v_k_3806_ = lean_ctor_get(v_val_3790_, 0);
lean_inc(v_k_3806_);
lean_dec(v_val_3790_);
v___x_3812_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_fixed_3805_, v_k_3806_);
lean_dec_ref(v_fixed_3805_);
if (!lean_is_scalar(v___x_3812_))
{
lean_object* v_val_3814_; 
v_val_3814_ = lean_ctor_get(v___x_3812_, 0);
lean_inc(v_val_3814_);
lean_dec_ref_known(v___x_3812_, 1);
v___y_3808_ = v_val_3814_;
goto v___jp_3807_;
}
else
{
lean_object* v___x_3813_; 
v___x_3813_ = lean_box(0);
v___y_3808_ = v___x_3813_;
goto v___jp_3807_;
}
v___jp_3807_:
{
lean_object* v___f_3809_; lean_object* v___x_3810_; 
lean_inc(v___y_3808_);
lean_inc(v_u_3761_);
v___f_3809_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0), 4, 3);
lean_closure_set(v___f_3809_, 0, v_u_3761_);
lean_closure_set(v___f_3809_, 1, v___y_3808_);
lean_closure_set(v___f_3809_, 2, v_k_3806_);
v___x_3810_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3761_, v___y_3808_, v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_, v_a_3770_, v_a_3771_, v_a_3772_, v_a_3773_);
if (lean_ptr_tag(v___x_3810_) == 0)
{
lean_object* v___x_3811_; 
lean_dec_ref_known(v___x_3810_, 1);
v___x_3811_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_3809_, v_a_3763_, v_a_3764_);
return v___x_3811_;
}
else
{
lean_dec_ref(v___f_3809_);
return v___x_3810_;
}
}
}
else
{
lean_object* v_a_3815_; lean_object* v___x_3817_; uint8_t v_isShared_3818_; uint8_t v_isSharedCheck_3822_; 
lean_dec(v_val_3790_);
lean_dec(v_u_3761_);
v_a_3815_ = lean_ctor_get(v___x_3803_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v___x_3803_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3817_ = v___x_3803_;
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
else
{
lean_inc(v_a_3815_);
lean_dec(v___x_3803_);
v___x_3817_ = lean_box(0);
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
v_resetjp_3816_:
{
lean_object* v___x_3820_; 
if (v_isShared_3818_ == 0)
{
v___x_3820_ = v___x_3817_;
goto v_reusejp_3819_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v_a_3815_);
v___x_3820_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3819_;
}
v_reusejp_3819_:
{
return v___x_3820_;
}
}
}
}
}
else
{
lean_object* v___x_3823_; lean_object* v___x_3825_; 
lean_dec(v_a_3792_);
lean_dec(v_val_3790_);
lean_dec(v_u_3761_);
v___x_3823_ = lean_box(0);
if (v_isShared_3795_ == 0)
{
lean_ctor_set(v___x_3794_, 0, v___x_3823_);
v___x_3825_ = v___x_3794_;
goto v_reusejp_3824_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v___x_3823_);
v___x_3825_ = v_reuseFailAlloc_3826_;
goto v_reusejp_3824_;
}
v_reusejp_3824_:
{
return v___x_3825_;
}
}
}
}
else
{
lean_object* v_a_3828_; lean_object* v___x_3830_; uint8_t v_isShared_3831_; uint8_t v_isSharedCheck_3835_; 
lean_dec(v_val_3790_);
lean_dec(v_u_3761_);
v_a_3828_ = lean_ctor_get(v___x_3791_, 0);
v_isSharedCheck_3835_ = !lean_is_exclusive(v___x_3791_);
if (v_isSharedCheck_3835_ == 0)
{
v___x_3830_ = v___x_3791_;
v_isShared_3831_ = v_isSharedCheck_3835_;
goto v_resetjp_3829_;
}
else
{
lean_inc(v_a_3828_);
lean_dec(v___x_3791_);
v___x_3830_ = lean_box(0);
v_isShared_3831_ = v_isSharedCheck_3835_;
goto v_resetjp_3829_;
}
v_resetjp_3829_:
{
lean_object* v___x_3833_; 
if (v_isShared_3831_ == 0)
{
v___x_3833_ = v___x_3830_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3834_; 
v_reuseFailAlloc_3834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3834_, 0, v_a_3828_);
v___x_3833_ = v_reuseFailAlloc_3834_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
return v___x_3833_;
}
}
}
}
else
{
lean_object* v___x_3836_; lean_object* v___x_3838_; 
lean_dec(v_a_3786_);
lean_dec(v_u_3761_);
v___x_3836_ = lean_box(0);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 0, v___x_3836_);
v___x_3838_ = v___x_3788_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v___x_3836_);
v___x_3838_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
return v___x_3838_;
}
}
}
}
else
{
lean_object* v_a_3841_; lean_object* v___x_3843_; uint8_t v_isShared_3844_; uint8_t v_isSharedCheck_3848_; 
lean_dec(v_u_3761_);
v_a_3841_ = lean_ctor_get(v___x_3785_, 0);
v_isSharedCheck_3848_ = !lean_is_exclusive(v___x_3785_);
if (v_isSharedCheck_3848_ == 0)
{
v___x_3843_ = v___x_3785_;
v_isShared_3844_ = v_isSharedCheck_3848_;
goto v_resetjp_3842_;
}
else
{
lean_inc(v_a_3841_);
lean_dec(v___x_3785_);
v___x_3843_ = lean_box(0);
v_isShared_3844_ = v_isSharedCheck_3848_;
goto v_resetjp_3842_;
}
v_resetjp_3842_:
{
lean_object* v___x_3846_; 
if (v_isShared_3844_ == 0)
{
v___x_3846_ = v___x_3843_;
goto v_reusejp_3845_;
}
else
{
lean_object* v_reuseFailAlloc_3847_; 
v_reuseFailAlloc_3847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3847_, 0, v_a_3841_);
v___x_3846_ = v_reuseFailAlloc_3847_;
goto v_reusejp_3845_;
}
v_reusejp_3845_:
{
return v___x_3846_;
}
}
}
}
}
}
else
{
lean_object* v_a_3850_; lean_object* v___x_3852_; uint8_t v_isShared_3853_; uint8_t v_isSharedCheck_3857_; 
lean_dec(v_u_3761_);
v_a_3850_ = lean_ctor_get(v___x_3775_, 0);
v_isSharedCheck_3857_ = !lean_is_exclusive(v___x_3775_);
if (v_isSharedCheck_3857_ == 0)
{
v___x_3852_ = v___x_3775_;
v_isShared_3853_ = v_isSharedCheck_3857_;
goto v_resetjp_3851_;
}
else
{
lean_inc(v_a_3850_);
lean_dec(v___x_3775_);
v___x_3852_ = lean_box(0);
v_isShared_3853_ = v_isSharedCheck_3857_;
goto v_resetjp_3851_;
}
v_resetjp_3851_:
{
lean_object* v___x_3855_; 
if (v_isShared_3853_ == 0)
{
v___x_3855_ = v___x_3852_;
goto v_reusejp_3854_;
}
else
{
lean_object* v_reuseFailAlloc_3856_; 
v_reuseFailAlloc_3856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3856_, 0, v_a_3850_);
v___x_3855_ = v_reuseFailAlloc_3856_;
goto v_reusejp_3854_;
}
v_reusejp_3854_:
{
return v___x_3855_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___boxed(lean_object* v_u_3858_, lean_object* v_z_3859_, lean_object* v_a_3860_, lean_object* v_a_3861_, lean_object* v_a_3862_, lean_object* v_a_3863_, lean_object* v_a_3864_, lean_object* v_a_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_, lean_object* v_a_3869_, lean_object* v_a_3870_, lean_object* v_a_3871_){
_start:
{
lean_object* v_res_3872_; 
v_res_3872_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_3858_, v_z_3859_, v_a_3860_, v_a_3861_, v_a_3862_, v_a_3863_, v_a_3864_, v_a_3865_, v_a_3866_, v_a_3867_, v_a_3868_, v_a_3869_, v_a_3870_);
lean_dec(v_a_3870_);
lean_dec_ref(v_a_3869_);
lean_dec(v_a_3868_);
lean_dec_ref(v_a_3867_);
lean_dec(v_a_3866_);
lean_dec_ref(v_a_3865_);
lean_dec(v_a_3864_);
lean_dec_ref(v_a_3863_);
lean_dec(v_a_3862_);
lean_dec(v_a_3861_);
lean_dec(v_a_3860_);
lean_dec(v_z_3859_);
return v_res_3872_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0(lean_object* v_00_u03b2_3873_, lean_object* v_x_3874_, lean_object* v_x_3875_, lean_object* v_x_3876_){
_start:
{
lean_object* v___x_3877_; 
v___x_3877_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_x_3874_, v_x_3875_, v_x_3876_);
return v___x_3877_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(lean_object* v_00_u03b2_3878_, lean_object* v_x_3879_, lean_object* v_x_3880_){
_start:
{
lean_object* v___x_3881_; 
v___x_3881_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3879_, v_x_3880_);
return v___x_3881_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___boxed(lean_object* v_00_u03b2_3882_, lean_object* v_x_3883_, lean_object* v_x_3884_){
_start:
{
lean_object* v_res_3885_; 
v_res_3885_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(v_00_u03b2_3882_, v_x_3883_, v_x_3884_);
lean_dec(v_x_3884_);
lean_dec_ref(v_x_3883_);
return v_res_3885_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(lean_object* v_00_u03b2_3886_, lean_object* v_x_3887_, size_t v_x_3888_, size_t v_x_3889_, lean_object* v_x_3890_, lean_object* v_x_3891_){
_start:
{
lean_object* v___x_3892_; 
v___x_3892_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3887_, v_x_3888_, v_x_3889_, v_x_3890_, v_x_3891_);
return v___x_3892_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3893_, lean_object* v_x_3894_, lean_object* v_x_3895_, lean_object* v_x_3896_, lean_object* v_x_3897_, lean_object* v_x_3898_){
_start:
{
size_t v_x_12522__boxed_3899_; size_t v_x_12523__boxed_3900_; lean_object* v_res_3901_; 
v_x_12522__boxed_3899_ = lean_unbox_usize(v_x_3895_);
lean_dec(v_x_3895_);
v_x_12523__boxed_3900_ = lean_unbox_usize(v_x_3896_);
lean_dec(v_x_3896_);
v_res_3901_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(v_00_u03b2_3893_, v_x_3894_, v_x_12522__boxed_3899_, v_x_12523__boxed_3900_, v_x_3897_, v_x_3898_);
return v_res_3901_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(lean_object* v_00_u03b2_3902_, lean_object* v_x_3903_, size_t v_x_3904_, lean_object* v_x_3905_){
_start:
{
lean_object* v___x_3906_; 
v___x_3906_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3903_, v_x_3904_, v_x_3905_);
return v___x_3906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___boxed(lean_object* v_00_u03b2_3907_, lean_object* v_x_3908_, lean_object* v_x_3909_, lean_object* v_x_3910_){
_start:
{
size_t v_x_12539__boxed_3911_; lean_object* v_res_3912_; 
v_x_12539__boxed_3911_ = lean_unbox_usize(v_x_3909_);
lean_dec(v_x_3909_);
v_res_3912_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(v_00_u03b2_3907_, v_x_3908_, v_x_12539__boxed_3911_, v_x_3910_);
lean_dec(v_x_3910_);
lean_dec_ref(v_x_3908_);
return v_res_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3913_, lean_object* v_n_3914_, lean_object* v_k_3915_, lean_object* v_v_3916_){
_start:
{
lean_object* v___x_3917_; 
v___x_3917_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v_n_3914_, v_k_3915_, v_v_3916_);
return v___x_3917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3918_, size_t v_depth_3919_, lean_object* v_keys_3920_, lean_object* v_vals_3921_, lean_object* v_heq_3922_, lean_object* v_i_3923_, lean_object* v_entries_3924_){
_start:
{
lean_object* v___x_3925_; 
v___x_3925_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_3919_, v_keys_3920_, v_vals_3921_, v_i_3923_, v_entries_3924_);
return v___x_3925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3926_, lean_object* v_depth_3927_, lean_object* v_keys_3928_, lean_object* v_vals_3929_, lean_object* v_heq_3930_, lean_object* v_i_3931_, lean_object* v_entries_3932_){
_start:
{
size_t v_depth_boxed_3933_; lean_object* v_res_3934_; 
v_depth_boxed_3933_ = lean_unbox_usize(v_depth_3927_);
lean_dec(v_depth_3927_);
v_res_3934_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(v_00_u03b2_3926_, v_depth_boxed_3933_, v_keys_3928_, v_vals_3929_, v_heq_3930_, v_i_3931_, v_entries_3932_);
lean_dec_ref(v_vals_3929_);
lean_dec_ref(v_keys_3928_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_3935_, lean_object* v_keys_3936_, lean_object* v_vals_3937_, lean_object* v_heq_3938_, lean_object* v_k_3939_, lean_object* v_miss_3940_, size_t v_i_3941_){
_start:
{
lean_object* v___x_3942_; 
v___x_3942_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3936_, v_vals_3937_, v_k_3939_, v_miss_3940_, v_i_3941_);
return v___x_3942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3943_, lean_object* v_keys_3944_, lean_object* v_vals_3945_, lean_object* v_heq_3946_, lean_object* v_k_3947_, lean_object* v_miss_3948_, lean_object* v_i_3949_){
_start:
{
size_t v_i_boxed_3950_; lean_object* v_res_3951_; 
v_i_boxed_3950_ = lean_unbox_usize(v_i_3949_);
lean_dec(v_i_3949_);
v_res_3951_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(v_00_u03b2_3943_, v_keys_3944_, v_vals_3945_, v_heq_3946_, v_k_3947_, v_miss_3948_, v_i_boxed_3950_);
lean_dec(v_miss_3948_);
lean_dec(v_k_3947_);
lean_dec_ref(v_vals_3945_);
lean_dec_ref(v_keys_3944_);
return v_res_3951_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3952_, lean_object* v_x_3953_, lean_object* v_x_3954_, lean_object* v_x_3955_, lean_object* v_x_3956_){
_start:
{
lean_object* v___x_3957_; 
v___x_3957_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_x_3953_, v_x_3954_, v_x_3955_, v_x_3956_);
return v___x_3957_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(lean_object* v_val_3958_, lean_object* v_k_3959_, lean_object* v_u_3960_, lean_object* v_as_x27_3961_, lean_object* v_b_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_){
_start:
{
if (!lean_is_scalar(v_as_x27_3961_))
{
lean_object* v_head_3976_; lean_object* v_tail_3977_; lean_object* v___x_3978_; uint8_t v___x_3979_; 
v_head_3976_ = lean_ctor_get(v_as_x27_3961_, 0);
v_tail_3977_ = lean_ctor_get(v_as_x27_3961_, 1);
v___x_3978_ = lean_box(0);
v___x_3979_ = lean_nat_dec_eq(v_head_3976_, v_val_3958_);
if (v___x_3979_ == 0)
{
lean_object* v___x_3980_; 
v___x_3980_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_val_3958_, v_head_3976_, v___y_3963_, v___y_3964_, v___y_3972_);
if (lean_ptr_tag(v___x_3980_) == 0)
{
lean_object* v_a_3981_; 
v_a_3981_ = lean_ctor_get(v___x_3980_, 0);
lean_inc(v_a_3981_);
lean_dec_ref_known(v___x_3980_, 1);
if (lean_obj_tag(v_a_3981_) == 1)
{
lean_object* v_val_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; 
v_val_3982_ = lean_ctor_get(v_a_3981_, 0);
lean_inc(v_val_3982_);
lean_dec_ref_known(v_a_3981_, 1);
v___x_3983_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_3959_, v_val_3982_);
lean_inc(v_head_3976_);
lean_inc(v_u_3960_);
v___x_3984_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3960_, v_head_3976_, v___x_3983_, v___y_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_);
lean_dec_ref(v___x_3983_);
if (lean_ptr_tag(v___x_3984_) == 0)
{
lean_dec_ref_known(v___x_3984_, 1);
v_as_x27_3961_ = v_tail_3977_;
v_b_3962_ = v___x_3978_;
goto _start;
}
else
{
lean_dec(v_u_3960_);
return v___x_3984_;
}
}
else
{
lean_dec(v_a_3981_);
v_as_x27_3961_ = v_tail_3977_;
v_b_3962_ = v___x_3978_;
goto _start;
}
}
else
{
lean_object* v_a_3987_; lean_object* v___x_3989_; uint8_t v_isShared_3990_; uint8_t v_isSharedCheck_3994_; 
lean_dec(v_u_3960_);
v_a_3987_ = lean_ctor_get(v___x_3980_, 0);
v_isSharedCheck_3994_ = !lean_is_exclusive(v___x_3980_);
if (v_isSharedCheck_3994_ == 0)
{
v___x_3989_ = v___x_3980_;
v_isShared_3990_ = v_isSharedCheck_3994_;
goto v_resetjp_3988_;
}
else
{
lean_inc(v_a_3987_);
lean_dec(v___x_3980_);
v___x_3989_ = lean_box(0);
v_isShared_3990_ = v_isSharedCheck_3994_;
goto v_resetjp_3988_;
}
v_resetjp_3988_:
{
lean_object* v___x_3992_; 
if (v_isShared_3990_ == 0)
{
v___x_3992_ = v___x_3989_;
goto v_reusejp_3991_;
}
else
{
lean_object* v_reuseFailAlloc_3993_; 
v_reuseFailAlloc_3993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3993_, 0, v_a_3987_);
v___x_3992_ = v_reuseFailAlloc_3993_;
goto v_reusejp_3991_;
}
v_reusejp_3991_:
{
return v___x_3992_;
}
}
}
}
else
{
v_as_x27_3961_ = v_tail_3977_;
v_b_3962_ = v___x_3978_;
goto _start;
}
}
else
{
lean_object* v___x_3975_; 
lean_dec(v_u_3960_);
v___x_3975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3975_, 0, v_b_3962_);
return v___x_3975_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_val_3996_ = _args[0];
lean_object* v_k_3997_ = _args[1];
lean_object* v_u_3998_ = _args[2];
lean_object* v_as_x27_3999_ = _args[3];
lean_object* v_b_4000_ = _args[4];
lean_object* v___y_4001_ = _args[5];
lean_object* v___y_4002_ = _args[6];
lean_object* v___y_4003_ = _args[7];
lean_object* v___y_4004_ = _args[8];
lean_object* v___y_4005_ = _args[9];
lean_object* v___y_4006_ = _args[10];
lean_object* v___y_4007_ = _args[11];
lean_object* v___y_4008_ = _args[12];
lean_object* v___y_4009_ = _args[13];
lean_object* v___y_4010_ = _args[14];
lean_object* v___y_4011_ = _args[15];
lean_object* v___y_4012_ = _args[16];
_start:
{
lean_object* v_res_4013_; 
v_res_4013_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_3996_, v_k_3997_, v_u_3998_, v_as_x27_3999_, v_b_4000_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_);
lean_dec(v___y_4011_);
lean_dec_ref(v___y_4010_);
lean_dec(v___y_4009_);
lean_dec_ref(v___y_4008_);
lean_dec(v___y_4007_);
lean_dec_ref(v___y_4006_);
lean_dec(v___y_4005_);
lean_dec_ref(v___y_4004_);
lean_dec(v___y_4003_);
lean_dec(v___y_4002_);
lean_dec(v___y_4001_);
lean_dec(v_as_x27_3999_);
lean_dec_ref(v_k_3997_);
lean_dec(v_val_3996_);
return v_res_4013_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(lean_object* v_val_4014_, lean_object* v_k_4015_, lean_object* v_v_4016_, lean_object* v_as_x27_4017_, lean_object* v_b_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_){
_start:
{
if (!lean_is_scalar(v_as_x27_4017_))
{
lean_object* v_head_4032_; lean_object* v_tail_4033_; lean_object* v___x_4034_; uint8_t v___x_4035_; 
v_head_4032_ = lean_ctor_get(v_as_x27_4017_, 0);
v_tail_4033_ = lean_ctor_get(v_as_x27_4017_, 1);
v___x_4034_ = lean_box(0);
v___x_4035_ = lean_nat_dec_eq(v_head_4032_, v_val_4014_);
if (v___x_4035_ == 0)
{
lean_object* v___x_4036_; 
v___x_4036_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_head_4032_, v_val_4014_, v___y_4019_, v___y_4020_, v___y_4028_);
if (lean_ptr_tag(v___x_4036_) == 0)
{
lean_object* v_a_4037_; 
v_a_4037_ = lean_ctor_get(v___x_4036_, 0);
lean_inc(v_a_4037_);
lean_dec_ref_known(v___x_4036_, 1);
if (lean_obj_tag(v_a_4037_) == 1)
{
lean_object* v_val_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; 
v_val_4038_ = lean_ctor_get(v_a_4037_, 0);
lean_inc(v_val_4038_);
lean_dec_ref_known(v_a_4037_, 1);
lean_inc_ref(v_k_4015_);
v___x_4039_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_4038_, v_k_4015_);
lean_dec(v_val_4038_);
lean_inc(v_v_4016_);
lean_inc(v_head_4032_);
v___x_4040_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_head_4032_, v_v_4016_, v___x_4039_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
lean_dec_ref(v___x_4039_);
if (lean_ptr_tag(v___x_4040_) == 0)
{
lean_dec_ref_known(v___x_4040_, 1);
v_as_x27_4017_ = v_tail_4033_;
v_b_4018_ = v___x_4034_;
goto _start;
}
else
{
lean_dec(v_v_4016_);
lean_dec_ref(v_k_4015_);
return v___x_4040_;
}
}
else
{
lean_dec(v_a_4037_);
v_as_x27_4017_ = v_tail_4033_;
v_b_4018_ = v___x_4034_;
goto _start;
}
}
else
{
lean_object* v_a_4043_; lean_object* v___x_4045_; uint8_t v_isShared_4046_; uint8_t v_isSharedCheck_4050_; 
lean_dec(v_v_4016_);
lean_dec_ref(v_k_4015_);
v_a_4043_ = lean_ctor_get(v___x_4036_, 0);
v_isSharedCheck_4050_ = !lean_is_exclusive(v___x_4036_);
if (v_isSharedCheck_4050_ == 0)
{
v___x_4045_ = v___x_4036_;
v_isShared_4046_ = v_isSharedCheck_4050_;
goto v_resetjp_4044_;
}
else
{
lean_inc(v_a_4043_);
lean_dec(v___x_4036_);
v___x_4045_ = lean_box(0);
v_isShared_4046_ = v_isSharedCheck_4050_;
goto v_resetjp_4044_;
}
v_resetjp_4044_:
{
lean_object* v___x_4048_; 
if (v_isShared_4046_ == 0)
{
v___x_4048_ = v___x_4045_;
goto v_reusejp_4047_;
}
else
{
lean_object* v_reuseFailAlloc_4049_; 
v_reuseFailAlloc_4049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4049_, 0, v_a_4043_);
v___x_4048_ = v_reuseFailAlloc_4049_;
goto v_reusejp_4047_;
}
v_reusejp_4047_:
{
return v___x_4048_;
}
}
}
}
else
{
v_as_x27_4017_ = v_tail_4033_;
v_b_4018_ = v___x_4034_;
goto _start;
}
}
else
{
lean_object* v___x_4031_; 
lean_dec(v_v_4016_);
lean_dec_ref(v_k_4015_);
v___x_4031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4031_, 0, v_b_4018_);
return v___x_4031_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_val_4052_ = _args[0];
lean_object* v_k_4053_ = _args[1];
lean_object* v_v_4054_ = _args[2];
lean_object* v_as_x27_4055_ = _args[3];
lean_object* v_b_4056_ = _args[4];
lean_object* v___y_4057_ = _args[5];
lean_object* v___y_4058_ = _args[6];
lean_object* v___y_4059_ = _args[7];
lean_object* v___y_4060_ = _args[8];
lean_object* v___y_4061_ = _args[9];
lean_object* v___y_4062_ = _args[10];
lean_object* v___y_4063_ = _args[11];
lean_object* v___y_4064_ = _args[12];
lean_object* v___y_4065_ = _args[13];
lean_object* v___y_4066_ = _args[14];
lean_object* v___y_4067_ = _args[15];
lean_object* v___y_4068_ = _args[16];
_start:
{
lean_object* v_res_4069_; 
v_res_4069_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4052_, v_k_4053_, v_v_4054_, v_as_x27_4055_, v_b_4056_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_, v___y_4061_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_);
lean_dec(v___y_4067_);
lean_dec_ref(v___y_4066_);
lean_dec(v___y_4065_);
lean_dec_ref(v___y_4064_);
lean_dec(v___y_4063_);
lean_dec_ref(v___y_4062_);
lean_dec(v___y_4061_);
lean_dec_ref(v___y_4060_);
lean_dec(v___y_4059_);
lean_dec(v___y_4058_);
lean_dec(v___y_4057_);
lean_dec(v_as_x27_4055_);
lean_dec(v_val_4052_);
return v_res_4069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(lean_object* v_u_4070_, lean_object* v_v_4071_, lean_object* v_k_4072_, lean_object* v_a_4073_, lean_object* v_a_4074_, lean_object* v_a_4075_, lean_object* v_a_4076_, lean_object* v_a_4077_, lean_object* v_a_4078_, lean_object* v_a_4079_, lean_object* v_a_4080_, lean_object* v_a_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_){
_start:
{
lean_object* v___x_4085_; lean_object* v___x_4086_; 
v___x_4085_ = lean_box(0);
v___x_4086_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4073_, v_a_4074_, v_a_4082_);
if (lean_ptr_tag(v___x_4086_) == 0)
{
lean_object* v_a_4087_; lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4127_; 
v_a_4087_ = lean_ctor_get(v___x_4086_, 0);
v_isSharedCheck_4127_ = !lean_is_exclusive(v___x_4086_);
if (v_isSharedCheck_4127_ == 0)
{
v___x_4089_ = v___x_4086_;
v_isShared_4090_ = v_isSharedCheck_4127_;
goto v_resetjp_4088_;
}
else
{
lean_inc(v_a_4087_);
lean_dec(v___x_4086_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4127_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
lean_object* v_zero_x3f_4091_; 
v_zero_x3f_4091_ = lean_ctor_get(v_a_4087_, 6);
lean_inc(v_zero_x3f_4091_);
if (lean_obj_tag(v_zero_x3f_4091_) == 1)
{
lean_object* v_cnstrPeers_4092_; lean_object* v_val_4093_; lean_object* v___y_4095_; lean_object* v___y_4100_; uint8_t v___x_4104_; 
v_cnstrPeers_4092_ = lean_ctor_get(v_a_4087_, 5);
lean_inc_ref(v_cnstrPeers_4092_);
lean_dec(v_a_4087_);
v_val_4093_ = lean_ctor_get(v_zero_x3f_4091_, 0);
lean_inc(v_val_4093_);
lean_dec_ref_known(v_zero_x3f_4091_, 1);
v___x_4104_ = lean_nat_dec_eq(v_u_4070_, v_v_4071_);
if (v___x_4104_ == 0)
{
uint8_t v___x_4105_; 
v___x_4105_ = lean_nat_dec_eq(v_v_4071_, v_val_4093_);
if (v___x_4105_ == 0)
{
uint8_t v___x_4106_; 
v___x_4106_ = lean_nat_dec_eq(v_u_4070_, v_val_4093_);
lean_dec(v_u_4070_);
if (v___x_4106_ == 0)
{
lean_object* v___x_4107_; lean_object* v___x_4109_; 
lean_dec(v_val_4093_);
lean_dec_ref(v_cnstrPeers_4092_);
lean_dec_ref(v_k_4072_);
lean_dec(v_v_4071_);
v___x_4107_ = lean_box(0);
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 0, v___x_4107_);
v___x_4109_ = v___x_4089_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v___x_4107_);
v___x_4109_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
return v___x_4109_;
}
}
else
{
lean_object* v_size_4111_; uint8_t v___x_4112_; 
lean_del_object(v___x_4089_);
v_size_4111_ = lean_ctor_get(v_cnstrPeers_4092_, 2);
v___x_4112_ = lean_nat_dec_lt(v_v_4071_, v_size_4111_);
if (v___x_4112_ == 0)
{
lean_object* v___x_4113_; 
lean_dec_ref(v_cnstrPeers_4092_);
v___x_4113_ = l_outOfBounds___redArg(v___x_4085_);
v___y_4100_ = v___x_4113_;
goto v___jp_4099_;
}
else
{
lean_object* v___x_4114_; 
v___x_4114_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4085_, v_cnstrPeers_4092_, v_v_4071_);
lean_dec_ref(v_cnstrPeers_4092_);
v___y_4100_ = v___x_4114_;
goto v___jp_4099_;
}
}
}
else
{
lean_object* v_size_4115_; uint8_t v___x_4116_; 
lean_del_object(v___x_4089_);
lean_dec(v_v_4071_);
v_size_4115_ = lean_ctor_get(v_cnstrPeers_4092_, 2);
v___x_4116_ = lean_nat_dec_lt(v_u_4070_, v_size_4115_);
if (v___x_4116_ == 0)
{
lean_object* v___x_4117_; 
lean_dec_ref(v_cnstrPeers_4092_);
v___x_4117_ = l_outOfBounds___redArg(v___x_4085_);
v___y_4095_ = v___x_4117_;
goto v___jp_4094_;
}
else
{
lean_object* v___x_4118_; 
v___x_4118_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4085_, v_cnstrPeers_4092_, v_u_4070_);
lean_dec_ref(v_cnstrPeers_4092_);
v___y_4095_ = v___x_4118_;
goto v___jp_4094_;
}
}
}
else
{
lean_object* v___x_4119_; lean_object* v___x_4121_; 
lean_dec(v_val_4093_);
lean_dec_ref(v_cnstrPeers_4092_);
lean_dec_ref(v_k_4072_);
lean_dec(v_v_4071_);
lean_dec(v_u_4070_);
v___x_4119_ = lean_box(0);
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 0, v___x_4119_);
v___x_4121_ = v___x_4089_;
goto v_reusejp_4120_;
}
else
{
lean_object* v_reuseFailAlloc_4122_; 
v_reuseFailAlloc_4122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4122_, 0, v___x_4119_);
v___x_4121_ = v_reuseFailAlloc_4122_;
goto v_reusejp_4120_;
}
v_reusejp_4120_:
{
return v___x_4121_;
}
}
v___jp_4094_:
{
lean_object* v___x_4096_; lean_object* v___x_4097_; 
v___x_4096_ = lean_box(0);
lean_inc(v_u_4070_);
v___x_4097_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_4093_, v_k_4072_, v_u_4070_, v___y_4095_, v___x_4096_, v_a_4073_, v_a_4074_, v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_, v_a_4083_);
lean_dec(v___y_4095_);
lean_dec_ref(v_k_4072_);
if (lean_ptr_tag(v___x_4097_) == 0)
{
lean_object* v___x_4098_; 
lean_dec_ref_known(v___x_4097_, 1);
v___x_4098_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_4070_, v_val_4093_, v_a_4073_, v_a_4074_, v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_, v_a_4083_);
lean_dec(v_val_4093_);
return v___x_4098_;
}
else
{
lean_dec(v_val_4093_);
lean_dec(v_u_4070_);
return v___x_4097_;
}
}
v___jp_4099_:
{
lean_object* v___x_4101_; lean_object* v___x_4102_; 
v___x_4101_ = lean_box(0);
lean_inc(v_v_4071_);
v___x_4102_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4093_, v_k_4072_, v_v_4071_, v___y_4100_, v___x_4101_, v_a_4073_, v_a_4074_, v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_, v_a_4083_);
lean_dec(v___y_4100_);
if (lean_ptr_tag(v___x_4102_) == 0)
{
lean_object* v___x_4103_; 
lean_dec_ref_known(v___x_4102_, 1);
v___x_4103_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_v_4071_, v_val_4093_, v_a_4073_, v_a_4074_, v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_, v_a_4083_);
lean_dec(v_val_4093_);
return v___x_4103_;
}
else
{
lean_dec(v_val_4093_);
lean_dec(v_v_4071_);
return v___x_4102_;
}
}
}
else
{
lean_object* v___x_4123_; lean_object* v___x_4125_; 
lean_dec(v_zero_x3f_4091_);
lean_dec(v_a_4087_);
lean_dec_ref(v_k_4072_);
lean_dec(v_v_4071_);
lean_dec(v_u_4070_);
v___x_4123_ = lean_box(0);
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 0, v___x_4123_);
v___x_4125_ = v___x_4089_;
goto v_reusejp_4124_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v___x_4123_);
v___x_4125_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4124_;
}
v_reusejp_4124_:
{
return v___x_4125_;
}
}
}
}
else
{
lean_object* v_a_4128_; lean_object* v___x_4130_; uint8_t v_isShared_4131_; uint8_t v_isSharedCheck_4135_; 
lean_dec_ref(v_k_4072_);
lean_dec(v_v_4071_);
lean_dec(v_u_4070_);
v_a_4128_ = lean_ctor_get(v___x_4086_, 0);
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4086_);
if (v_isSharedCheck_4135_ == 0)
{
v___x_4130_ = v___x_4086_;
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
else
{
lean_inc(v_a_4128_);
lean_dec(v___x_4086_);
v___x_4130_ = lean_box(0);
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
v_resetjp_4129_:
{
lean_object* v___x_4133_; 
if (v_isShared_4131_ == 0)
{
v___x_4133_ = v___x_4130_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_a_4128_);
v___x_4133_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
return v___x_4133_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero___boxed(lean_object* v_u_4136_, lean_object* v_v_4137_, lean_object* v_k_4138_, lean_object* v_a_4139_, lean_object* v_a_4140_, lean_object* v_a_4141_, lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_, lean_object* v_a_4145_, lean_object* v_a_4146_, lean_object* v_a_4147_, lean_object* v_a_4148_, lean_object* v_a_4149_, lean_object* v_a_4150_){
_start:
{
lean_object* v_res_4151_; 
v_res_4151_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_4136_, v_v_4137_, v_k_4138_, v_a_4139_, v_a_4140_, v_a_4141_, v_a_4142_, v_a_4143_, v_a_4144_, v_a_4145_, v_a_4146_, v_a_4147_, v_a_4148_, v_a_4149_);
lean_dec(v_a_4149_);
lean_dec_ref(v_a_4148_);
lean_dec(v_a_4147_);
lean_dec_ref(v_a_4146_);
lean_dec(v_a_4145_);
lean_dec_ref(v_a_4144_);
lean_dec(v_a_4143_);
lean_dec_ref(v_a_4142_);
lean_dec(v_a_4141_);
lean_dec(v_a_4140_);
lean_dec(v_a_4139_);
return v_res_4151_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(lean_object* v_val_4152_, lean_object* v_k_4153_, lean_object* v_u_4154_, lean_object* v_as_4155_, lean_object* v_as_x27_4156_, lean_object* v_b_4157_, lean_object* v_a_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_){
_start:
{
lean_object* v___x_4171_; 
v___x_4171_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_4152_, v_k_4153_, v_u_4154_, v_as_x27_4156_, v_b_4157_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_, v___y_4166_, v___y_4167_, v___y_4168_, v___y_4169_);
return v___x_4171_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___boxed(lean_object** _args){
lean_object* v_val_4172_ = _args[0];
lean_object* v_k_4173_ = _args[1];
lean_object* v_u_4174_ = _args[2];
lean_object* v_as_4175_ = _args[3];
lean_object* v_as_x27_4176_ = _args[4];
lean_object* v_b_4177_ = _args[5];
lean_object* v_a_4178_ = _args[6];
lean_object* v___y_4179_ = _args[7];
lean_object* v___y_4180_ = _args[8];
lean_object* v___y_4181_ = _args[9];
lean_object* v___y_4182_ = _args[10];
lean_object* v___y_4183_ = _args[11];
lean_object* v___y_4184_ = _args[12];
lean_object* v___y_4185_ = _args[13];
lean_object* v___y_4186_ = _args[14];
lean_object* v___y_4187_ = _args[15];
lean_object* v___y_4188_ = _args[16];
lean_object* v___y_4189_ = _args[17];
lean_object* v___y_4190_ = _args[18];
_start:
{
lean_object* v_res_4191_; 
v_res_4191_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(v_val_4172_, v_k_4173_, v_u_4174_, v_as_4175_, v_as_x27_4176_, v_b_4177_, v_a_4178_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_);
lean_dec(v___y_4189_);
lean_dec_ref(v___y_4188_);
lean_dec(v___y_4187_);
lean_dec_ref(v___y_4186_);
lean_dec(v___y_4185_);
lean_dec_ref(v___y_4184_);
lean_dec(v___y_4183_);
lean_dec_ref(v___y_4182_);
lean_dec(v___y_4181_);
lean_dec(v___y_4180_);
lean_dec(v___y_4179_);
lean_dec(v_as_x27_4176_);
lean_dec(v_as_4175_);
lean_dec_ref(v_k_4173_);
lean_dec(v_val_4172_);
return v_res_4191_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(lean_object* v_val_4192_, lean_object* v_k_4193_, lean_object* v_v_4194_, lean_object* v_as_4195_, lean_object* v_as_x27_4196_, lean_object* v_b_4197_, lean_object* v_a_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_){
_start:
{
lean_object* v___x_4211_; 
v___x_4211_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4192_, v_k_4193_, v_v_4194_, v_as_x27_4196_, v_b_4197_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_);
return v___x_4211_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___boxed(lean_object** _args){
lean_object* v_val_4212_ = _args[0];
lean_object* v_k_4213_ = _args[1];
lean_object* v_v_4214_ = _args[2];
lean_object* v_as_4215_ = _args[3];
lean_object* v_as_x27_4216_ = _args[4];
lean_object* v_b_4217_ = _args[5];
lean_object* v_a_4218_ = _args[6];
lean_object* v___y_4219_ = _args[7];
lean_object* v___y_4220_ = _args[8];
lean_object* v___y_4221_ = _args[9];
lean_object* v___y_4222_ = _args[10];
lean_object* v___y_4223_ = _args[11];
lean_object* v___y_4224_ = _args[12];
lean_object* v___y_4225_ = _args[13];
lean_object* v___y_4226_ = _args[14];
lean_object* v___y_4227_ = _args[15];
lean_object* v___y_4228_ = _args[16];
lean_object* v___y_4229_ = _args[17];
lean_object* v___y_4230_ = _args[18];
_start:
{
lean_object* v_res_4231_; 
v_res_4231_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(v_val_4212_, v_k_4213_, v_v_4214_, v_as_4215_, v_as_x27_4216_, v_b_4217_, v_a_4218_, v___y_4219_, v___y_4220_, v___y_4221_, v___y_4222_, v___y_4223_, v___y_4224_, v___y_4225_, v___y_4226_, v___y_4227_, v___y_4228_, v___y_4229_);
lean_dec(v___y_4229_);
lean_dec_ref(v___y_4228_);
lean_dec(v___y_4227_);
lean_dec_ref(v___y_4226_);
lean_dec(v___y_4225_);
lean_dec_ref(v___y_4224_);
lean_dec(v___y_4223_);
lean_dec_ref(v___y_4222_);
lean_dec(v___y_4221_);
lean_dec(v___y_4220_);
lean_dec(v___y_4219_);
lean_dec(v_as_x27_4216_);
lean_dec(v_as_4215_);
lean_dec(v_val_4212_);
return v_res_4231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(lean_object* v_u_4232_, lean_object* v_v_4233_, lean_object* v_k_4234_, lean_object* v_w_4235_, lean_object* v_a_4236_, lean_object* v_a_4237_, lean_object* v_a_4238_, lean_object* v_a_4239_, lean_object* v_a_4240_, lean_object* v_a_4241_, lean_object* v_a_4242_, lean_object* v_a_4243_, lean_object* v_a_4244_, lean_object* v_a_4245_, lean_object* v_a_4246_){
_start:
{
lean_object* v___x_4248_; 
v___x_4248_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_4232_, v_v_4233_, v_k_4234_, v_a_4236_, v_a_4237_, v_a_4245_);
if (lean_ptr_tag(v___x_4248_) == 0)
{
lean_object* v_a_4249_; lean_object* v___x_4251_; uint8_t v_isShared_4252_; uint8_t v_isSharedCheck_4272_; 
v_a_4249_ = lean_ctor_get(v___x_4248_, 0);
v_isSharedCheck_4272_ = !lean_is_exclusive(v___x_4248_);
if (v_isSharedCheck_4272_ == 0)
{
v___x_4251_ = v___x_4248_;
v_isShared_4252_ = v_isSharedCheck_4272_;
goto v_resetjp_4250_;
}
else
{
lean_inc(v_a_4249_);
lean_dec(v___x_4248_);
v___x_4251_ = lean_box(0);
v_isShared_4252_ = v_isSharedCheck_4272_;
goto v_resetjp_4250_;
}
v_resetjp_4250_:
{
uint8_t v___x_4253_; 
v___x_4253_ = lean_unbox(v_a_4249_);
lean_dec(v_a_4249_);
if (v___x_4253_ == 0)
{
lean_object* v___x_4254_; lean_object* v___x_4256_; 
lean_dec_ref(v_k_4234_);
lean_dec(v_v_4233_);
lean_dec(v_u_4232_);
v___x_4254_ = lean_box(0);
if (v_isShared_4252_ == 0)
{
lean_ctor_set(v___x_4251_, 0, v___x_4254_);
v___x_4256_ = v___x_4251_;
goto v_reusejp_4255_;
}
else
{
lean_object* v_reuseFailAlloc_4257_; 
v_reuseFailAlloc_4257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4257_, 0, v___x_4254_);
v___x_4256_ = v_reuseFailAlloc_4257_;
goto v_reusejp_4255_;
}
v_reusejp_4255_:
{
return v___x_4256_;
}
}
else
{
lean_object* v___x_4258_; 
lean_del_object(v___x_4251_);
lean_inc_ref(v_k_4234_);
lean_inc(v_v_4233_);
lean_inc(v_u_4232_);
v___x_4258_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_4232_, v_v_4233_, v_k_4234_, v_a_4236_, v_a_4237_);
if (lean_ptr_tag(v___x_4258_) == 0)
{
lean_object* v___x_4259_; 
lean_dec_ref_known(v___x_4258_, 1);
v___x_4259_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_w_4235_, v_v_4233_, v_a_4236_, v_a_4237_, v_a_4243_, v_a_4244_, v_a_4245_, v_a_4246_);
if (lean_ptr_tag(v___x_4259_) == 0)
{
lean_object* v_a_4260_; lean_object* v___x_4261_; 
v_a_4260_ = lean_ctor_get(v___x_4259_, 0);
lean_inc(v_a_4260_);
lean_dec_ref_known(v___x_4259_, 1);
lean_inc(v_v_4233_);
lean_inc(v_u_4232_);
v___x_4261_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_4232_, v_v_4233_, v_a_4260_, v_a_4236_, v_a_4237_);
if (lean_ptr_tag(v___x_4261_) == 0)
{
lean_object* v___x_4262_; 
lean_dec_ref_known(v___x_4261_, 1);
lean_inc(v_v_4233_);
lean_inc(v_u_4232_);
v___x_4262_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_4232_, v_v_4233_, v_k_4234_, v_a_4236_, v_a_4237_, v_a_4238_, v_a_4239_, v_a_4240_, v_a_4241_, v_a_4242_, v_a_4243_, v_a_4244_, v_a_4245_, v_a_4246_);
if (lean_ptr_tag(v___x_4262_) == 0)
{
lean_object* v___x_4263_; 
lean_dec_ref_known(v___x_4262_, 1);
v___x_4263_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_4232_, v_v_4233_, v_k_4234_, v_a_4236_, v_a_4237_, v_a_4238_, v_a_4239_, v_a_4240_, v_a_4241_, v_a_4242_, v_a_4243_, v_a_4244_, v_a_4245_, v_a_4246_);
return v___x_4263_;
}
else
{
lean_dec_ref(v_k_4234_);
lean_dec(v_v_4233_);
lean_dec(v_u_4232_);
return v___x_4262_;
}
}
else
{
lean_dec_ref(v_k_4234_);
lean_dec(v_v_4233_);
lean_dec(v_u_4232_);
return v___x_4261_;
}
}
else
{
lean_object* v_a_4264_; lean_object* v___x_4266_; uint8_t v_isShared_4267_; uint8_t v_isSharedCheck_4271_; 
lean_dec_ref(v_k_4234_);
lean_dec(v_v_4233_);
lean_dec(v_u_4232_);
v_a_4264_ = lean_ctor_get(v___x_4259_, 0);
v_isSharedCheck_4271_ = !lean_is_exclusive(v___x_4259_);
if (v_isSharedCheck_4271_ == 0)
{
v___x_4266_ = v___x_4259_;
v_isShared_4267_ = v_isSharedCheck_4271_;
goto v_resetjp_4265_;
}
else
{
lean_inc(v_a_4264_);
lean_dec(v___x_4259_);
v___x_4266_ = lean_box(0);
v_isShared_4267_ = v_isSharedCheck_4271_;
goto v_resetjp_4265_;
}
v_resetjp_4265_:
{
lean_object* v___x_4269_; 
if (v_isShared_4267_ == 0)
{
v___x_4269_ = v___x_4266_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4270_; 
v_reuseFailAlloc_4270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4270_, 0, v_a_4264_);
v___x_4269_ = v_reuseFailAlloc_4270_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
return v___x_4269_;
}
}
}
}
else
{
lean_dec_ref(v_k_4234_);
lean_dec(v_v_4233_);
lean_dec(v_u_4232_);
return v___x_4258_;
}
}
}
}
else
{
lean_object* v_a_4273_; lean_object* v___x_4275_; uint8_t v_isShared_4276_; uint8_t v_isSharedCheck_4280_; 
lean_dec_ref(v_k_4234_);
lean_dec(v_v_4233_);
lean_dec(v_u_4232_);
v_a_4273_ = lean_ctor_get(v___x_4248_, 0);
v_isSharedCheck_4280_ = !lean_is_exclusive(v___x_4248_);
if (v_isSharedCheck_4280_ == 0)
{
v___x_4275_ = v___x_4248_;
v_isShared_4276_ = v_isSharedCheck_4280_;
goto v_resetjp_4274_;
}
else
{
lean_inc(v_a_4273_);
lean_dec(v___x_4248_);
v___x_4275_ = lean_box(0);
v_isShared_4276_ = v_isSharedCheck_4280_;
goto v_resetjp_4274_;
}
v_resetjp_4274_:
{
lean_object* v___x_4278_; 
if (v_isShared_4276_ == 0)
{
v___x_4278_ = v___x_4275_;
goto v_reusejp_4277_;
}
else
{
lean_object* v_reuseFailAlloc_4279_; 
v_reuseFailAlloc_4279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4279_, 0, v_a_4273_);
v___x_4278_ = v_reuseFailAlloc_4279_;
goto v_reusejp_4277_;
}
v_reusejp_4277_:
{
return v___x_4278_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter___boxed(lean_object* v_u_4281_, lean_object* v_v_4282_, lean_object* v_k_4283_, lean_object* v_w_4284_, lean_object* v_a_4285_, lean_object* v_a_4286_, lean_object* v_a_4287_, lean_object* v_a_4288_, lean_object* v_a_4289_, lean_object* v_a_4290_, lean_object* v_a_4291_, lean_object* v_a_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_){
_start:
{
lean_object* v_res_4297_; 
v_res_4297_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_u_4281_, v_v_4282_, v_k_4283_, v_w_4284_, v_a_4285_, v_a_4286_, v_a_4287_, v_a_4288_, v_a_4289_, v_a_4290_, v_a_4291_, v_a_4292_, v_a_4293_, v_a_4294_, v_a_4295_);
lean_dec(v_a_4295_);
lean_dec_ref(v_a_4294_);
lean_dec(v_a_4293_);
lean_dec_ref(v_a_4292_);
lean_dec(v_a_4291_);
lean_dec_ref(v_a_4290_);
lean_dec(v_a_4289_);
lean_dec_ref(v_a_4288_);
lean_dec(v_a_4287_);
lean_dec(v_a_4286_);
lean_dec(v_a_4285_);
lean_dec(v_w_4284_);
return v_res_4297_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(lean_object* v_x_4298_, lean_object* v_x_4299_){
_start:
{
if (!lean_is_scalar(v_x_4298_))
{
if (!lean_is_scalar(v_x_4299_))
{
lean_object* v_val_4303_; lean_object* v_val_4304_; uint8_t v___x_4305_; 
v_val_4303_ = lean_ctor_get(v_x_4298_, 0);
v_val_4304_ = lean_ctor_get(v_x_4299_, 0);
v___x_4305_ = lean_nat_dec_eq(v_val_4303_, v_val_4304_);
return v___x_4305_;
}
else
{
uint8_t v___x_4302_; 
v___x_4302_ = 0;
return v___x_4302_;
}
}
else
{
if (!lean_is_scalar(v_x_4299_))
{
uint8_t v___x_4301_; 
v___x_4301_ = 0;
return v___x_4301_;
}
else
{
uint8_t v___x_4300_; 
v___x_4300_ = 1;
return v___x_4300_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2___boxed(lean_object* v_x_4306_, lean_object* v_x_4307_){
_start:
{
uint8_t v_res_4308_; lean_object* v_r_4309_; 
v_res_4308_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_x_4306_, v_x_4307_);
lean_dec(v_x_4307_);
lean_dec(v_x_4306_);
v_r_4309_ = lean_box(v_res_4308_);
return v_r_4309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(lean_object* v_k_4310_, lean_object* v_v_4311_, lean_object* v_x_4312_, lean_object* v_____s_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_, lean_object* v___y_4321_, lean_object* v___y_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_){
_start:
{
lean_object* v_fst_4326_; lean_object* v_snd_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; 
v_fst_4326_ = lean_ctor_get(v_x_4312_, 0);
v_snd_4327_ = lean_ctor_get(v_x_4312_, 1);
v___x_4328_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_4327_, v_k_4310_);
v___x_4329_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_fst_4326_, v_v_4311_, v___x_4328_, v___y_4314_, v___y_4315_, v___y_4323_);
lean_dec_ref(v___x_4328_);
if (lean_ptr_tag(v___x_4329_) == 0)
{
lean_object* v_a_4330_; lean_object* v___x_4332_; uint8_t v_isShared_4333_; uint8_t v_isSharedCheck_4344_; 
v_a_4330_ = lean_ctor_get(v___x_4329_, 0);
v_isSharedCheck_4344_ = !lean_is_exclusive(v___x_4329_);
if (v_isSharedCheck_4344_ == 0)
{
v___x_4332_ = v___x_4329_;
v_isShared_4333_ = v_isSharedCheck_4344_;
goto v_resetjp_4331_;
}
else
{
lean_inc(v_a_4330_);
lean_dec(v___x_4329_);
v___x_4332_ = lean_box(0);
v_isShared_4333_ = v_isSharedCheck_4344_;
goto v_resetjp_4331_;
}
v_resetjp_4331_:
{
uint8_t v___x_4334_; 
v___x_4334_ = lean_unbox(v_a_4330_);
lean_dec(v_a_4330_);
if (v___x_4334_ == 0)
{
lean_object* v___x_4335_; lean_object* v___x_4337_; 
lean_dec_ref(v_x_4312_);
v___x_4335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4335_, 0, v_____s_4313_);
if (v_isShared_4333_ == 0)
{
lean_ctor_set(v___x_4332_, 0, v___x_4335_);
v___x_4337_ = v___x_4332_;
goto v_reusejp_4336_;
}
else
{
lean_object* v_reuseFailAlloc_4338_; 
v_reuseFailAlloc_4338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4338_, 0, v___x_4335_);
v___x_4337_ = v_reuseFailAlloc_4338_;
goto v_reusejp_4336_;
}
v_reusejp_4336_:
{
return v___x_4337_;
}
}
else
{
lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4342_; 
v___x_4339_ = lean_array_push(v_____s_4313_, v_x_4312_);
v___x_4340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4340_, 0, v___x_4339_);
if (v_isShared_4333_ == 0)
{
lean_ctor_set(v___x_4332_, 0, v___x_4340_);
v___x_4342_ = v___x_4332_;
goto v_reusejp_4341_;
}
else
{
lean_object* v_reuseFailAlloc_4343_; 
v_reuseFailAlloc_4343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4343_, 0, v___x_4340_);
v___x_4342_ = v_reuseFailAlloc_4343_;
goto v_reusejp_4341_;
}
v_reusejp_4341_:
{
return v___x_4342_;
}
}
}
}
else
{
lean_object* v_a_4345_; lean_object* v___x_4347_; uint8_t v_isShared_4348_; uint8_t v_isSharedCheck_4352_; 
lean_dec_ref(v_____s_4313_);
lean_dec_ref(v_x_4312_);
v_a_4345_ = lean_ctor_get(v___x_4329_, 0);
v_isSharedCheck_4352_ = !lean_is_exclusive(v___x_4329_);
if (v_isSharedCheck_4352_ == 0)
{
v___x_4347_ = v___x_4329_;
v_isShared_4348_ = v_isSharedCheck_4352_;
goto v_resetjp_4346_;
}
else
{
lean_inc(v_a_4345_);
lean_dec(v___x_4329_);
v___x_4347_ = lean_box(0);
v_isShared_4348_ = v_isSharedCheck_4352_;
goto v_resetjp_4346_;
}
v_resetjp_4346_:
{
lean_object* v___x_4350_; 
if (v_isShared_4348_ == 0)
{
v___x_4350_ = v___x_4347_;
goto v_reusejp_4349_;
}
else
{
lean_object* v_reuseFailAlloc_4351_; 
v_reuseFailAlloc_4351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4351_, 0, v_a_4345_);
v___x_4350_ = v_reuseFailAlloc_4351_;
goto v_reusejp_4349_;
}
v_reusejp_4349_:
{
return v___x_4350_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed(lean_object* v_k_4353_, lean_object* v_v_4354_, lean_object* v_x_4355_, lean_object* v_____s_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_){
_start:
{
lean_object* v_res_4369_; 
v_res_4369_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(v_k_4353_, v_v_4354_, v_x_4355_, v_____s_4356_, v___y_4357_, v___y_4358_, v___y_4359_, v___y_4360_, v___y_4361_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_, v___y_4366_, v___y_4367_);
lean_dec(v___y_4367_);
lean_dec_ref(v___y_4366_);
lean_dec(v___y_4365_);
lean_dec_ref(v___y_4364_);
lean_dec(v___y_4363_);
lean_dec_ref(v___y_4362_);
lean_dec(v___y_4361_);
lean_dec_ref(v___y_4360_);
lean_dec(v___y_4359_);
lean_dec(v___y_4358_);
lean_dec(v___y_4357_);
lean_dec(v_v_4354_);
return v_res_4369_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(lean_object* v_k_4370_, lean_object* v_u_4371_, lean_object* v_x_4372_, lean_object* v_____s_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_){
_start:
{
lean_object* v_fst_4386_; lean_object* v_snd_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; 
v_fst_4386_ = lean_ctor_get(v_x_4372_, 0);
v_snd_4387_ = lean_ctor_get(v_x_4372_, 1);
lean_inc(v_snd_4387_);
v___x_4388_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_4370_, v_snd_4387_);
v___x_4389_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_4371_, v_fst_4386_, v___x_4388_, v___y_4374_, v___y_4375_, v___y_4383_);
lean_dec_ref(v___x_4388_);
if (lean_ptr_tag(v___x_4389_) == 0)
{
lean_object* v_a_4390_; lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4404_; 
v_a_4390_ = lean_ctor_get(v___x_4389_, 0);
v_isSharedCheck_4404_ = !lean_is_exclusive(v___x_4389_);
if (v_isSharedCheck_4404_ == 0)
{
v___x_4392_ = v___x_4389_;
v_isShared_4393_ = v_isSharedCheck_4404_;
goto v_resetjp_4391_;
}
else
{
lean_inc(v_a_4390_);
lean_dec(v___x_4389_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4404_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
uint8_t v___x_4394_; 
v___x_4394_ = lean_unbox(v_a_4390_);
lean_dec(v_a_4390_);
if (v___x_4394_ == 0)
{
lean_object* v___x_4395_; lean_object* v___x_4397_; 
lean_dec_ref(v_x_4372_);
v___x_4395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4395_, 0, v_____s_4373_);
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 0, v___x_4395_);
v___x_4397_ = v___x_4392_;
goto v_reusejp_4396_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v___x_4395_);
v___x_4397_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4396_;
}
v_reusejp_4396_:
{
return v___x_4397_;
}
}
else
{
lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v___x_4402_; 
v___x_4399_ = lean_array_push(v_____s_4373_, v_x_4372_);
v___x_4400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4400_, 0, v___x_4399_);
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 0, v___x_4400_);
v___x_4402_ = v___x_4392_;
goto v_reusejp_4401_;
}
else
{
lean_object* v_reuseFailAlloc_4403_; 
v_reuseFailAlloc_4403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4403_, 0, v___x_4400_);
v___x_4402_ = v_reuseFailAlloc_4403_;
goto v_reusejp_4401_;
}
v_reusejp_4401_:
{
return v___x_4402_;
}
}
}
}
else
{
lean_object* v_a_4405_; lean_object* v___x_4407_; uint8_t v_isShared_4408_; uint8_t v_isSharedCheck_4412_; 
lean_dec_ref(v_____s_4373_);
lean_dec_ref(v_x_4372_);
v_a_4405_ = lean_ctor_get(v___x_4389_, 0);
v_isSharedCheck_4412_ = !lean_is_exclusive(v___x_4389_);
if (v_isSharedCheck_4412_ == 0)
{
v___x_4407_ = v___x_4389_;
v_isShared_4408_ = v_isSharedCheck_4412_;
goto v_resetjp_4406_;
}
else
{
lean_inc(v_a_4405_);
lean_dec(v___x_4389_);
v___x_4407_ = lean_box(0);
v_isShared_4408_ = v_isSharedCheck_4412_;
goto v_resetjp_4406_;
}
v_resetjp_4406_:
{
lean_object* v___x_4410_; 
if (v_isShared_4408_ == 0)
{
v___x_4410_ = v___x_4407_;
goto v_reusejp_4409_;
}
else
{
lean_object* v_reuseFailAlloc_4411_; 
v_reuseFailAlloc_4411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4411_, 0, v_a_4405_);
v___x_4410_ = v_reuseFailAlloc_4411_;
goto v_reusejp_4409_;
}
v_reusejp_4409_:
{
return v___x_4410_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed(lean_object* v_k_4413_, lean_object* v_u_4414_, lean_object* v_x_4415_, lean_object* v_____s_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_){
_start:
{
lean_object* v_res_4429_; 
v_res_4429_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(v_k_4413_, v_u_4414_, v_x_4415_, v_____s_4416_, v___y_4417_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_, v___y_4423_, v___y_4424_, v___y_4425_, v___y_4426_, v___y_4427_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
lean_dec(v___y_4423_);
lean_dec_ref(v___y_4422_);
lean_dec(v___y_4421_);
lean_dec_ref(v___y_4420_);
lean_dec(v___y_4419_);
lean_dec(v___y_4418_);
lean_dec(v___y_4417_);
lean_dec(v_u_4414_);
lean_dec_ref(v_k_4413_);
return v_res_4429_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(lean_object* v___x_4430_, lean_object* v_fst_4431_, lean_object* v_v_4432_, lean_object* v_as_4433_, size_t v_sz_4434_, size_t v_i_4435_, lean_object* v_b_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_){
_start:
{
uint8_t v___x_4449_; 
v___x_4449_ = lean_usize_dec_lt(v_i_4435_, v_sz_4434_);
if (v___x_4449_ == 0)
{
lean_object* v___x_4450_; 
lean_dec(v_fst_4431_);
v___x_4450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4450_, 0, v_b_4436_);
return v___x_4450_;
}
else
{
lean_object* v_a_4451_; lean_object* v_fst_4452_; lean_object* v_snd_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; 
v_a_4451_ = lean_array_uget_borrowed(v_as_4433_, v_i_4435_);
v_fst_4452_ = lean_ctor_get(v_a_4451_, 0);
v_snd_4453_ = lean_ctor_get(v_a_4451_, 1);
v___x_4454_ = lean_box(0);
lean_inc(v_snd_4453_);
v___x_4455_ = l_Lean_Meta_Grind_Order_Weight_add(v___x_4430_, v_snd_4453_);
lean_inc(v_fst_4452_);
lean_inc(v_fst_4431_);
v___x_4456_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_4431_, v_fst_4452_, v___x_4455_, v_v_4432_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_);
if (lean_ptr_tag(v___x_4456_) == 0)
{
size_t v___x_4457_; size_t v___x_4458_; 
lean_dec_ref_known(v___x_4456_, 1);
v___x_4457_ = ((size_t)1ULL);
v___x_4458_ = lean_usize_add(v_i_4435_, v___x_4457_);
v_i_4435_ = v___x_4458_;
v_b_4436_ = v___x_4454_;
goto _start;
}
else
{
lean_dec(v_fst_4431_);
return v___x_4456_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0___boxed(lean_object** _args){
lean_object* v___x_4460_ = _args[0];
lean_object* v_fst_4461_ = _args[1];
lean_object* v_v_4462_ = _args[2];
lean_object* v_as_4463_ = _args[3];
lean_object* v_sz_4464_ = _args[4];
lean_object* v_i_4465_ = _args[5];
lean_object* v_b_4466_ = _args[6];
lean_object* v___y_4467_ = _args[7];
lean_object* v___y_4468_ = _args[8];
lean_object* v___y_4469_ = _args[9];
lean_object* v___y_4470_ = _args[10];
lean_object* v___y_4471_ = _args[11];
lean_object* v___y_4472_ = _args[12];
lean_object* v___y_4473_ = _args[13];
lean_object* v___y_4474_ = _args[14];
lean_object* v___y_4475_ = _args[15];
lean_object* v___y_4476_ = _args[16];
lean_object* v___y_4477_ = _args[17];
lean_object* v___y_4478_ = _args[18];
_start:
{
size_t v_sz_boxed_4479_; size_t v_i_boxed_4480_; lean_object* v_res_4481_; 
v_sz_boxed_4479_ = lean_unbox_usize(v_sz_4464_);
lean_dec(v_sz_4464_);
v_i_boxed_4480_ = lean_unbox_usize(v_i_4465_);
lean_dec(v_i_4465_);
v_res_4481_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_4460_, v_fst_4461_, v_v_4462_, v_as_4463_, v_sz_boxed_4479_, v_i_boxed_4480_, v_b_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_);
lean_dec(v___y_4477_);
lean_dec_ref(v___y_4476_);
lean_dec(v___y_4475_);
lean_dec_ref(v___y_4474_);
lean_dec(v___y_4473_);
lean_dec_ref(v___y_4472_);
lean_dec(v___y_4471_);
lean_dec_ref(v___y_4470_);
lean_dec(v___y_4469_);
lean_dec(v___y_4468_);
lean_dec(v___y_4467_);
lean_dec_ref(v_as_4463_);
lean_dec(v_v_4462_);
lean_dec_ref(v___x_4460_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(lean_object* v_k_4482_, lean_object* v_v_4483_, lean_object* v_u_4484_, lean_object* v_ts_4485_, lean_object* v_as_4486_, size_t v_sz_4487_, size_t v_i_4488_, lean_object* v_b_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_, lean_object* v___y_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_){
_start:
{
uint8_t v___x_4502_; 
v___x_4502_ = lean_usize_dec_lt(v_i_4488_, v_sz_4487_);
if (v___x_4502_ == 0)
{
lean_object* v___x_4503_; 
lean_dec(v_v_4483_);
lean_dec_ref(v_k_4482_);
v___x_4503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4503_, 0, v_b_4489_);
return v___x_4503_;
}
else
{
lean_object* v_a_4504_; lean_object* v_fst_4505_; lean_object* v_snd_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; 
v_a_4504_ = lean_array_uget_borrowed(v_as_4486_, v_i_4488_);
v_fst_4505_ = lean_ctor_get(v_a_4504_, 0);
v_snd_4506_ = lean_ctor_get(v_a_4504_, 1);
v___x_4507_ = lean_box(0);
lean_inc_ref(v_k_4482_);
v___x_4508_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_4506_, v_k_4482_);
lean_inc_ref(v___x_4508_);
lean_inc(v_v_4483_);
lean_inc(v_fst_4505_);
v___x_4509_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_4505_, v_v_4483_, v___x_4508_, v_u_4484_, v___y_4490_, v___y_4491_, v___y_4492_, v___y_4493_, v___y_4494_, v___y_4495_, v___y_4496_, v___y_4497_, v___y_4498_, v___y_4499_, v___y_4500_);
if (lean_ptr_tag(v___x_4509_) == 0)
{
size_t v_sz_4510_; size_t v___x_4511_; lean_object* v___x_4512_; 
lean_dec_ref_known(v___x_4509_, 1);
v_sz_4510_ = lean_array_size(v_ts_4485_);
v___x_4511_ = ((size_t)0ULL);
lean_inc(v_fst_4505_);
v___x_4512_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_4508_, v_fst_4505_, v_v_4483_, v_ts_4485_, v_sz_4510_, v___x_4511_, v___x_4507_, v___y_4490_, v___y_4491_, v___y_4492_, v___y_4493_, v___y_4494_, v___y_4495_, v___y_4496_, v___y_4497_, v___y_4498_, v___y_4499_, v___y_4500_);
lean_dec_ref(v___x_4508_);
if (lean_ptr_tag(v___x_4512_) == 0)
{
size_t v___x_4513_; size_t v___x_4514_; 
lean_dec_ref_known(v___x_4512_, 1);
v___x_4513_ = ((size_t)1ULL);
v___x_4514_ = lean_usize_add(v_i_4488_, v___x_4513_);
v_i_4488_ = v___x_4514_;
v_b_4489_ = v___x_4507_;
goto _start;
}
else
{
lean_dec(v_v_4483_);
lean_dec_ref(v_k_4482_);
return v___x_4512_;
}
}
else
{
lean_dec_ref(v___x_4508_);
lean_dec(v_v_4483_);
lean_dec_ref(v_k_4482_);
return v___x_4509_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1___boxed(lean_object** _args){
lean_object* v_k_4516_ = _args[0];
lean_object* v_v_4517_ = _args[1];
lean_object* v_u_4518_ = _args[2];
lean_object* v_ts_4519_ = _args[3];
lean_object* v_as_4520_ = _args[4];
lean_object* v_sz_4521_ = _args[5];
lean_object* v_i_4522_ = _args[6];
lean_object* v_b_4523_ = _args[7];
lean_object* v___y_4524_ = _args[8];
lean_object* v___y_4525_ = _args[9];
lean_object* v___y_4526_ = _args[10];
lean_object* v___y_4527_ = _args[11];
lean_object* v___y_4528_ = _args[12];
lean_object* v___y_4529_ = _args[13];
lean_object* v___y_4530_ = _args[14];
lean_object* v___y_4531_ = _args[15];
lean_object* v___y_4532_ = _args[16];
lean_object* v___y_4533_ = _args[17];
lean_object* v___y_4534_ = _args[18];
lean_object* v___y_4535_ = _args[19];
_start:
{
size_t v_sz_boxed_4536_; size_t v_i_boxed_4537_; lean_object* v_res_4538_; 
v_sz_boxed_4536_ = lean_unbox_usize(v_sz_4521_);
lean_dec(v_sz_4521_);
v_i_boxed_4537_ = lean_unbox_usize(v_i_4522_);
lean_dec(v_i_4522_);
v_res_4538_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_4516_, v_v_4517_, v_u_4518_, v_ts_4519_, v_as_4520_, v_sz_boxed_4536_, v_i_boxed_4537_, v_b_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_);
lean_dec(v___y_4534_);
lean_dec_ref(v___y_4533_);
lean_dec(v___y_4532_);
lean_dec_ref(v___y_4531_);
lean_dec(v___y_4530_);
lean_dec_ref(v___y_4529_);
lean_dec(v___y_4528_);
lean_dec_ref(v___y_4527_);
lean_dec(v___y_4526_);
lean_dec(v___y_4525_);
lean_dec(v___y_4524_);
lean_dec_ref(v_as_4520_);
lean_dec_ref(v_ts_4519_);
lean_dec(v_u_4518_);
return v_res_4538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(lean_object* v_f_4539_, lean_object* v_keys_4540_, lean_object* v_vals_4541_, lean_object* v_i_4542_, lean_object* v_acc_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_){
_start:
{
lean_object* v___x_4556_; uint8_t v___x_4557_; 
v___x_4556_ = lean_array_get_size(v_keys_4540_);
v___x_4557_ = lean_nat_dec_lt(v_i_4542_, v___x_4556_);
if (v___x_4557_ == 0)
{
lean_object* v___x_4558_; lean_object* v___x_4559_; 
lean_dec(v_i_4542_);
lean_dec_ref(v_f_4539_);
v___x_4558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4558_, 0, v_acc_4543_);
v___x_4559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
return v___x_4559_;
}
else
{
lean_object* v_k_4560_; lean_object* v_v_4561_; lean_object* v___x_4562_; 
v_k_4560_ = lean_array_fget_borrowed(v_keys_4540_, v_i_4542_);
v_v_4561_ = lean_array_fget_borrowed(v_vals_4541_, v_i_4542_);
lean_inc_ref(v_f_4539_);
lean_inc(v___y_4554_);
lean_inc_ref(v___y_4553_);
lean_inc(v___y_4552_);
lean_inc_ref(v___y_4551_);
lean_inc(v___y_4550_);
lean_inc_ref(v___y_4549_);
lean_inc(v___y_4548_);
lean_inc_ref(v___y_4547_);
lean_inc(v___y_4546_);
lean_inc(v___y_4545_);
lean_inc(v___y_4544_);
lean_inc(v_v_4561_);
lean_inc(v_k_4560_);
v___x_4562_ = lean_apply_15(v_f_4539_, v_acc_4543_, v_k_4560_, v_v_4561_, v___y_4544_, v___y_4545_, v___y_4546_, v___y_4547_, v___y_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_, lean_box(0));
if (lean_ptr_tag(v___x_4562_) == 0)
{
lean_object* v_a_4563_; 
v_a_4563_ = lean_ctor_get(v___x_4562_, 0);
lean_inc(v_a_4563_);
if (lean_obj_tag(v_a_4563_) == 0)
{
lean_dec_ref_known(v_a_4563_, 1);
lean_dec(v_i_4542_);
lean_dec_ref(v_f_4539_);
return v___x_4562_;
}
else
{
lean_object* v_a_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; 
lean_dec_ref_known(v___x_4562_, 1);
v_a_4564_ = lean_ctor_get(v_a_4563_, 0);
lean_inc(v_a_4564_);
lean_dec_ref_known(v_a_4563_, 1);
v___x_4565_ = lean_unsigned_to_nat(1u);
v___x_4566_ = lean_nat_add(v_i_4542_, v___x_4565_);
lean_dec(v_i_4542_);
v_i_4542_ = v___x_4566_;
v_acc_4543_ = v_a_4564_;
goto _start;
}
}
else
{
lean_dec(v_i_4542_);
lean_dec_ref(v_f_4539_);
return v___x_4562_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object** _args){
lean_object* v_f_4568_ = _args[0];
lean_object* v_keys_4569_ = _args[1];
lean_object* v_vals_4570_ = _args[2];
lean_object* v_i_4571_ = _args[3];
lean_object* v_acc_4572_ = _args[4];
lean_object* v___y_4573_ = _args[5];
lean_object* v___y_4574_ = _args[6];
lean_object* v___y_4575_ = _args[7];
lean_object* v___y_4576_ = _args[8];
lean_object* v___y_4577_ = _args[9];
lean_object* v___y_4578_ = _args[10];
lean_object* v___y_4579_ = _args[11];
lean_object* v___y_4580_ = _args[12];
lean_object* v___y_4581_ = _args[13];
lean_object* v___y_4582_ = _args[14];
lean_object* v___y_4583_ = _args[15];
lean_object* v___y_4584_ = _args[16];
_start:
{
lean_object* v_res_4585_; 
v_res_4585_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4568_, v_keys_4569_, v_vals_4570_, v_i_4571_, v_acc_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_, v___y_4578_, v___y_4579_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_);
lean_dec(v___y_4583_);
lean_dec_ref(v___y_4582_);
lean_dec(v___y_4581_);
lean_dec_ref(v___y_4580_);
lean_dec(v___y_4579_);
lean_dec_ref(v___y_4578_);
lean_dec(v___y_4577_);
lean_dec_ref(v___y_4576_);
lean_dec(v___y_4575_);
lean_dec(v___y_4574_);
lean_dec(v___y_4573_);
lean_dec_ref(v_vals_4570_);
lean_dec_ref(v_keys_4569_);
return v_res_4585_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(lean_object* v_f_4586_, lean_object* v_as_4587_, size_t v_i_4588_, size_t v_stop_4589_, lean_object* v_b_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_, lean_object* v___y_4597_, lean_object* v___y_4598_, lean_object* v___y_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_){
_start:
{
lean_object* v_a_4604_; lean_object* v___y_4609_; uint8_t v___x_4612_; 
v___x_4612_ = lean_usize_dec_eq(v_i_4588_, v_stop_4589_);
if (v___x_4612_ == 0)
{
lean_object* v___x_4613_; 
v___x_4613_ = lean_array_uget_borrowed(v_as_4587_, v_i_4588_);
switch(lean_obj_tag(v___x_4613_))
{
case 0:
{
lean_object* v_key_4614_; lean_object* v_val_4615_; lean_object* v___x_4616_; 
v_key_4614_ = lean_ctor_get(v___x_4613_, 0);
v_val_4615_ = lean_ctor_get(v___x_4613_, 1);
lean_inc_ref(v_f_4586_);
lean_inc(v___y_4601_);
lean_inc_ref(v___y_4600_);
lean_inc(v___y_4599_);
lean_inc_ref(v___y_4598_);
lean_inc(v___y_4597_);
lean_inc_ref(v___y_4596_);
lean_inc(v___y_4595_);
lean_inc_ref(v___y_4594_);
lean_inc(v___y_4593_);
lean_inc(v___y_4592_);
lean_inc(v___y_4591_);
lean_inc(v_val_4615_);
lean_inc(v_key_4614_);
v___x_4616_ = lean_apply_15(v_f_4586_, v_b_4590_, v_key_4614_, v_val_4615_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_, v___y_4599_, v___y_4600_, v___y_4601_, lean_box(0));
v___y_4609_ = v___x_4616_;
goto v___jp_4608_;
}
case 1:
{
lean_object* v_node_4617_; lean_object* v___x_4618_; 
v_node_4617_ = lean_ctor_get(v___x_4613_, 0);
lean_inc(v_node_4617_);
lean_inc_ref(v_f_4586_);
v___x_4618_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4586_, v_node_4617_, v_b_4590_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_, v___y_4599_, v___y_4600_, v___y_4601_);
v___y_4609_ = v___x_4618_;
goto v___jp_4608_;
}
case 2:
{
v_a_4604_ = v_b_4590_;
goto v___jp_4603_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4619_; lean_object* v___x_4620_; 
lean_dec_ref(v_f_4586_);
v___x_4619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4619_, 0, v_b_4590_);
v___x_4620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4620_, 0, v___x_4619_);
return v___x_4620_;
}
v___jp_4603_:
{
size_t v___x_4605_; size_t v___x_4606_; 
v___x_4605_ = ((size_t)1ULL);
v___x_4606_ = lean_usize_add(v_i_4588_, v___x_4605_);
v_i_4588_ = v___x_4606_;
v_b_4590_ = v_a_4604_;
goto _start;
}
v___jp_4608_:
{
if (lean_ptr_tag(v___y_4609_) == 0)
{
lean_object* v_a_4610_; 
v_a_4610_ = lean_ctor_get(v___y_4609_, 0);
if (lean_obj_tag(v_a_4610_) == 0)
{
lean_dec_ref(v_f_4586_);
return v___y_4609_;
}
else
{
lean_object* v_a_4611_; 
lean_inc_ref(v_a_4610_);
lean_dec_ref_known(v___y_4609_, 1);
v_a_4611_ = lean_ctor_get(v_a_4610_, 0);
lean_inc(v_a_4611_);
lean_dec_ref_known(v_a_4610_, 1);
v_a_4604_ = v_a_4611_;
goto v___jp_4603_;
}
}
else
{
lean_dec_ref(v_f_4586_);
return v___y_4609_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(lean_object* v_f_4621_, lean_object* v_x_4622_, lean_object* v_x_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_, lean_object* v___y_4628_, lean_object* v___y_4629_, lean_object* v___y_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_){
_start:
{
if (lean_ptr_tag(v_x_4622_) == 0)
{
lean_object* v_es_4636_; lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4650_; 
v_es_4636_ = lean_ctor_get(v_x_4622_, 0);
v_isSharedCheck_4650_ = !lean_is_exclusive(v_x_4622_);
if (v_isSharedCheck_4650_ == 0)
{
v___x_4638_ = v_x_4622_;
v_isShared_4639_ = v_isSharedCheck_4650_;
goto v_resetjp_4637_;
}
else
{
lean_inc(v_es_4636_);
lean_dec(v_x_4622_);
v___x_4638_ = lean_box(0);
v_isShared_4639_ = v_isSharedCheck_4650_;
goto v_resetjp_4637_;
}
v_resetjp_4637_:
{
lean_object* v___x_4640_; lean_object* v___x_4641_; uint8_t v___x_4642_; 
v___x_4640_ = lean_unsigned_to_nat(0u);
v___x_4641_ = lean_array_get_size(v_es_4636_);
v___x_4642_ = lean_nat_dec_lt(v___x_4640_, v___x_4641_);
if (v___x_4642_ == 0)
{
lean_object* v___x_4644_; 
lean_dec_ref(v_es_4636_);
lean_dec_ref(v_f_4621_);
if (v_isShared_4639_ == 0)
{
lean_ctor_set_tag(v___x_4638_, 1);
lean_ctor_set(v___x_4638_, 0, v_x_4623_);
v___x_4644_ = v___x_4638_;
goto v_reusejp_4643_;
}
else
{
lean_object* v_reuseFailAlloc_4646_; 
v_reuseFailAlloc_4646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4646_, 0, v_x_4623_);
v___x_4644_ = v_reuseFailAlloc_4646_;
goto v_reusejp_4643_;
}
v_reusejp_4643_:
{
lean_object* v___x_4645_; 
v___x_4645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4645_, 0, v___x_4644_);
return v___x_4645_;
}
}
else
{
size_t v___x_4647_; size_t v___x_4648_; lean_object* v___x_4649_; 
lean_del_object(v___x_4638_);
v___x_4647_ = ((size_t)0ULL);
v___x_4648_ = lean_usize_of_nat(v___x_4641_);
v___x_4649_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4621_, v_es_4636_, v___x_4647_, v___x_4648_, v_x_4623_, v___y_4624_, v___y_4625_, v___y_4626_, v___y_4627_, v___y_4628_, v___y_4629_, v___y_4630_, v___y_4631_, v___y_4632_, v___y_4633_, v___y_4634_);
lean_dec_ref(v_es_4636_);
return v___x_4649_;
}
}
}
else
{
lean_object* v_ks_4651_; lean_object* v_vs_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; 
v_ks_4651_ = lean_ctor_get(v_x_4622_, 0);
lean_inc_ref(v_ks_4651_);
v_vs_4652_ = lean_ctor_get(v_x_4622_, 1);
lean_inc_ref(v_vs_4652_);
lean_dec_ref_known(v_x_4622_, 2);
v___x_4653_ = lean_unsigned_to_nat(0u);
v___x_4654_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4621_, v_ks_4651_, v_vs_4652_, v___x_4653_, v_x_4623_, v___y_4624_, v___y_4625_, v___y_4626_, v___y_4627_, v___y_4628_, v___y_4629_, v___y_4630_, v___y_4631_, v___y_4632_, v___y_4633_, v___y_4634_);
lean_dec_ref(v_vs_4652_);
lean_dec_ref(v_ks_4651_);
return v___x_4654_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_f_4655_, lean_object* v_x_4656_, lean_object* v_x_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_, lean_object* v___y_4664_, lean_object* v___y_4665_, lean_object* v___y_4666_, lean_object* v___y_4667_, lean_object* v___y_4668_, lean_object* v___y_4669_){
_start:
{
lean_object* v_res_4670_; 
v_res_4670_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4655_, v_x_4656_, v_x_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_, v___y_4663_, v___y_4664_, v___y_4665_, v___y_4666_, v___y_4667_, v___y_4668_);
lean_dec(v___y_4668_);
lean_dec_ref(v___y_4667_);
lean_dec(v___y_4666_);
lean_dec_ref(v___y_4665_);
lean_dec(v___y_4664_);
lean_dec_ref(v___y_4663_);
lean_dec(v___y_4662_);
lean_dec_ref(v___y_4661_);
lean_dec(v___y_4660_);
lean_dec(v___y_4659_);
lean_dec(v___y_4658_);
return v_res_4670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object** _args){
lean_object* v_f_4671_ = _args[0];
lean_object* v_as_4672_ = _args[1];
lean_object* v_i_4673_ = _args[2];
lean_object* v_stop_4674_ = _args[3];
lean_object* v_b_4675_ = _args[4];
lean_object* v___y_4676_ = _args[5];
lean_object* v___y_4677_ = _args[6];
lean_object* v___y_4678_ = _args[7];
lean_object* v___y_4679_ = _args[8];
lean_object* v___y_4680_ = _args[9];
lean_object* v___y_4681_ = _args[10];
lean_object* v___y_4682_ = _args[11];
lean_object* v___y_4683_ = _args[12];
lean_object* v___y_4684_ = _args[13];
lean_object* v___y_4685_ = _args[14];
lean_object* v___y_4686_ = _args[15];
lean_object* v___y_4687_ = _args[16];
_start:
{
size_t v_i_boxed_4688_; size_t v_stop_boxed_4689_; lean_object* v_res_4690_; 
v_i_boxed_4688_ = lean_unbox_usize(v_i_4673_);
lean_dec(v_i_4673_);
v_stop_boxed_4689_ = lean_unbox_usize(v_stop_4674_);
lean_dec(v_stop_4674_);
v_res_4690_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4671_, v_as_4672_, v_i_boxed_4688_, v_stop_boxed_4689_, v_b_4675_, v___y_4676_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_);
lean_dec(v___y_4686_);
lean_dec_ref(v___y_4685_);
lean_dec(v___y_4684_);
lean_dec_ref(v___y_4683_);
lean_dec(v___y_4682_);
lean_dec_ref(v___y_4681_);
lean_dec(v___y_4680_);
lean_dec_ref(v___y_4679_);
lean_dec(v___y_4678_);
lean_dec(v___y_4677_);
lean_dec(v___y_4676_);
lean_dec_ref(v_as_4672_);
return v_res_4690_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(lean_object* v_f_4691_, lean_object* v_s_4692_, lean_object* v_a_4693_, lean_object* v_b_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_, lean_object* v___y_4697_, lean_object* v___y_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_){
_start:
{
lean_object* v___x_4707_; lean_object* v___x_4708_; 
v___x_4707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4707_, 0, v_a_4693_);
lean_ctor_set(v___x_4707_, 1, v_b_4694_);
lean_inc(v___y_4705_);
lean_inc_ref(v___y_4704_);
lean_inc(v___y_4703_);
lean_inc_ref(v___y_4702_);
lean_inc(v___y_4701_);
lean_inc_ref(v___y_4700_);
lean_inc(v___y_4699_);
lean_inc_ref(v___y_4698_);
lean_inc(v___y_4697_);
lean_inc(v___y_4696_);
lean_inc(v___y_4695_);
v___x_4708_ = lean_apply_14(v_f_4691_, v___x_4707_, v_s_4692_, v___y_4695_, v___y_4696_, v___y_4697_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, lean_box(0));
if (lean_ptr_tag(v___x_4708_) == 0)
{
lean_object* v_a_4709_; lean_object* v___x_4711_; uint8_t v_isShared_4712_; uint8_t v_isSharedCheck_4735_; 
v_a_4709_ = lean_ctor_get(v___x_4708_, 0);
v_isSharedCheck_4735_ = !lean_is_exclusive(v___x_4708_);
if (v_isSharedCheck_4735_ == 0)
{
v___x_4711_ = v___x_4708_;
v_isShared_4712_ = v_isSharedCheck_4735_;
goto v_resetjp_4710_;
}
else
{
lean_inc(v_a_4709_);
lean_dec(v___x_4708_);
v___x_4711_ = lean_box(0);
v_isShared_4712_ = v_isSharedCheck_4735_;
goto v_resetjp_4710_;
}
v_resetjp_4710_:
{
if (lean_obj_tag(v_a_4709_) == 0)
{
lean_object* v_a_4713_; lean_object* v___x_4715_; uint8_t v_isShared_4716_; uint8_t v_isSharedCheck_4723_; 
v_a_4713_ = lean_ctor_get(v_a_4709_, 0);
v_isSharedCheck_4723_ = !lean_is_exclusive(v_a_4709_);
if (v_isSharedCheck_4723_ == 0)
{
v___x_4715_ = v_a_4709_;
v_isShared_4716_ = v_isSharedCheck_4723_;
goto v_resetjp_4714_;
}
else
{
lean_inc(v_a_4713_);
lean_dec(v_a_4709_);
v___x_4715_ = lean_box(0);
v_isShared_4716_ = v_isSharedCheck_4723_;
goto v_resetjp_4714_;
}
v_resetjp_4714_:
{
lean_object* v___x_4718_; 
if (v_isShared_4716_ == 0)
{
v___x_4718_ = v___x_4715_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v_a_4713_);
v___x_4718_ = v_reuseFailAlloc_4722_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
lean_object* v___x_4720_; 
if (v_isShared_4712_ == 0)
{
lean_ctor_set(v___x_4711_, 0, v___x_4718_);
v___x_4720_ = v___x_4711_;
goto v_reusejp_4719_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4718_);
v___x_4720_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4719_;
}
v_reusejp_4719_:
{
return v___x_4720_;
}
}
}
}
else
{
lean_object* v_a_4724_; lean_object* v___x_4726_; uint8_t v_isShared_4727_; uint8_t v_isSharedCheck_4734_; 
v_a_4724_ = lean_ctor_get(v_a_4709_, 0);
v_isSharedCheck_4734_ = !lean_is_exclusive(v_a_4709_);
if (v_isSharedCheck_4734_ == 0)
{
v___x_4726_ = v_a_4709_;
v_isShared_4727_ = v_isSharedCheck_4734_;
goto v_resetjp_4725_;
}
else
{
lean_inc(v_a_4724_);
lean_dec(v_a_4709_);
v___x_4726_ = lean_box(0);
v_isShared_4727_ = v_isSharedCheck_4734_;
goto v_resetjp_4725_;
}
v_resetjp_4725_:
{
lean_object* v___x_4729_; 
if (v_isShared_4727_ == 0)
{
v___x_4729_ = v___x_4726_;
goto v_reusejp_4728_;
}
else
{
lean_object* v_reuseFailAlloc_4733_; 
v_reuseFailAlloc_4733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4733_, 0, v_a_4724_);
v___x_4729_ = v_reuseFailAlloc_4733_;
goto v_reusejp_4728_;
}
v_reusejp_4728_:
{
lean_object* v___x_4731_; 
if (v_isShared_4712_ == 0)
{
lean_ctor_set(v___x_4711_, 0, v___x_4729_);
v___x_4731_ = v___x_4711_;
goto v_reusejp_4730_;
}
else
{
lean_object* v_reuseFailAlloc_4732_; 
v_reuseFailAlloc_4732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4732_, 0, v___x_4729_);
v___x_4731_ = v_reuseFailAlloc_4732_;
goto v_reusejp_4730_;
}
v_reusejp_4730_:
{
return v___x_4731_;
}
}
}
}
}
}
else
{
lean_object* v_a_4736_; lean_object* v___x_4738_; uint8_t v_isShared_4739_; uint8_t v_isSharedCheck_4743_; 
v_a_4736_ = lean_ctor_get(v___x_4708_, 0);
v_isSharedCheck_4743_ = !lean_is_exclusive(v___x_4708_);
if (v_isSharedCheck_4743_ == 0)
{
v___x_4738_ = v___x_4708_;
v_isShared_4739_ = v_isSharedCheck_4743_;
goto v_resetjp_4737_;
}
else
{
lean_inc(v_a_4736_);
lean_dec(v___x_4708_);
v___x_4738_ = lean_box(0);
v_isShared_4739_ = v_isSharedCheck_4743_;
goto v_resetjp_4737_;
}
v_resetjp_4737_:
{
lean_object* v___x_4741_; 
if (v_isShared_4739_ == 0)
{
v___x_4741_ = v___x_4738_;
goto v_reusejp_4740_;
}
else
{
lean_object* v_reuseFailAlloc_4742_; 
v_reuseFailAlloc_4742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4742_, 0, v_a_4736_);
v___x_4741_ = v_reuseFailAlloc_4742_;
goto v_reusejp_4740_;
}
v_reusejp_4740_:
{
return v___x_4741_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed(lean_object* v_f_4744_, lean_object* v_s_4745_, lean_object* v_a_4746_, lean_object* v_b_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_){
_start:
{
lean_object* v_res_4760_; 
v_res_4760_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(v_f_4744_, v_s_4745_, v_a_4746_, v_b_4747_, v___y_4748_, v___y_4749_, v___y_4750_, v___y_4751_, v___y_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_, v___y_4757_, v___y_4758_);
lean_dec(v___y_4758_);
lean_dec_ref(v___y_4757_);
lean_dec(v___y_4756_);
lean_dec_ref(v___y_4755_);
lean_dec(v___y_4754_);
lean_dec_ref(v___y_4753_);
lean_dec(v___y_4752_);
lean_dec_ref(v___y_4751_);
lean_dec(v___y_4750_);
lean_dec(v___y_4749_);
lean_dec(v___y_4748_);
return v_res_4760_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(lean_object* v_map_4761_, lean_object* v_init_4762_, lean_object* v_f_4763_, lean_object* v___y_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_){
_start:
{
lean_object* v___f_4776_; lean_object* v___x_4777_; 
v___f_4776_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed), 16, 1);
lean_closure_set(v___f_4776_, 0, v_f_4763_);
lean_inc_ref(v_map_4761_);
v___x_4777_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v___f_4776_, v_map_4761_, v_init_4762_, v___y_4764_, v___y_4765_, v___y_4766_, v___y_4767_, v___y_4768_, v___y_4769_, v___y_4770_, v___y_4771_, v___y_4772_, v___y_4773_, v___y_4774_);
if (lean_ptr_tag(v___x_4777_) == 0)
{
lean_object* v_a_4778_; lean_object* v___x_4780_; uint8_t v_isShared_4781_; uint8_t v_isSharedCheck_4786_; 
v_a_4778_ = lean_ctor_get(v___x_4777_, 0);
v_isSharedCheck_4786_ = !lean_is_exclusive(v___x_4777_);
if (v_isSharedCheck_4786_ == 0)
{
v___x_4780_ = v___x_4777_;
v_isShared_4781_ = v_isSharedCheck_4786_;
goto v_resetjp_4779_;
}
else
{
lean_inc(v_a_4778_);
lean_dec(v___x_4777_);
v___x_4780_ = lean_box(0);
v_isShared_4781_ = v_isSharedCheck_4786_;
goto v_resetjp_4779_;
}
v_resetjp_4779_:
{
lean_object* v_a_4782_; lean_object* v___x_4784_; 
v_a_4782_ = lean_ctor_get(v_a_4778_, 0);
lean_inc(v_a_4782_);
lean_dec(v_a_4778_);
if (v_isShared_4781_ == 0)
{
lean_ctor_set(v___x_4780_, 0, v_a_4782_);
v___x_4784_ = v___x_4780_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4785_; 
v_reuseFailAlloc_4785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4785_, 0, v_a_4782_);
v___x_4784_ = v_reuseFailAlloc_4785_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
return v___x_4784_;
}
}
}
else
{
lean_object* v_a_4787_; lean_object* v___x_4789_; uint8_t v_isShared_4790_; uint8_t v_isSharedCheck_4794_; 
v_a_4787_ = lean_ctor_get(v___x_4777_, 0);
v_isSharedCheck_4794_ = !lean_is_exclusive(v___x_4777_);
if (v_isSharedCheck_4794_ == 0)
{
v___x_4789_ = v___x_4777_;
v_isShared_4790_ = v_isSharedCheck_4794_;
goto v_resetjp_4788_;
}
else
{
lean_inc(v_a_4787_);
lean_dec(v___x_4777_);
v___x_4789_ = lean_box(0);
v_isShared_4790_ = v_isSharedCheck_4794_;
goto v_resetjp_4788_;
}
v_resetjp_4788_:
{
lean_object* v___x_4792_; 
if (v_isShared_4790_ == 0)
{
v___x_4792_ = v___x_4789_;
goto v_reusejp_4791_;
}
else
{
lean_object* v_reuseFailAlloc_4793_; 
v_reuseFailAlloc_4793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4793_, 0, v_a_4787_);
v___x_4792_ = v_reuseFailAlloc_4793_;
goto v_reusejp_4791_;
}
v_reusejp_4791_:
{
return v___x_4792_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___boxed(lean_object* v_map_4795_, lean_object* v_init_4796_, lean_object* v_f_4797_, lean_object* v___y_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_){
_start:
{
lean_object* v_res_4810_; 
v_res_4810_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4795_, v_init_4796_, v_f_4797_, v___y_4798_, v___y_4799_, v___y_4800_, v___y_4801_, v___y_4802_, v___y_4803_, v___y_4804_, v___y_4805_, v___y_4806_, v___y_4807_, v___y_4808_);
lean_dec(v___y_4808_);
lean_dec_ref(v___y_4807_);
lean_dec(v___y_4806_);
lean_dec_ref(v___y_4805_);
lean_dec(v___y_4804_);
lean_dec_ref(v___y_4803_);
lean_dec(v___y_4802_);
lean_dec_ref(v___y_4801_);
lean_dec(v___y_4800_);
lean_dec(v___y_4799_);
lean_dec(v___y_4798_);
lean_dec_ref(v_map_4795_);
return v_res_4810_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1(void){
_start:
{
lean_object* v___x_4813_; 
v___x_4813_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_4813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(lean_object* v_u_4814_, lean_object* v_v_4815_, lean_object* v_k_4816_, lean_object* v_a_4817_, lean_object* v_a_4818_, lean_object* v_a_4819_, lean_object* v_a_4820_, lean_object* v_a_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_, lean_object* v_a_4827_){
_start:
{
lean_object* v___y_4830_; lean_object* v_ss_4831_; lean_object* v___y_4832_; lean_object* v___y_4833_; lean_object* v___y_4834_; lean_object* v___y_4835_; lean_object* v___y_4836_; lean_object* v___y_4837_; lean_object* v___y_4838_; lean_object* v___y_4839_; lean_object* v___y_4840_; lean_object* v___y_4841_; lean_object* v___y_4842_; lean_object* v___f_4857_; lean_object* v___f_4858_; lean_object* v___x_4859_; 
lean_inc(v_v_4815_);
lean_inc_ref_n(v_k_4816_, 2);
v___f_4857_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed), 16, 2);
lean_closure_set(v___f_4857_, 0, v_k_4816_);
lean_closure_set(v___f_4857_, 1, v_v_4815_);
lean_inc(v_u_4814_);
v___f_4858_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed), 16, 2);
lean_closure_set(v___f_4858_, 0, v_k_4816_);
lean_closure_set(v___f_4858_, 1, v_u_4814_);
v___x_4859_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4817_, v_a_4818_, v_a_4826_);
if (lean_ptr_tag(v___x_4859_) == 0)
{
lean_object* v_a_4860_; lean_object* v_zero_x3f_4861_; lean_object* v___x_4862_; lean_object* v___y_4864_; lean_object* v___y_4865_; lean_object* v___y_4866_; lean_object* v___y_4867_; lean_object* v___y_4868_; lean_object* v___y_4869_; lean_object* v___y_4870_; lean_object* v___y_4871_; lean_object* v___y_4872_; lean_object* v___y_4873_; lean_object* v___y_4874_; lean_object* v___y_4875_; lean_object* v___y_4876_; lean_object* v_ts_4888_; lean_object* v___y_4889_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4892_; lean_object* v___y_4893_; lean_object* v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4896_; lean_object* v___y_4897_; lean_object* v___y_4898_; lean_object* v___y_4899_; lean_object* v___x_4918_; uint8_t v___x_4919_; 
v_a_4860_ = lean_ctor_get(v___x_4859_, 0);
lean_inc(v_a_4860_);
lean_dec_ref_known(v___x_4859_, 1);
v_zero_x3f_4861_ = lean_ctor_get(v_a_4860_, 6);
lean_inc(v_zero_x3f_4861_);
lean_dec(v_a_4860_);
v___x_4862_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0));
lean_inc(v_v_4815_);
v___x_4918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4918_, 0, v_v_4815_);
v___x_4919_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4861_, v___x_4918_);
lean_dec_ref_known(v___x_4918_, 1);
if (v___x_4919_ == 0)
{
lean_object* v___x_4920_; lean_object* v___x_4921_; 
v___x_4920_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
v___x_4921_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4817_, v_a_4818_, v_a_4826_);
if (lean_ptr_tag(v___x_4921_) == 0)
{
lean_object* v_a_4922_; lean_object* v___y_4924_; lean_object* v_targets_4935_; lean_object* v_size_4936_; uint8_t v___x_4937_; 
v_a_4922_ = lean_ctor_get(v___x_4921_, 0);
lean_inc(v_a_4922_);
lean_dec_ref_known(v___x_4921_, 1);
v_targets_4935_ = lean_ctor_get(v_a_4922_, 9);
lean_inc_ref(v_targets_4935_);
lean_dec(v_a_4922_);
v_size_4936_ = lean_ctor_get(v_targets_4935_, 2);
v___x_4937_ = lean_nat_dec_lt(v_v_4815_, v_size_4936_);
if (v___x_4937_ == 0)
{
lean_object* v___x_4938_; 
lean_dec_ref(v_targets_4935_);
v___x_4938_ = l_outOfBounds___redArg(v___x_4920_);
v___y_4924_ = v___x_4938_;
goto v___jp_4923_;
}
else
{
lean_object* v___x_4939_; 
v___x_4939_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4920_, v_targets_4935_, v_v_4815_);
lean_dec_ref(v_targets_4935_);
v___y_4924_ = v___x_4939_;
goto v___jp_4923_;
}
v___jp_4923_:
{
lean_object* v___x_4925_; 
v___x_4925_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4924_, v___x_4862_, v___f_4858_, v_a_4817_, v_a_4818_, v_a_4819_, v_a_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_);
lean_dec_ref(v___y_4924_);
if (lean_ptr_tag(v___x_4925_) == 0)
{
lean_object* v_a_4926_; 
v_a_4926_ = lean_ctor_get(v___x_4925_, 0);
lean_inc(v_a_4926_);
lean_dec_ref_known(v___x_4925_, 1);
v_ts_4888_ = v_a_4926_;
v___y_4889_ = v_a_4817_;
v___y_4890_ = v_a_4818_;
v___y_4891_ = v_a_4819_;
v___y_4892_ = v_a_4820_;
v___y_4893_ = v_a_4821_;
v___y_4894_ = v_a_4822_;
v___y_4895_ = v_a_4823_;
v___y_4896_ = v_a_4824_;
v___y_4897_ = v_a_4825_;
v___y_4898_ = v_a_4826_;
v___y_4899_ = v_a_4827_;
goto v___jp_4887_;
}
else
{
lean_object* v_a_4927_; lean_object* v___x_4929_; uint8_t v_isShared_4930_; uint8_t v_isSharedCheck_4934_; 
lean_dec(v_zero_x3f_4861_);
lean_dec_ref(v___f_4857_);
lean_dec_ref(v_k_4816_);
lean_dec(v_v_4815_);
lean_dec(v_u_4814_);
v_a_4927_ = lean_ctor_get(v___x_4925_, 0);
v_isSharedCheck_4934_ = !lean_is_exclusive(v___x_4925_);
if (v_isSharedCheck_4934_ == 0)
{
v___x_4929_ = v___x_4925_;
v_isShared_4930_ = v_isSharedCheck_4934_;
goto v_resetjp_4928_;
}
else
{
lean_inc(v_a_4927_);
lean_dec(v___x_4925_);
v___x_4929_ = lean_box(0);
v_isShared_4930_ = v_isSharedCheck_4934_;
goto v_resetjp_4928_;
}
v_resetjp_4928_:
{
lean_object* v___x_4932_; 
if (v_isShared_4930_ == 0)
{
v___x_4932_ = v___x_4929_;
goto v_reusejp_4931_;
}
else
{
lean_object* v_reuseFailAlloc_4933_; 
v_reuseFailAlloc_4933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4933_, 0, v_a_4927_);
v___x_4932_ = v_reuseFailAlloc_4933_;
goto v_reusejp_4931_;
}
v_reusejp_4931_:
{
return v___x_4932_;
}
}
}
}
}
else
{
lean_object* v_a_4940_; lean_object* v___x_4942_; uint8_t v_isShared_4943_; uint8_t v_isSharedCheck_4947_; 
lean_dec(v_zero_x3f_4861_);
lean_dec_ref(v___f_4858_);
lean_dec_ref(v___f_4857_);
lean_dec_ref(v_k_4816_);
lean_dec(v_v_4815_);
lean_dec(v_u_4814_);
v_a_4940_ = lean_ctor_get(v___x_4921_, 0);
v_isSharedCheck_4947_ = !lean_is_exclusive(v___x_4921_);
if (v_isSharedCheck_4947_ == 0)
{
v___x_4942_ = v___x_4921_;
v_isShared_4943_ = v_isSharedCheck_4947_;
goto v_resetjp_4941_;
}
else
{
lean_inc(v_a_4940_);
lean_dec(v___x_4921_);
v___x_4942_ = lean_box(0);
v_isShared_4943_ = v_isSharedCheck_4947_;
goto v_resetjp_4941_;
}
v_resetjp_4941_:
{
lean_object* v___x_4945_; 
if (v_isShared_4943_ == 0)
{
v___x_4945_ = v___x_4942_;
goto v_reusejp_4944_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v_a_4940_);
v___x_4945_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4944_;
}
v_reusejp_4944_:
{
return v___x_4945_;
}
}
}
}
else
{
lean_dec_ref(v___f_4858_);
v_ts_4888_ = v___x_4862_;
v___y_4889_ = v_a_4817_;
v___y_4890_ = v_a_4818_;
v___y_4891_ = v_a_4819_;
v___y_4892_ = v_a_4820_;
v___y_4893_ = v_a_4821_;
v___y_4894_ = v_a_4822_;
v___y_4895_ = v_a_4823_;
v___y_4896_ = v_a_4824_;
v___y_4897_ = v_a_4825_;
v___y_4898_ = v_a_4826_;
v___y_4899_ = v_a_4827_;
goto v___jp_4887_;
}
v___jp_4863_:
{
lean_object* v___x_4877_; 
v___x_4877_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4876_, v___x_4862_, v___f_4857_, v___y_4869_, v___y_4874_, v___y_4872_, v___y_4873_, v___y_4868_, v___y_4875_, v___y_4864_, v___y_4866_, v___y_4870_, v___y_4865_, v___y_4867_);
lean_dec_ref(v___y_4876_);
if (lean_ptr_tag(v___x_4877_) == 0)
{
lean_object* v_a_4878_; 
v_a_4878_ = lean_ctor_get(v___x_4877_, 0);
lean_inc(v_a_4878_);
lean_dec_ref_known(v___x_4877_, 1);
v___y_4830_ = v___y_4871_;
v_ss_4831_ = v_a_4878_;
v___y_4832_ = v___y_4869_;
v___y_4833_ = v___y_4874_;
v___y_4834_ = v___y_4872_;
v___y_4835_ = v___y_4873_;
v___y_4836_ = v___y_4868_;
v___y_4837_ = v___y_4875_;
v___y_4838_ = v___y_4864_;
v___y_4839_ = v___y_4866_;
v___y_4840_ = v___y_4870_;
v___y_4841_ = v___y_4865_;
v___y_4842_ = v___y_4867_;
goto v___jp_4829_;
}
else
{
lean_object* v_a_4879_; lean_object* v___x_4881_; uint8_t v_isShared_4882_; uint8_t v_isSharedCheck_4886_; 
lean_dec_ref(v___y_4871_);
lean_dec_ref(v_k_4816_);
lean_dec(v_v_4815_);
lean_dec(v_u_4814_);
v_a_4879_ = lean_ctor_get(v___x_4877_, 0);
v_isSharedCheck_4886_ = !lean_is_exclusive(v___x_4877_);
if (v_isSharedCheck_4886_ == 0)
{
v___x_4881_ = v___x_4877_;
v_isShared_4882_ = v_isSharedCheck_4886_;
goto v_resetjp_4880_;
}
else
{
lean_inc(v_a_4879_);
lean_dec(v___x_4877_);
v___x_4881_ = lean_box(0);
v_isShared_4882_ = v_isSharedCheck_4886_;
goto v_resetjp_4880_;
}
v_resetjp_4880_:
{
lean_object* v___x_4884_; 
if (v_isShared_4882_ == 0)
{
v___x_4884_ = v___x_4881_;
goto v_reusejp_4883_;
}
else
{
lean_object* v_reuseFailAlloc_4885_; 
v_reuseFailAlloc_4885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4885_, 0, v_a_4879_);
v___x_4884_ = v_reuseFailAlloc_4885_;
goto v_reusejp_4883_;
}
v_reusejp_4883_:
{
return v___x_4884_;
}
}
}
}
v___jp_4887_:
{
lean_object* v___x_4900_; uint8_t v___x_4901_; 
lean_inc(v_u_4814_);
v___x_4900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4900_, 0, v_u_4814_);
v___x_4901_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4861_, v___x_4900_);
lean_dec_ref_known(v___x_4900_, 1);
lean_dec(v_zero_x3f_4861_);
if (v___x_4901_ == 0)
{
lean_object* v___x_4902_; lean_object* v___x_4903_; 
v___x_4902_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
v___x_4903_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v___y_4889_, v___y_4890_, v___y_4898_);
if (lean_ptr_tag(v___x_4903_) == 0)
{
lean_object* v_a_4904_; lean_object* v_sources_4905_; lean_object* v_size_4906_; uint8_t v___x_4907_; 
v_a_4904_ = lean_ctor_get(v___x_4903_, 0);
lean_inc(v_a_4904_);
lean_dec_ref_known(v___x_4903_, 1);
v_sources_4905_ = lean_ctor_get(v_a_4904_, 8);
lean_inc_ref(v_sources_4905_);
lean_dec(v_a_4904_);
v_size_4906_ = lean_ctor_get(v_sources_4905_, 2);
v___x_4907_ = lean_nat_dec_lt(v_u_4814_, v_size_4906_);
if (v___x_4907_ == 0)
{
lean_object* v___x_4908_; 
lean_dec_ref(v_sources_4905_);
v___x_4908_ = l_outOfBounds___redArg(v___x_4902_);
v___y_4864_ = v___y_4895_;
v___y_4865_ = v___y_4898_;
v___y_4866_ = v___y_4896_;
v___y_4867_ = v___y_4899_;
v___y_4868_ = v___y_4893_;
v___y_4869_ = v___y_4889_;
v___y_4870_ = v___y_4897_;
v___y_4871_ = v_ts_4888_;
v___y_4872_ = v___y_4891_;
v___y_4873_ = v___y_4892_;
v___y_4874_ = v___y_4890_;
v___y_4875_ = v___y_4894_;
v___y_4876_ = v___x_4908_;
goto v___jp_4863_;
}
else
{
lean_object* v___x_4909_; 
v___x_4909_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4902_, v_sources_4905_, v_u_4814_);
lean_dec_ref(v_sources_4905_);
v___y_4864_ = v___y_4895_;
v___y_4865_ = v___y_4898_;
v___y_4866_ = v___y_4896_;
v___y_4867_ = v___y_4899_;
v___y_4868_ = v___y_4893_;
v___y_4869_ = v___y_4889_;
v___y_4870_ = v___y_4897_;
v___y_4871_ = v_ts_4888_;
v___y_4872_ = v___y_4891_;
v___y_4873_ = v___y_4892_;
v___y_4874_ = v___y_4890_;
v___y_4875_ = v___y_4894_;
v___y_4876_ = v___x_4909_;
goto v___jp_4863_;
}
}
else
{
lean_object* v_a_4910_; lean_object* v___x_4912_; uint8_t v_isShared_4913_; uint8_t v_isSharedCheck_4917_; 
lean_dec_ref(v_ts_4888_);
lean_dec_ref(v___f_4857_);
lean_dec_ref(v_k_4816_);
lean_dec(v_v_4815_);
lean_dec(v_u_4814_);
v_a_4910_ = lean_ctor_get(v___x_4903_, 0);
v_isSharedCheck_4917_ = !lean_is_exclusive(v___x_4903_);
if (v_isSharedCheck_4917_ == 0)
{
v___x_4912_ = v___x_4903_;
v_isShared_4913_ = v_isSharedCheck_4917_;
goto v_resetjp_4911_;
}
else
{
lean_inc(v_a_4910_);
lean_dec(v___x_4903_);
v___x_4912_ = lean_box(0);
v_isShared_4913_ = v_isSharedCheck_4917_;
goto v_resetjp_4911_;
}
v_resetjp_4911_:
{
lean_object* v___x_4915_; 
if (v_isShared_4913_ == 0)
{
v___x_4915_ = v___x_4912_;
goto v_reusejp_4914_;
}
else
{
lean_object* v_reuseFailAlloc_4916_; 
v_reuseFailAlloc_4916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4916_, 0, v_a_4910_);
v___x_4915_ = v_reuseFailAlloc_4916_;
goto v_reusejp_4914_;
}
v_reusejp_4914_:
{
return v___x_4915_;
}
}
}
}
else
{
lean_dec_ref(v___f_4857_);
v___y_4830_ = v_ts_4888_;
v_ss_4831_ = v___x_4862_;
v___y_4832_ = v___y_4889_;
v___y_4833_ = v___y_4890_;
v___y_4834_ = v___y_4891_;
v___y_4835_ = v___y_4892_;
v___y_4836_ = v___y_4893_;
v___y_4837_ = v___y_4894_;
v___y_4838_ = v___y_4895_;
v___y_4839_ = v___y_4896_;
v___y_4840_ = v___y_4897_;
v___y_4841_ = v___y_4898_;
v___y_4842_ = v___y_4899_;
goto v___jp_4829_;
}
}
}
else
{
lean_object* v_a_4948_; lean_object* v___x_4950_; uint8_t v_isShared_4951_; uint8_t v_isSharedCheck_4955_; 
lean_dec_ref(v___f_4858_);
lean_dec_ref(v___f_4857_);
lean_dec_ref(v_k_4816_);
lean_dec(v_v_4815_);
lean_dec(v_u_4814_);
v_a_4948_ = lean_ctor_get(v___x_4859_, 0);
v_isSharedCheck_4955_ = !lean_is_exclusive(v___x_4859_);
if (v_isSharedCheck_4955_ == 0)
{
v___x_4950_ = v___x_4859_;
v_isShared_4951_ = v_isSharedCheck_4955_;
goto v_resetjp_4949_;
}
else
{
lean_inc(v_a_4948_);
lean_dec(v___x_4859_);
v___x_4950_ = lean_box(0);
v_isShared_4951_ = v_isSharedCheck_4955_;
goto v_resetjp_4949_;
}
v_resetjp_4949_:
{
lean_object* v___x_4953_; 
if (v_isShared_4951_ == 0)
{
v___x_4953_ = v___x_4950_;
goto v_reusejp_4952_;
}
else
{
lean_object* v_reuseFailAlloc_4954_; 
v_reuseFailAlloc_4954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4954_, 0, v_a_4948_);
v___x_4953_ = v_reuseFailAlloc_4954_;
goto v_reusejp_4952_;
}
v_reusejp_4952_:
{
return v___x_4953_;
}
}
}
v___jp_4829_:
{
lean_object* v___x_4843_; size_t v_sz_4844_; size_t v___x_4845_; lean_object* v___x_4846_; 
v___x_4843_ = lean_box(0);
v_sz_4844_ = lean_array_size(v___y_4830_);
v___x_4845_ = ((size_t)0ULL);
lean_inc(v_u_4814_);
v___x_4846_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v_k_4816_, v_u_4814_, v_v_4815_, v___y_4830_, v_sz_4844_, v___x_4845_, v___x_4843_, v___y_4832_, v___y_4833_, v___y_4834_, v___y_4835_, v___y_4836_, v___y_4837_, v___y_4838_, v___y_4839_, v___y_4840_, v___y_4841_, v___y_4842_);
if (lean_ptr_tag(v___x_4846_) == 0)
{
size_t v_sz_4847_; lean_object* v___x_4848_; 
lean_dec_ref_known(v___x_4846_, 1);
v_sz_4847_ = lean_array_size(v_ss_4831_);
v___x_4848_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_4816_, v_v_4815_, v_u_4814_, v___y_4830_, v_ss_4831_, v_sz_4847_, v___x_4845_, v___x_4843_, v___y_4832_, v___y_4833_, v___y_4834_, v___y_4835_, v___y_4836_, v___y_4837_, v___y_4838_, v___y_4839_, v___y_4840_, v___y_4841_, v___y_4842_);
lean_dec_ref(v_ss_4831_);
lean_dec_ref(v___y_4830_);
lean_dec(v_u_4814_);
if (lean_ptr_tag(v___x_4848_) == 0)
{
lean_object* v___x_4850_; uint8_t v_isShared_4851_; uint8_t v_isSharedCheck_4855_; 
v_isSharedCheck_4855_ = !lean_is_exclusive(v___x_4848_);
if (v_isSharedCheck_4855_ == 0)
{
lean_object* v_unused_4856_; 
v_unused_4856_ = lean_ctor_get(v___x_4848_, 0);
lean_dec(v_unused_4856_);
v___x_4850_ = v___x_4848_;
v_isShared_4851_ = v_isSharedCheck_4855_;
goto v_resetjp_4849_;
}
else
{
lean_dec(v___x_4848_);
v___x_4850_ = lean_box(0);
v_isShared_4851_ = v_isSharedCheck_4855_;
goto v_resetjp_4849_;
}
v_resetjp_4849_:
{
lean_object* v___x_4853_; 
if (v_isShared_4851_ == 0)
{
lean_ctor_set(v___x_4850_, 0, v___x_4843_);
v___x_4853_ = v___x_4850_;
goto v_reusejp_4852_;
}
else
{
lean_object* v_reuseFailAlloc_4854_; 
v_reuseFailAlloc_4854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4854_, 0, v___x_4843_);
v___x_4853_ = v_reuseFailAlloc_4854_;
goto v_reusejp_4852_;
}
v_reusejp_4852_:
{
return v___x_4853_;
}
}
}
else
{
return v___x_4848_;
}
}
else
{
lean_dec_ref(v_ss_4831_);
lean_dec_ref(v___y_4830_);
lean_dec_ref(v_k_4816_);
lean_dec(v_v_4815_);
lean_dec(v_u_4814_);
return v___x_4846_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___boxed(lean_object* v_u_4956_, lean_object* v_v_4957_, lean_object* v_k_4958_, lean_object* v_a_4959_, lean_object* v_a_4960_, lean_object* v_a_4961_, lean_object* v_a_4962_, lean_object* v_a_4963_, lean_object* v_a_4964_, lean_object* v_a_4965_, lean_object* v_a_4966_, lean_object* v_a_4967_, lean_object* v_a_4968_, lean_object* v_a_4969_, lean_object* v_a_4970_){
_start:
{
lean_object* v_res_4971_; 
v_res_4971_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_4956_, v_v_4957_, v_k_4958_, v_a_4959_, v_a_4960_, v_a_4961_, v_a_4962_, v_a_4963_, v_a_4964_, v_a_4965_, v_a_4966_, v_a_4967_, v_a_4968_, v_a_4969_);
lean_dec(v_a_4969_);
lean_dec_ref(v_a_4968_);
lean_dec(v_a_4967_);
lean_dec_ref(v_a_4966_);
lean_dec(v_a_4965_);
lean_dec_ref(v_a_4964_);
lean_dec(v_a_4963_);
lean_dec_ref(v_a_4962_);
lean_dec(v_a_4961_);
lean_dec(v_a_4960_);
lean_dec(v_a_4959_);
return v_res_4971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(lean_object* v_00_u03c3_4972_, lean_object* v_00_u03b2_4973_, lean_object* v_map_4974_, lean_object* v_init_4975_, lean_object* v_f_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_, lean_object* v___y_4979_, lean_object* v___y_4980_, lean_object* v___y_4981_, lean_object* v___y_4982_, lean_object* v___y_4983_, lean_object* v___y_4984_, lean_object* v___y_4985_, lean_object* v___y_4986_, lean_object* v___y_4987_){
_start:
{
lean_object* v___x_4989_; 
v___x_4989_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4974_, v_init_4975_, v_f_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_, v___y_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_);
return v___x_4989_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_4990_ = _args[0];
lean_object* v_00_u03b2_4991_ = _args[1];
lean_object* v_map_4992_ = _args[2];
lean_object* v_init_4993_ = _args[3];
lean_object* v_f_4994_ = _args[4];
lean_object* v___y_4995_ = _args[5];
lean_object* v___y_4996_ = _args[6];
lean_object* v___y_4997_ = _args[7];
lean_object* v___y_4998_ = _args[8];
lean_object* v___y_4999_ = _args[9];
lean_object* v___y_5000_ = _args[10];
lean_object* v___y_5001_ = _args[11];
lean_object* v___y_5002_ = _args[12];
lean_object* v___y_5003_ = _args[13];
lean_object* v___y_5004_ = _args[14];
lean_object* v___y_5005_ = _args[15];
lean_object* v___y_5006_ = _args[16];
_start:
{
lean_object* v_res_5007_; 
v_res_5007_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(v_00_u03c3_4990_, v_00_u03b2_4991_, v_map_4992_, v_init_4993_, v_f_4994_, v___y_4995_, v___y_4996_, v___y_4997_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_, v___y_5005_);
lean_dec(v___y_5005_);
lean_dec_ref(v___y_5004_);
lean_dec(v___y_5003_);
lean_dec_ref(v___y_5002_);
lean_dec(v___y_5001_);
lean_dec_ref(v___y_5000_);
lean_dec(v___y_4999_);
lean_dec_ref(v___y_4998_);
lean_dec(v___y_4997_);
lean_dec(v___y_4996_);
lean_dec(v___y_4995_);
lean_dec_ref(v_map_4992_);
return v_res_5007_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(lean_object* v_map_5008_, lean_object* v_f_5009_, lean_object* v_init_5010_, lean_object* v___y_5011_, lean_object* v___y_5012_, lean_object* v___y_5013_, lean_object* v___y_5014_, lean_object* v___y_5015_, lean_object* v___y_5016_, lean_object* v___y_5017_, lean_object* v___y_5018_, lean_object* v___y_5019_, lean_object* v___y_5020_, lean_object* v___y_5021_){
_start:
{
lean_object* v___x_5023_; 
v___x_5023_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_5009_, v_map_5008_, v_init_5010_, v___y_5011_, v___y_5012_, v___y_5013_, v___y_5014_, v___y_5015_, v___y_5016_, v___y_5017_, v___y_5018_, v___y_5019_, v___y_5020_, v___y_5021_);
return v___x_5023_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg___boxed(lean_object* v_map_5024_, lean_object* v_f_5025_, lean_object* v_init_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_){
_start:
{
lean_object* v_res_5039_; 
v_res_5039_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(v_map_5024_, v_f_5025_, v_init_5026_, v___y_5027_, v___y_5028_, v___y_5029_, v___y_5030_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_);
lean_dec(v___y_5037_);
lean_dec_ref(v___y_5036_);
lean_dec(v___y_5035_);
lean_dec_ref(v___y_5034_);
lean_dec(v___y_5033_);
lean_dec_ref(v___y_5032_);
lean_dec(v___y_5031_);
lean_dec_ref(v___y_5030_);
lean_dec(v___y_5029_);
lean_dec(v___y_5028_);
lean_dec(v___y_5027_);
return v_res_5039_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(lean_object* v_00_u03c3_5040_, lean_object* v_00_u03c3_5041_, lean_object* v_00_u03b2_5042_, lean_object* v_map_5043_, lean_object* v_f_5044_, lean_object* v_init_5045_, lean_object* v___y_5046_, lean_object* v___y_5047_, lean_object* v___y_5048_, lean_object* v___y_5049_, lean_object* v___y_5050_, lean_object* v___y_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_, lean_object* v___y_5055_, lean_object* v___y_5056_){
_start:
{
lean_object* v___x_5058_; 
v___x_5058_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_5044_, v_map_5043_, v_init_5045_, v___y_5046_, v___y_5047_, v___y_5048_, v___y_5049_, v___y_5050_, v___y_5051_, v___y_5052_, v___y_5053_, v___y_5054_, v___y_5055_, v___y_5056_);
return v___x_5058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_5059_ = _args[0];
lean_object* v_00_u03c3_5060_ = _args[1];
lean_object* v_00_u03b2_5061_ = _args[2];
lean_object* v_map_5062_ = _args[3];
lean_object* v_f_5063_ = _args[4];
lean_object* v_init_5064_ = _args[5];
lean_object* v___y_5065_ = _args[6];
lean_object* v___y_5066_ = _args[7];
lean_object* v___y_5067_ = _args[8];
lean_object* v___y_5068_ = _args[9];
lean_object* v___y_5069_ = _args[10];
lean_object* v___y_5070_ = _args[11];
lean_object* v___y_5071_ = _args[12];
lean_object* v___y_5072_ = _args[13];
lean_object* v___y_5073_ = _args[14];
lean_object* v___y_5074_ = _args[15];
lean_object* v___y_5075_ = _args[16];
lean_object* v___y_5076_ = _args[17];
_start:
{
lean_object* v_res_5077_; 
v_res_5077_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(v_00_u03c3_5059_, v_00_u03c3_5060_, v_00_u03b2_5061_, v_map_5062_, v_f_5063_, v_init_5064_, v___y_5065_, v___y_5066_, v___y_5067_, v___y_5068_, v___y_5069_, v___y_5070_, v___y_5071_, v___y_5072_, v___y_5073_, v___y_5074_, v___y_5075_);
lean_dec(v___y_5075_);
lean_dec_ref(v___y_5074_);
lean_dec(v___y_5073_);
lean_dec_ref(v___y_5072_);
lean_dec(v___y_5071_);
lean_dec_ref(v___y_5070_);
lean_dec(v___y_5069_);
lean_dec_ref(v___y_5068_);
lean_dec(v___y_5067_);
lean_dec(v___y_5066_);
lean_dec(v___y_5065_);
return v_res_5077_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(lean_object* v_00_u03c3_5078_, lean_object* v_00_u03c3_5079_, lean_object* v_00_u03b1_5080_, lean_object* v_00_u03b2_5081_, lean_object* v_f_5082_, lean_object* v_x_5083_, lean_object* v_x_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_, lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v___y_5090_, lean_object* v___y_5091_, lean_object* v___y_5092_, lean_object* v___y_5093_, lean_object* v___y_5094_, lean_object* v___y_5095_){
_start:
{
lean_object* v___x_5097_; 
v___x_5097_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_5082_, v_x_5083_, v_x_5084_, v___y_5085_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_, v___y_5091_, v___y_5092_, v___y_5093_, v___y_5094_, v___y_5095_);
return v___x_5097_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_00_u03c3_5098_ = _args[0];
lean_object* v_00_u03c3_5099_ = _args[1];
lean_object* v_00_u03b1_5100_ = _args[2];
lean_object* v_00_u03b2_5101_ = _args[3];
lean_object* v_f_5102_ = _args[4];
lean_object* v_x_5103_ = _args[5];
lean_object* v_x_5104_ = _args[6];
lean_object* v___y_5105_ = _args[7];
lean_object* v___y_5106_ = _args[8];
lean_object* v___y_5107_ = _args[9];
lean_object* v___y_5108_ = _args[10];
lean_object* v___y_5109_ = _args[11];
lean_object* v___y_5110_ = _args[12];
lean_object* v___y_5111_ = _args[13];
lean_object* v___y_5112_ = _args[14];
lean_object* v___y_5113_ = _args[15];
lean_object* v___y_5114_ = _args[16];
lean_object* v___y_5115_ = _args[17];
lean_object* v___y_5116_ = _args[18];
_start:
{
lean_object* v_res_5117_; 
v_res_5117_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(v_00_u03c3_5098_, v_00_u03c3_5099_, v_00_u03b1_5100_, v_00_u03b2_5101_, v_f_5102_, v_x_5103_, v_x_5104_, v___y_5105_, v___y_5106_, v___y_5107_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_, v___y_5112_, v___y_5113_, v___y_5114_, v___y_5115_);
lean_dec(v___y_5115_);
lean_dec_ref(v___y_5114_);
lean_dec(v___y_5113_);
lean_dec_ref(v___y_5112_);
lean_dec(v___y_5111_);
lean_dec_ref(v___y_5110_);
lean_dec(v___y_5109_);
lean_dec_ref(v___y_5108_);
lean_dec(v___y_5107_);
lean_dec(v___y_5106_);
lean_dec(v___y_5105_);
return v_res_5117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(lean_object* v_00_u03b1_5118_, lean_object* v_00_u03b2_5119_, lean_object* v_00_u03c3_5120_, lean_object* v_00_u03c3_5121_, lean_object* v_f_5122_, lean_object* v_as_5123_, size_t v_i_5124_, size_t v_stop_5125_, lean_object* v_b_5126_, lean_object* v___y_5127_, lean_object* v___y_5128_, lean_object* v___y_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_){
_start:
{
lean_object* v___x_5139_; 
v___x_5139_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_5122_, v_as_5123_, v_i_5124_, v_stop_5125_, v_b_5126_, v___y_5127_, v___y_5128_, v___y_5129_, v___y_5130_, v___y_5131_, v___y_5132_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_);
return v___x_5139_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___boxed(lean_object** _args){
lean_object* v_00_u03b1_5140_ = _args[0];
lean_object* v_00_u03b2_5141_ = _args[1];
lean_object* v_00_u03c3_5142_ = _args[2];
lean_object* v_00_u03c3_5143_ = _args[3];
lean_object* v_f_5144_ = _args[4];
lean_object* v_as_5145_ = _args[5];
lean_object* v_i_5146_ = _args[6];
lean_object* v_stop_5147_ = _args[7];
lean_object* v_b_5148_ = _args[8];
lean_object* v___y_5149_ = _args[9];
lean_object* v___y_5150_ = _args[10];
lean_object* v___y_5151_ = _args[11];
lean_object* v___y_5152_ = _args[12];
lean_object* v___y_5153_ = _args[13];
lean_object* v___y_5154_ = _args[14];
lean_object* v___y_5155_ = _args[15];
lean_object* v___y_5156_ = _args[16];
lean_object* v___y_5157_ = _args[17];
lean_object* v___y_5158_ = _args[18];
lean_object* v___y_5159_ = _args[19];
lean_object* v___y_5160_ = _args[20];
_start:
{
size_t v_i_boxed_5161_; size_t v_stop_boxed_5162_; lean_object* v_res_5163_; 
v_i_boxed_5161_ = lean_unbox_usize(v_i_5146_);
lean_dec(v_i_5146_);
v_stop_boxed_5162_ = lean_unbox_usize(v_stop_5147_);
lean_dec(v_stop_5147_);
v_res_5163_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(v_00_u03b1_5140_, v_00_u03b2_5141_, v_00_u03c3_5142_, v_00_u03c3_5143_, v_f_5144_, v_as_5145_, v_i_boxed_5161_, v_stop_boxed_5162_, v_b_5148_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_, v___y_5159_);
lean_dec(v___y_5159_);
lean_dec_ref(v___y_5158_);
lean_dec(v___y_5157_);
lean_dec_ref(v___y_5156_);
lean_dec(v___y_5155_);
lean_dec_ref(v___y_5154_);
lean_dec(v___y_5153_);
lean_dec_ref(v___y_5152_);
lean_dec(v___y_5151_);
lean_dec(v___y_5150_);
lean_dec(v___y_5149_);
lean_dec_ref(v_as_5145_);
return v_res_5163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(lean_object* v_00_u03c3_5164_, lean_object* v_00_u03c3_5165_, lean_object* v_00_u03b1_5166_, lean_object* v_00_u03b2_5167_, lean_object* v_f_5168_, lean_object* v_keys_5169_, lean_object* v_vals_5170_, lean_object* v_heq_5171_, lean_object* v_i_5172_, lean_object* v_acc_5173_, lean_object* v___y_5174_, lean_object* v___y_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_, lean_object* v___y_5178_, lean_object* v___y_5179_, lean_object* v___y_5180_, lean_object* v___y_5181_, lean_object* v___y_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_){
_start:
{
lean_object* v___x_5186_; 
v___x_5186_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_5168_, v_keys_5169_, v_vals_5170_, v_i_5172_, v_acc_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_, v___y_5181_, v___y_5182_, v___y_5183_, v___y_5184_);
return v___x_5186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___boxed(lean_object** _args){
lean_object* v_00_u03c3_5187_ = _args[0];
lean_object* v_00_u03c3_5188_ = _args[1];
lean_object* v_00_u03b1_5189_ = _args[2];
lean_object* v_00_u03b2_5190_ = _args[3];
lean_object* v_f_5191_ = _args[4];
lean_object* v_keys_5192_ = _args[5];
lean_object* v_vals_5193_ = _args[6];
lean_object* v_heq_5194_ = _args[7];
lean_object* v_i_5195_ = _args[8];
lean_object* v_acc_5196_ = _args[9];
lean_object* v___y_5197_ = _args[10];
lean_object* v___y_5198_ = _args[11];
lean_object* v___y_5199_ = _args[12];
lean_object* v___y_5200_ = _args[13];
lean_object* v___y_5201_ = _args[14];
lean_object* v___y_5202_ = _args[15];
lean_object* v___y_5203_ = _args[16];
lean_object* v___y_5204_ = _args[17];
lean_object* v___y_5205_ = _args[18];
lean_object* v___y_5206_ = _args[19];
lean_object* v___y_5207_ = _args[20];
lean_object* v___y_5208_ = _args[21];
_start:
{
lean_object* v_res_5209_; 
v_res_5209_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(v_00_u03c3_5187_, v_00_u03c3_5188_, v_00_u03b1_5189_, v_00_u03b2_5190_, v_f_5191_, v_keys_5192_, v_vals_5193_, v_heq_5194_, v_i_5195_, v_acc_5196_, v___y_5197_, v___y_5198_, v___y_5199_, v___y_5200_, v___y_5201_, v___y_5202_, v___y_5203_, v___y_5204_, v___y_5205_, v___y_5206_, v___y_5207_);
lean_dec(v___y_5207_);
lean_dec_ref(v___y_5206_);
lean_dec(v___y_5205_);
lean_dec_ref(v___y_5204_);
lean_dec(v___y_5203_);
lean_dec_ref(v___y_5202_);
lean_dec(v___y_5201_);
lean_dec_ref(v___y_5200_);
lean_dec(v___y_5199_);
lean_dec(v___y_5198_);
lean_dec(v___y_5197_);
lean_dec_ref(v_vals_5193_);
lean_dec_ref(v_keys_5192_);
return v_res_5209_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_addEdge___closed__2(void){
_start:
{
lean_object* v___x_5216_; lean_object* v___x_5217_; lean_object* v___x_5218_; 
v___x_5216_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_5217_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_5218_ = l_Lean_Name_append(v___x_5217_, v___x_5216_);
return v___x_5218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge(lean_object* v_u_5219_, lean_object* v_v_5220_, lean_object* v_k_5221_, lean_object* v_h_5222_, lean_object* v_a_5223_, lean_object* v_a_5224_, lean_object* v_a_5225_, lean_object* v_a_5226_, lean_object* v_a_5227_, lean_object* v_a_5228_, lean_object* v_a_5229_, lean_object* v_a_5230_, lean_object* v_a_5231_, lean_object* v_a_5232_, lean_object* v_a_5233_){
_start:
{
lean_object* v___y_5236_; lean_object* v___y_5237_; lean_object* v___y_5238_; lean_object* v___y_5239_; lean_object* v___y_5240_; lean_object* v___y_5241_; lean_object* v___y_5242_; lean_object* v___y_5243_; lean_object* v___y_5244_; lean_object* v___y_5245_; lean_object* v___y_5246_; lean_object* v___y_5274_; lean_object* v___y_5275_; lean_object* v___y_5276_; lean_object* v___y_5277_; lean_object* v___y_5278_; lean_object* v___y_5279_; lean_object* v___y_5280_; lean_object* v___y_5281_; lean_object* v___y_5282_; lean_object* v___y_5283_; lean_object* v___y_5284_; lean_object* v___x_5311_; 
v___x_5311_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_5224_);
if (lean_ptr_tag(v___x_5311_) == 0)
{
lean_object* v_a_5312_; lean_object* v___x_5314_; uint8_t v_isShared_5315_; uint8_t v_isSharedCheck_5389_; 
v_a_5312_ = lean_ctor_get(v___x_5311_, 0);
v_isSharedCheck_5389_ = !lean_is_exclusive(v___x_5311_);
if (v_isSharedCheck_5389_ == 0)
{
v___x_5314_ = v___x_5311_;
v_isShared_5315_ = v_isSharedCheck_5389_;
goto v_resetjp_5313_;
}
else
{
lean_inc(v_a_5312_);
lean_dec(v___x_5311_);
v___x_5314_ = lean_box(0);
v_isShared_5315_ = v_isSharedCheck_5389_;
goto v_resetjp_5313_;
}
v_resetjp_5313_:
{
uint8_t v___x_5316_; 
v___x_5316_ = lean_unbox(v_a_5312_);
lean_dec(v_a_5312_);
if (v___x_5316_ == 0)
{
uint8_t v___x_5317_; 
lean_del_object(v___x_5314_);
v___x_5317_ = lean_nat_dec_eq(v_u_5219_, v_v_5220_);
if (v___x_5317_ == 0)
{
lean_object* v_toCold_5318_; lean_object* v_options_5319_; uint8_t v_hasTrace_5320_; 
v_toCold_5318_ = lean_ctor_get(v_a_5232_, 0);
v_options_5319_ = lean_ctor_get(v_toCold_5318_, 2);
v_hasTrace_5320_ = lean_ctor_get_uint8(v_options_5319_, sizeof(void*)*1);
if (v_hasTrace_5320_ == 0)
{
v___y_5274_ = v_a_5223_;
v___y_5275_ = v_a_5224_;
v___y_5276_ = v_a_5225_;
v___y_5277_ = v_a_5226_;
v___y_5278_ = v_a_5227_;
v___y_5279_ = v_a_5228_;
v___y_5280_ = v_a_5229_;
v___y_5281_ = v_a_5230_;
v___y_5282_ = v_a_5231_;
v___y_5283_ = v_a_5232_;
v___y_5284_ = v_a_5233_;
goto v___jp_5273_;
}
else
{
lean_object* v_inheritedTraceOptions_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; uint8_t v___x_5324_; 
v_inheritedTraceOptions_5321_ = lean_ctor_get(v_toCold_5318_, 11);
v___x_5322_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_5323_ = lean_obj_once(&l_Lean_Meta_Grind_Order_addEdge___closed__2, &l_Lean_Meta_Grind_Order_addEdge___closed__2_once, _init_l_Lean_Meta_Grind_Order_addEdge___closed__2);
v___x_5324_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5321_, v_options_5319_, v___x_5323_);
if (v___x_5324_ == 0)
{
v___y_5274_ = v_a_5223_;
v___y_5275_ = v_a_5224_;
v___y_5276_ = v_a_5225_;
v___y_5277_ = v_a_5226_;
v___y_5278_ = v_a_5227_;
v___y_5279_ = v_a_5228_;
v___y_5280_ = v_a_5229_;
v___y_5281_ = v_a_5230_;
v___y_5282_ = v_a_5231_;
v___y_5283_ = v_a_5232_;
v___y_5284_ = v_a_5233_;
goto v___jp_5273_;
}
else
{
lean_object* v___x_5325_; 
v___x_5325_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5219_, v_a_5223_, v_a_5224_, v_a_5232_);
if (lean_ptr_tag(v___x_5325_) == 0)
{
lean_object* v_a_5326_; lean_object* v___x_5327_; 
v_a_5326_ = lean_ctor_get(v___x_5325_, 0);
lean_inc(v_a_5326_);
lean_dec_ref_known(v___x_5325_, 1);
v___x_5327_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5220_, v_a_5223_, v_a_5224_, v_a_5232_);
if (lean_ptr_tag(v___x_5327_) == 0)
{
lean_object* v_a_5328_; lean_object* v_k_5329_; uint8_t v_strict_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; lean_object* v___x_5336_; lean_object* v___y_5338_; 
v_a_5328_ = lean_ctor_get(v___x_5327_, 0);
lean_inc(v_a_5328_);
lean_dec_ref_known(v___x_5327_, 1);
v_k_5329_ = lean_ctor_get(v_k_5221_, 0);
v_strict_5330_ = lean_ctor_get_uint8(v_k_5221_, sizeof(void*)*1);
v___x_5331_ = l_Lean_MessageData_ofExpr(v_a_5326_);
v___x_5332_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_5333_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5333_, 0, v___x_5331_);
lean_ctor_set(v___x_5333_, 1, v___x_5332_);
v___x_5334_ = l_Lean_MessageData_ofExpr(v_a_5328_);
v___x_5335_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5335_, 0, v___x_5333_);
lean_ctor_set(v___x_5335_, 1, v___x_5334_);
v___x_5336_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5336_, 0, v___x_5335_);
lean_ctor_set(v___x_5336_, 1, v___x_5332_);
if (v_strict_5330_ == 0)
{
lean_object* v___x_5343_; 
v___x_5343_ = l_Int_repr(v_k_5329_);
v___y_5338_ = v___x_5343_;
goto v___jp_5337_;
}
else
{
lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; 
v___x_5344_ = l_Int_repr(v_k_5329_);
v___x_5345_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_5346_ = lean_string_append(v___x_5344_, v___x_5345_);
v___y_5338_ = v___x_5346_;
goto v___jp_5337_;
}
v___jp_5337_:
{
lean_object* v___x_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; 
v___x_5339_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5339_, 0, v___y_5338_);
v___x_5340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5340_, 0, v___x_5339_);
v___x_5341_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5341_, 0, v___x_5336_);
lean_ctor_set(v___x_5341_, 1, v___x_5340_);
v___x_5342_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_5322_, v___x_5341_, v_a_5230_, v_a_5231_, v_a_5232_, v_a_5233_);
if (lean_ptr_tag(v___x_5342_) == 0)
{
lean_dec_ref_known(v___x_5342_, 1);
v___y_5274_ = v_a_5223_;
v___y_5275_ = v_a_5224_;
v___y_5276_ = v_a_5225_;
v___y_5277_ = v_a_5226_;
v___y_5278_ = v_a_5227_;
v___y_5279_ = v_a_5228_;
v___y_5280_ = v_a_5229_;
v___y_5281_ = v_a_5230_;
v___y_5282_ = v_a_5231_;
v___y_5283_ = v_a_5232_;
v___y_5284_ = v_a_5233_;
goto v___jp_5273_;
}
else
{
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
return v___x_5342_;
}
}
}
else
{
lean_object* v_a_5347_; lean_object* v___x_5349_; uint8_t v_isShared_5350_; uint8_t v_isSharedCheck_5354_; 
lean_dec(v_a_5326_);
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
v_a_5347_ = lean_ctor_get(v___x_5327_, 0);
v_isSharedCheck_5354_ = !lean_is_exclusive(v___x_5327_);
if (v_isSharedCheck_5354_ == 0)
{
v___x_5349_ = v___x_5327_;
v_isShared_5350_ = v_isSharedCheck_5354_;
goto v_resetjp_5348_;
}
else
{
lean_inc(v_a_5347_);
lean_dec(v___x_5327_);
v___x_5349_ = lean_box(0);
v_isShared_5350_ = v_isSharedCheck_5354_;
goto v_resetjp_5348_;
}
v_resetjp_5348_:
{
lean_object* v___x_5352_; 
if (v_isShared_5350_ == 0)
{
v___x_5352_ = v___x_5349_;
goto v_reusejp_5351_;
}
else
{
lean_object* v_reuseFailAlloc_5353_; 
v_reuseFailAlloc_5353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5353_, 0, v_a_5347_);
v___x_5352_ = v_reuseFailAlloc_5353_;
goto v_reusejp_5351_;
}
v_reusejp_5351_:
{
return v___x_5352_;
}
}
}
}
else
{
lean_object* v_a_5355_; lean_object* v___x_5357_; uint8_t v_isShared_5358_; uint8_t v_isSharedCheck_5362_; 
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
v_a_5355_ = lean_ctor_get(v___x_5325_, 0);
v_isSharedCheck_5362_ = !lean_is_exclusive(v___x_5325_);
if (v_isSharedCheck_5362_ == 0)
{
v___x_5357_ = v___x_5325_;
v_isShared_5358_ = v_isSharedCheck_5362_;
goto v_resetjp_5356_;
}
else
{
lean_inc(v_a_5355_);
lean_dec(v___x_5325_);
v___x_5357_ = lean_box(0);
v_isShared_5358_ = v_isSharedCheck_5362_;
goto v_resetjp_5356_;
}
v_resetjp_5356_:
{
lean_object* v___x_5360_; 
if (v_isShared_5358_ == 0)
{
v___x_5360_ = v___x_5357_;
goto v_reusejp_5359_;
}
else
{
lean_object* v_reuseFailAlloc_5361_; 
v_reuseFailAlloc_5361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5361_, 0, v_a_5355_);
v___x_5360_ = v_reuseFailAlloc_5361_;
goto v_reusejp_5359_;
}
v_reusejp_5359_:
{
return v___x_5360_;
}
}
}
}
}
}
else
{
uint8_t v___x_5363_; 
lean_dec(v_v_5220_);
v___x_5363_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v_k_5221_);
if (v___x_5363_ == 0)
{
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_u_5219_);
goto v___jp_5308_;
}
else
{
lean_object* v___x_5364_; 
v___x_5364_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5219_, v_a_5223_, v_a_5224_, v_a_5232_);
lean_dec(v_u_5219_);
if (lean_ptr_tag(v___x_5364_) == 0)
{
lean_object* v_a_5365_; lean_object* v___x_5366_; 
v_a_5365_ = lean_ctor_get(v___x_5364_, 0);
lean_inc(v_a_5365_);
lean_dec_ref_known(v___x_5364_, 1);
v___x_5366_ = l_Lean_Meta_Grind_Order_mkSelfUnsatProof(v_a_5365_, v_k_5221_, v_h_5222_, v_a_5223_, v_a_5224_, v_a_5225_, v_a_5226_, v_a_5227_, v_a_5228_, v_a_5229_, v_a_5230_, v_a_5231_, v_a_5232_, v_a_5233_);
lean_dec_ref(v_k_5221_);
if (lean_ptr_tag(v___x_5366_) == 0)
{
lean_object* v_a_5367_; lean_object* v___x_5368_; 
v_a_5367_ = lean_ctor_get(v___x_5366_, 0);
lean_inc(v_a_5367_);
lean_dec_ref_known(v___x_5366_, 1);
v___x_5368_ = l_Lean_Meta_Grind_closeGoal(v_a_5367_, v_a_5224_, v_a_5225_, v_a_5226_, v_a_5227_, v_a_5228_, v_a_5229_, v_a_5230_, v_a_5231_, v_a_5232_, v_a_5233_);
if (lean_ptr_tag(v___x_5368_) == 0)
{
lean_dec_ref_known(v___x_5368_, 1);
goto v___jp_5308_;
}
else
{
return v___x_5368_;
}
}
else
{
lean_object* v_a_5369_; lean_object* v___x_5371_; uint8_t v_isShared_5372_; uint8_t v_isSharedCheck_5376_; 
v_a_5369_ = lean_ctor_get(v___x_5366_, 0);
v_isSharedCheck_5376_ = !lean_is_exclusive(v___x_5366_);
if (v_isSharedCheck_5376_ == 0)
{
v___x_5371_ = v___x_5366_;
v_isShared_5372_ = v_isSharedCheck_5376_;
goto v_resetjp_5370_;
}
else
{
lean_inc(v_a_5369_);
lean_dec(v___x_5366_);
v___x_5371_ = lean_box(0);
v_isShared_5372_ = v_isSharedCheck_5376_;
goto v_resetjp_5370_;
}
v_resetjp_5370_:
{
lean_object* v___x_5374_; 
if (v_isShared_5372_ == 0)
{
v___x_5374_ = v___x_5371_;
goto v_reusejp_5373_;
}
else
{
lean_object* v_reuseFailAlloc_5375_; 
v_reuseFailAlloc_5375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5375_, 0, v_a_5369_);
v___x_5374_ = v_reuseFailAlloc_5375_;
goto v_reusejp_5373_;
}
v_reusejp_5373_:
{
return v___x_5374_;
}
}
}
}
else
{
lean_object* v_a_5377_; lean_object* v___x_5379_; uint8_t v_isShared_5380_; uint8_t v_isSharedCheck_5384_; 
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
v_a_5377_ = lean_ctor_get(v___x_5364_, 0);
v_isSharedCheck_5384_ = !lean_is_exclusive(v___x_5364_);
if (v_isSharedCheck_5384_ == 0)
{
v___x_5379_ = v___x_5364_;
v_isShared_5380_ = v_isSharedCheck_5384_;
goto v_resetjp_5378_;
}
else
{
lean_inc(v_a_5377_);
lean_dec(v___x_5364_);
v___x_5379_ = lean_box(0);
v_isShared_5380_ = v_isSharedCheck_5384_;
goto v_resetjp_5378_;
}
v_resetjp_5378_:
{
lean_object* v___x_5382_; 
if (v_isShared_5380_ == 0)
{
v___x_5382_ = v___x_5379_;
goto v_reusejp_5381_;
}
else
{
lean_object* v_reuseFailAlloc_5383_; 
v_reuseFailAlloc_5383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5383_, 0, v_a_5377_);
v___x_5382_ = v_reuseFailAlloc_5383_;
goto v_reusejp_5381_;
}
v_reusejp_5381_:
{
return v___x_5382_;
}
}
}
}
}
}
else
{
lean_object* v___x_5385_; lean_object* v___x_5387_; 
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
v___x_5385_ = lean_box(0);
if (v_isShared_5315_ == 0)
{
lean_ctor_set(v___x_5314_, 0, v___x_5385_);
v___x_5387_ = v___x_5314_;
goto v_reusejp_5386_;
}
else
{
lean_object* v_reuseFailAlloc_5388_; 
v_reuseFailAlloc_5388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5388_, 0, v___x_5385_);
v___x_5387_ = v_reuseFailAlloc_5388_;
goto v_reusejp_5386_;
}
v_reusejp_5386_:
{
return v___x_5387_;
}
}
}
}
else
{
lean_object* v_a_5390_; lean_object* v___x_5392_; uint8_t v_isShared_5393_; uint8_t v_isSharedCheck_5397_; 
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
v_a_5390_ = lean_ctor_get(v___x_5311_, 0);
v_isSharedCheck_5397_ = !lean_is_exclusive(v___x_5311_);
if (v_isSharedCheck_5397_ == 0)
{
v___x_5392_ = v___x_5311_;
v_isShared_5393_ = v_isSharedCheck_5397_;
goto v_resetjp_5391_;
}
else
{
lean_inc(v_a_5390_);
lean_dec(v___x_5311_);
v___x_5392_ = lean_box(0);
v_isShared_5393_ = v_isSharedCheck_5397_;
goto v_resetjp_5391_;
}
v_resetjp_5391_:
{
lean_object* v___x_5395_; 
if (v_isShared_5393_ == 0)
{
v___x_5395_ = v___x_5392_;
goto v_reusejp_5394_;
}
else
{
lean_object* v_reuseFailAlloc_5396_; 
v_reuseFailAlloc_5396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5396_, 0, v_a_5390_);
v___x_5395_ = v_reuseFailAlloc_5396_;
goto v_reusejp_5394_;
}
v_reusejp_5394_:
{
return v___x_5395_;
}
}
}
v___jp_5235_:
{
lean_object* v___x_5247_; 
v___x_5247_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_5219_, v_v_5220_, v_k_5221_, v___y_5236_, v___y_5237_, v___y_5245_);
if (lean_ptr_tag(v___x_5247_) == 0)
{
lean_object* v_a_5248_; lean_object* v___x_5250_; uint8_t v_isShared_5251_; uint8_t v_isSharedCheck_5264_; 
v_a_5248_ = lean_ctor_get(v___x_5247_, 0);
v_isSharedCheck_5264_ = !lean_is_exclusive(v___x_5247_);
if (v_isSharedCheck_5264_ == 0)
{
v___x_5250_ = v___x_5247_;
v_isShared_5251_ = v_isSharedCheck_5264_;
goto v_resetjp_5249_;
}
else
{
lean_inc(v_a_5248_);
lean_dec(v___x_5247_);
v___x_5250_ = lean_box(0);
v_isShared_5251_ = v_isSharedCheck_5264_;
goto v_resetjp_5249_;
}
v_resetjp_5249_:
{
uint8_t v___x_5252_; 
v___x_5252_ = lean_unbox(v_a_5248_);
lean_dec(v_a_5248_);
if (v___x_5252_ == 0)
{
lean_object* v___x_5253_; lean_object* v___x_5255_; 
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
v___x_5253_ = lean_box(0);
if (v_isShared_5251_ == 0)
{
lean_ctor_set(v___x_5250_, 0, v___x_5253_);
v___x_5255_ = v___x_5250_;
goto v_reusejp_5254_;
}
else
{
lean_object* v_reuseFailAlloc_5256_; 
v_reuseFailAlloc_5256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5256_, 0, v___x_5253_);
v___x_5255_ = v_reuseFailAlloc_5256_;
goto v_reusejp_5254_;
}
v_reusejp_5254_:
{
return v___x_5255_;
}
}
else
{
lean_object* v___x_5257_; 
lean_del_object(v___x_5250_);
lean_inc_ref(v_k_5221_);
lean_inc(v_v_5220_);
lean_inc(v_u_5219_);
v___x_5257_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_5219_, v_v_5220_, v_k_5221_, v___y_5236_, v___y_5237_);
if (lean_ptr_tag(v___x_5257_) == 0)
{
lean_object* v___x_5258_; lean_object* v___x_5259_; 
lean_dec_ref_known(v___x_5257_, 1);
lean_inc_ref(v_k_5221_);
lean_inc_n(v_u_5219_, 2);
v___x_5258_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5258_, 0, v_u_5219_);
lean_ctor_set(v___x_5258_, 1, v_k_5221_);
lean_ctor_set(v___x_5258_, 2, v_h_5222_);
lean_inc(v_v_5220_);
v___x_5259_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_5219_, v_v_5220_, v___x_5258_, v___y_5236_, v___y_5237_);
if (lean_ptr_tag(v___x_5259_) == 0)
{
lean_object* v___x_5260_; 
lean_dec_ref_known(v___x_5259_, 1);
lean_inc(v_v_5220_);
lean_inc(v_u_5219_);
v___x_5260_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_5219_, v_v_5220_, v_k_5221_, v___y_5236_, v___y_5237_, v___y_5238_, v___y_5239_, v___y_5240_, v___y_5241_, v___y_5242_, v___y_5243_, v___y_5244_, v___y_5245_, v___y_5246_);
if (lean_ptr_tag(v___x_5260_) == 0)
{
lean_object* v___x_5261_; 
lean_dec_ref_known(v___x_5260_, 1);
lean_inc_ref(v_k_5221_);
lean_inc(v_v_5220_);
lean_inc(v_u_5219_);
v___x_5261_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_5219_, v_v_5220_, v_k_5221_, v___y_5236_, v___y_5237_, v___y_5238_, v___y_5239_, v___y_5240_, v___y_5241_, v___y_5242_, v___y_5243_, v___y_5244_, v___y_5245_, v___y_5246_);
if (lean_ptr_tag(v___x_5261_) == 0)
{
lean_object* v___x_5262_; 
lean_dec_ref_known(v___x_5261_, 1);
v___x_5262_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_5219_, v_v_5220_, v_k_5221_, v___y_5236_, v___y_5237_, v___y_5238_, v___y_5239_, v___y_5240_, v___y_5241_, v___y_5242_, v___y_5243_, v___y_5244_, v___y_5245_, v___y_5246_);
if (lean_ptr_tag(v___x_5262_) == 0)
{
lean_object* v___x_5263_; 
lean_dec_ref_known(v___x_5262_, 1);
v___x_5263_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v___y_5236_, v___y_5237_, v___y_5238_, v___y_5239_, v___y_5240_, v___y_5241_, v___y_5242_, v___y_5243_, v___y_5244_, v___y_5245_, v___y_5246_);
return v___x_5263_;
}
else
{
return v___x_5262_;
}
}
else
{
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
return v___x_5261_;
}
}
else
{
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
return v___x_5260_;
}
}
else
{
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
return v___x_5259_;
}
}
else
{
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
return v___x_5257_;
}
}
}
}
else
{
lean_object* v_a_5265_; lean_object* v___x_5267_; uint8_t v_isShared_5268_; uint8_t v_isSharedCheck_5272_; 
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
v_a_5265_ = lean_ctor_get(v___x_5247_, 0);
v_isSharedCheck_5272_ = !lean_is_exclusive(v___x_5247_);
if (v_isSharedCheck_5272_ == 0)
{
v___x_5267_ = v___x_5247_;
v_isShared_5268_ = v_isSharedCheck_5272_;
goto v_resetjp_5266_;
}
else
{
lean_inc(v_a_5265_);
lean_dec(v___x_5247_);
v___x_5267_ = lean_box(0);
v_isShared_5268_ = v_isSharedCheck_5272_;
goto v_resetjp_5266_;
}
v_resetjp_5266_:
{
lean_object* v___x_5270_; 
if (v_isShared_5268_ == 0)
{
v___x_5270_ = v___x_5267_;
goto v_reusejp_5269_;
}
else
{
lean_object* v_reuseFailAlloc_5271_; 
v_reuseFailAlloc_5271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5271_, 0, v_a_5265_);
v___x_5270_ = v_reuseFailAlloc_5271_;
goto v_reusejp_5269_;
}
v_reusejp_5269_:
{
return v___x_5270_;
}
}
}
}
v___jp_5273_:
{
lean_object* v___x_5285_; 
v___x_5285_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_5220_, v_u_5219_, v___y_5274_, v___y_5275_, v___y_5283_);
if (lean_ptr_tag(v___x_5285_) == 0)
{
lean_object* v_a_5286_; 
v_a_5286_ = lean_ctor_get(v___x_5285_, 0);
lean_inc(v_a_5286_);
lean_dec_ref_known(v___x_5285_, 1);
if (lean_obj_tag(v_a_5286_) == 1)
{
lean_object* v_val_5287_; lean_object* v___x_5288_; uint8_t v___x_5289_; 
v_val_5287_ = lean_ctor_get(v_a_5286_, 0);
lean_inc_n(v_val_5287_, 2);
lean_dec_ref_known(v_a_5286_, 1);
v___x_5288_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_5221_, v_val_5287_);
v___x_5289_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_5288_);
lean_dec_ref(v___x_5288_);
if (v___x_5289_ == 0)
{
lean_dec(v_val_5287_);
v___y_5236_ = v___y_5274_;
v___y_5237_ = v___y_5275_;
v___y_5238_ = v___y_5276_;
v___y_5239_ = v___y_5277_;
v___y_5240_ = v___y_5278_;
v___y_5241_ = v___y_5279_;
v___y_5242_ = v___y_5280_;
v___y_5243_ = v___y_5281_;
v___y_5244_ = v___y_5282_;
v___y_5245_ = v___y_5283_;
v___y_5246_ = v___y_5284_;
goto v___jp_5235_;
}
else
{
lean_object* v___x_5290_; 
v___x_5290_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(v_u_5219_, v_v_5220_, v_k_5221_, v_h_5222_, v_val_5287_, v___y_5274_, v___y_5275_, v___y_5276_, v___y_5277_, v___y_5278_, v___y_5279_, v___y_5280_, v___y_5281_, v___y_5282_, v___y_5283_, v___y_5284_);
lean_dec(v_val_5287_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
if (lean_ptr_tag(v___x_5290_) == 0)
{
lean_object* v___x_5292_; uint8_t v_isShared_5293_; uint8_t v_isSharedCheck_5298_; 
v_isSharedCheck_5298_ = !lean_is_exclusive(v___x_5290_);
if (v_isSharedCheck_5298_ == 0)
{
lean_object* v_unused_5299_; 
v_unused_5299_ = lean_ctor_get(v___x_5290_, 0);
lean_dec(v_unused_5299_);
v___x_5292_ = v___x_5290_;
v_isShared_5293_ = v_isSharedCheck_5298_;
goto v_resetjp_5291_;
}
else
{
lean_dec(v___x_5290_);
v___x_5292_ = lean_box(0);
v_isShared_5293_ = v_isSharedCheck_5298_;
goto v_resetjp_5291_;
}
v_resetjp_5291_:
{
lean_object* v___x_5294_; lean_object* v___x_5296_; 
v___x_5294_ = lean_box(0);
if (v_isShared_5293_ == 0)
{
lean_ctor_set(v___x_5292_, 0, v___x_5294_);
v___x_5296_ = v___x_5292_;
goto v_reusejp_5295_;
}
else
{
lean_object* v_reuseFailAlloc_5297_; 
v_reuseFailAlloc_5297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5297_, 0, v___x_5294_);
v___x_5296_ = v_reuseFailAlloc_5297_;
goto v_reusejp_5295_;
}
v_reusejp_5295_:
{
return v___x_5296_;
}
}
}
else
{
return v___x_5290_;
}
}
}
else
{
lean_dec(v_a_5286_);
v___y_5236_ = v___y_5274_;
v___y_5237_ = v___y_5275_;
v___y_5238_ = v___y_5276_;
v___y_5239_ = v___y_5277_;
v___y_5240_ = v___y_5278_;
v___y_5241_ = v___y_5279_;
v___y_5242_ = v___y_5280_;
v___y_5243_ = v___y_5281_;
v___y_5244_ = v___y_5282_;
v___y_5245_ = v___y_5283_;
v___y_5246_ = v___y_5284_;
goto v___jp_5235_;
}
}
else
{
lean_object* v_a_5300_; lean_object* v___x_5302_; uint8_t v_isShared_5303_; uint8_t v_isSharedCheck_5307_; 
lean_dec_ref(v_h_5222_);
lean_dec_ref(v_k_5221_);
lean_dec(v_v_5220_);
lean_dec(v_u_5219_);
v_a_5300_ = lean_ctor_get(v___x_5285_, 0);
v_isSharedCheck_5307_ = !lean_is_exclusive(v___x_5285_);
if (v_isSharedCheck_5307_ == 0)
{
v___x_5302_ = v___x_5285_;
v_isShared_5303_ = v_isSharedCheck_5307_;
goto v_resetjp_5301_;
}
else
{
lean_inc(v_a_5300_);
lean_dec(v___x_5285_);
v___x_5302_ = lean_box(0);
v_isShared_5303_ = v_isSharedCheck_5307_;
goto v_resetjp_5301_;
}
v_resetjp_5301_:
{
lean_object* v___x_5305_; 
if (v_isShared_5303_ == 0)
{
v___x_5305_ = v___x_5302_;
goto v_reusejp_5304_;
}
else
{
lean_object* v_reuseFailAlloc_5306_; 
v_reuseFailAlloc_5306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5306_, 0, v_a_5300_);
v___x_5305_ = v_reuseFailAlloc_5306_;
goto v_reusejp_5304_;
}
v_reusejp_5304_:
{
return v___x_5305_;
}
}
}
}
v___jp_5308_:
{
lean_object* v___x_5309_; lean_object* v___x_5310_; 
v___x_5309_ = lean_box(0);
v___x_5310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5310_, 0, v___x_5309_);
return v___x_5310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge___boxed(lean_object* v_u_5398_, lean_object* v_v_5399_, lean_object* v_k_5400_, lean_object* v_h_5401_, lean_object* v_a_5402_, lean_object* v_a_5403_, lean_object* v_a_5404_, lean_object* v_a_5405_, lean_object* v_a_5406_, lean_object* v_a_5407_, lean_object* v_a_5408_, lean_object* v_a_5409_, lean_object* v_a_5410_, lean_object* v_a_5411_, lean_object* v_a_5412_, lean_object* v_a_5413_){
_start:
{
lean_object* v_res_5414_; 
v_res_5414_ = l_Lean_Meta_Grind_Order_addEdge(v_u_5398_, v_v_5399_, v_k_5400_, v_h_5401_, v_a_5402_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
lean_dec(v_a_5412_);
lean_dec_ref(v_a_5411_);
lean_dec(v_a_5410_);
lean_dec_ref(v_a_5409_);
lean_dec(v_a_5408_);
lean_dec_ref(v_a_5407_);
lean_dec(v_a_5406_);
lean_dec_ref(v_a_5405_);
lean_dec(v_a_5404_);
lean_dec(v_a_5403_);
lean_dec(v_a_5402_);
return v_res_5414_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2(void){
_start:
{
lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; 
v___x_5421_ = lean_box(0);
v___x_5422_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1));
v___x_5423_ = l_Lean_mkConst(v___x_5422_, v___x_5421_);
return v___x_5423_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5(void){
_start:
{
lean_object* v_cls_5429_; lean_object* v___x_5430_; lean_object* v___x_5431_; 
v_cls_5429_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5430_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_5431_ = l_Lean_Name_append(v___x_5430_, v_cls_5429_);
return v___x_5431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(lean_object* v_c_5432_, lean_object* v_e_5433_, lean_object* v_he_5434_, lean_object* v_a_5435_, lean_object* v_a_5436_, lean_object* v_a_5437_, lean_object* v_a_5438_, lean_object* v_a_5439_, lean_object* v_a_5440_, lean_object* v_a_5441_, lean_object* v_a_5442_, lean_object* v_a_5443_, lean_object* v_a_5444_, lean_object* v_a_5445_){
_start:
{
lean_object* v___y_5448_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5454_; lean_object* v___y_5455_; lean_object* v___y_5456_; lean_object* v___y_5457_; lean_object* v___y_5458_; lean_object* v___y_5459_; lean_object* v___y_5460_; lean_object* v___y_5461_; lean_object* v___y_5462_; uint8_t v___y_5463_; lean_object* v_h_5467_; lean_object* v___y_5468_; lean_object* v___y_5469_; lean_object* v___y_5470_; lean_object* v___y_5471_; lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v___y_5474_; lean_object* v___y_5475_; lean_object* v___y_5476_; lean_object* v___y_5477_; lean_object* v___y_5478_; lean_object* v___y_5489_; lean_object* v___y_5490_; lean_object* v___y_5491_; lean_object* v___y_5492_; lean_object* v___y_5493_; lean_object* v___y_5494_; lean_object* v___y_5495_; lean_object* v___y_5496_; lean_object* v___y_5497_; lean_object* v___y_5498_; lean_object* v___y_5499_; lean_object* v_toCold_5507_; lean_object* v_options_5508_; uint8_t v_hasTrace_5509_; 
v_toCold_5507_ = lean_ctor_get(v_a_5444_, 0);
v_options_5508_ = lean_ctor_get(v_toCold_5507_, 2);
v_hasTrace_5509_ = lean_ctor_get_uint8(v_options_5508_, sizeof(void*)*1);
if (v_hasTrace_5509_ == 0)
{
v___y_5489_ = v_a_5435_;
v___y_5490_ = v_a_5436_;
v___y_5491_ = v_a_5437_;
v___y_5492_ = v_a_5438_;
v___y_5493_ = v_a_5439_;
v___y_5494_ = v_a_5440_;
v___y_5495_ = v_a_5441_;
v___y_5496_ = v_a_5442_;
v___y_5497_ = v_a_5443_;
v___y_5498_ = v_a_5444_;
v___y_5499_ = v_a_5445_;
goto v___jp_5488_;
}
else
{
lean_object* v_inheritedTraceOptions_5510_; lean_object* v_cls_5511_; lean_object* v___x_5512_; uint8_t v___x_5513_; 
v_inheritedTraceOptions_5510_ = lean_ctor_get(v_toCold_5507_, 11);
v_cls_5511_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5512_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_5513_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5510_, v_options_5508_, v___x_5512_);
if (v___x_5513_ == 0)
{
v___y_5489_ = v_a_5435_;
v___y_5490_ = v_a_5436_;
v___y_5491_ = v_a_5437_;
v___y_5492_ = v_a_5438_;
v___y_5493_ = v_a_5439_;
v___y_5494_ = v_a_5440_;
v___y_5495_ = v_a_5441_;
v___y_5496_ = v_a_5442_;
v___y_5497_ = v_a_5443_;
v___y_5498_ = v_a_5444_;
v___y_5499_ = v_a_5445_;
goto v___jp_5488_;
}
else
{
lean_object* v___x_5514_; 
v___x_5514_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_5432_, v_a_5435_, v_a_5436_, v_a_5444_);
if (lean_ptr_tag(v___x_5514_) == 0)
{
lean_object* v_a_5515_; lean_object* v___x_5516_; 
v_a_5515_ = lean_ctor_get(v___x_5514_, 0);
lean_inc(v_a_5515_);
lean_dec_ref_known(v___x_5514_, 1);
v___x_5516_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_5511_, v_a_5515_, v_a_5442_, v_a_5443_, v_a_5444_, v_a_5445_);
if (lean_ptr_tag(v___x_5516_) == 0)
{
lean_dec_ref_known(v___x_5516_, 1);
v___y_5489_ = v_a_5435_;
v___y_5490_ = v_a_5436_;
v___y_5491_ = v_a_5437_;
v___y_5492_ = v_a_5438_;
v___y_5493_ = v_a_5439_;
v___y_5494_ = v_a_5440_;
v___y_5495_ = v_a_5441_;
v___y_5496_ = v_a_5442_;
v___y_5497_ = v_a_5443_;
v___y_5498_ = v_a_5444_;
v___y_5499_ = v_a_5445_;
goto v___jp_5488_;
}
else
{
lean_dec_ref(v_he_5434_);
lean_dec_ref(v_e_5433_);
lean_dec_ref(v_c_5432_);
return v___x_5516_;
}
}
else
{
lean_object* v_a_5517_; lean_object* v___x_5519_; uint8_t v_isShared_5520_; uint8_t v_isSharedCheck_5524_; 
lean_dec_ref(v_he_5434_);
lean_dec_ref(v_e_5433_);
lean_dec_ref(v_c_5432_);
v_a_5517_ = lean_ctor_get(v___x_5514_, 0);
v_isSharedCheck_5524_ = !lean_is_exclusive(v___x_5514_);
if (v_isSharedCheck_5524_ == 0)
{
v___x_5519_ = v___x_5514_;
v_isShared_5520_ = v_isSharedCheck_5524_;
goto v_resetjp_5518_;
}
else
{
lean_inc(v_a_5517_);
lean_dec(v___x_5514_);
v___x_5519_ = lean_box(0);
v_isShared_5520_ = v_isSharedCheck_5524_;
goto v_resetjp_5518_;
}
v_resetjp_5518_:
{
lean_object* v___x_5522_; 
if (v_isShared_5520_ == 0)
{
v___x_5522_ = v___x_5519_;
goto v_reusejp_5521_;
}
else
{
lean_object* v_reuseFailAlloc_5523_; 
v_reuseFailAlloc_5523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5523_, 0, v_a_5517_);
v___x_5522_ = v_reuseFailAlloc_5523_;
goto v_reusejp_5521_;
}
v_reusejp_5521_:
{
return v___x_5522_;
}
}
}
}
}
v___jp_5447_:
{
lean_object* v___x_5464_; lean_object* v___x_5465_; 
v___x_5464_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5464_, 0, v___y_5451_);
lean_ctor_set_uint8(v___x_5464_, sizeof(void*)*1, v___y_5463_);
v___x_5465_ = l_Lean_Meta_Grind_Order_addEdge(v___y_5458_, v___y_5449_, v___x_5464_, v___y_5448_, v___y_5455_, v___y_5460_, v___y_5453_, v___y_5454_, v___y_5459_, v___y_5456_, v___y_5452_, v___y_5461_, v___y_5462_, v___y_5457_, v___y_5450_);
return v___x_5465_;
}
v___jp_5466_:
{
uint8_t v_kind_5479_; 
v_kind_5479_ = lean_ctor_get_uint8(v_c_5432_, sizeof(void*)*5);
if (v_kind_5479_ == 1)
{
lean_object* v_u_5480_; lean_object* v_v_5481_; lean_object* v_k_5482_; uint8_t v___x_5483_; 
v_u_5480_ = lean_ctor_get(v_c_5432_, 0);
lean_inc(v_u_5480_);
v_v_5481_ = lean_ctor_get(v_c_5432_, 1);
lean_inc(v_v_5481_);
v_k_5482_ = lean_ctor_get(v_c_5432_, 2);
lean_inc(v_k_5482_);
lean_dec_ref(v_c_5432_);
v___x_5483_ = 1;
v___y_5448_ = v_h_5467_;
v___y_5449_ = v_v_5481_;
v___y_5450_ = v___y_5478_;
v___y_5451_ = v_k_5482_;
v___y_5452_ = v___y_5474_;
v___y_5453_ = v___y_5470_;
v___y_5454_ = v___y_5471_;
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___y_5473_;
v___y_5457_ = v___y_5477_;
v___y_5458_ = v_u_5480_;
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___y_5469_;
v___y_5461_ = v___y_5475_;
v___y_5462_ = v___y_5476_;
v___y_5463_ = v___x_5483_;
goto v___jp_5447_;
}
else
{
lean_object* v_u_5484_; lean_object* v_v_5485_; lean_object* v_k_5486_; uint8_t v___x_5487_; 
v_u_5484_ = lean_ctor_get(v_c_5432_, 0);
lean_inc(v_u_5484_);
v_v_5485_ = lean_ctor_get(v_c_5432_, 1);
lean_inc(v_v_5485_);
v_k_5486_ = lean_ctor_get(v_c_5432_, 2);
lean_inc(v_k_5486_);
lean_dec_ref(v_c_5432_);
v___x_5487_ = 0;
v___y_5448_ = v_h_5467_;
v___y_5449_ = v_v_5485_;
v___y_5450_ = v___y_5478_;
v___y_5451_ = v_k_5486_;
v___y_5452_ = v___y_5474_;
v___y_5453_ = v___y_5470_;
v___y_5454_ = v___y_5471_;
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___y_5473_;
v___y_5457_ = v___y_5477_;
v___y_5458_ = v_u_5484_;
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___y_5469_;
v___y_5461_ = v___y_5475_;
v___y_5462_ = v___y_5476_;
v___y_5463_ = v___x_5487_;
goto v___jp_5447_;
}
}
v___jp_5488_:
{
lean_object* v_h_x3f_5500_; 
v_h_x3f_5500_ = lean_ctor_get(v_c_5432_, 4);
if (lean_obj_tag(v_h_x3f_5500_) == 1)
{
lean_object* v_e_5501_; lean_object* v_val_5502_; lean_object* v___x_5503_; lean_object* v___x_5504_; lean_object* v___x_5505_; 
v_e_5501_ = lean_ctor_get(v_c_5432_, 3);
v_val_5502_ = lean_ctor_get(v_h_x3f_5500_, 0);
v___x_5503_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2);
lean_inc_ref(v_e_5433_);
v___x_5504_ = l_Lean_Meta_mkOfEqTrueCore(v_e_5433_, v_he_5434_);
lean_inc(v_val_5502_);
lean_inc_ref(v_e_5501_);
v___x_5505_ = l_Lean_mkApp4(v___x_5503_, v_e_5433_, v_e_5501_, v_val_5502_, v___x_5504_);
v_h_5467_ = v___x_5505_;
v___y_5468_ = v___y_5489_;
v___y_5469_ = v___y_5490_;
v___y_5470_ = v___y_5491_;
v___y_5471_ = v___y_5492_;
v___y_5472_ = v___y_5493_;
v___y_5473_ = v___y_5494_;
v___y_5474_ = v___y_5495_;
v___y_5475_ = v___y_5496_;
v___y_5476_ = v___y_5497_;
v___y_5477_ = v___y_5498_;
v___y_5478_ = v___y_5499_;
goto v___jp_5466_;
}
else
{
lean_object* v___x_5506_; 
v___x_5506_ = l_Lean_Meta_mkOfEqTrueCore(v_e_5433_, v_he_5434_);
v_h_5467_ = v___x_5506_;
v___y_5468_ = v___y_5489_;
v___y_5469_ = v___y_5490_;
v___y_5470_ = v___y_5491_;
v___y_5471_ = v___y_5492_;
v___y_5472_ = v___y_5493_;
v___y_5473_ = v___y_5494_;
v___y_5474_ = v___y_5495_;
v___y_5475_ = v___y_5496_;
v___y_5476_ = v___y_5497_;
v___y_5477_ = v___y_5498_;
v___y_5478_ = v___y_5499_;
goto v___jp_5466_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___boxed(lean_object* v_c_5525_, lean_object* v_e_5526_, lean_object* v_he_5527_, lean_object* v_a_5528_, lean_object* v_a_5529_, lean_object* v_a_5530_, lean_object* v_a_5531_, lean_object* v_a_5532_, lean_object* v_a_5533_, lean_object* v_a_5534_, lean_object* v_a_5535_, lean_object* v_a_5536_, lean_object* v_a_5537_, lean_object* v_a_5538_, lean_object* v_a_5539_){
_start:
{
lean_object* v_res_5540_; 
v_res_5540_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_c_5525_, v_e_5526_, v_he_5527_, v_a_5528_, v_a_5529_, v_a_5530_, v_a_5531_, v_a_5532_, v_a_5533_, v_a_5534_, v_a_5535_, v_a_5536_, v_a_5537_, v_a_5538_);
lean_dec(v_a_5538_);
lean_dec_ref(v_a_5537_);
lean_dec(v_a_5536_);
lean_dec_ref(v_a_5535_);
lean_dec(v_a_5534_);
lean_dec_ref(v_a_5533_);
lean_dec(v_a_5532_);
lean_dec_ref(v_a_5531_);
lean_dec(v_a_5530_);
lean_dec(v_a_5529_);
lean_dec(v_a_5528_);
return v_res_5540_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2(void){
_start:
{
lean_object* v___x_5547_; lean_object* v___x_5548_; lean_object* v___x_5549_; 
v___x_5547_ = lean_box(0);
v___x_5548_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1));
v___x_5549_ = l_Lean_mkConst(v___x_5548_, v___x_5547_);
return v___x_5549_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3(void){
_start:
{
lean_object* v___x_5550_; lean_object* v___x_5551_; 
v___x_5550_ = lean_unsigned_to_nat(1u);
v___x_5551_ = lean_nat_to_int(v___x_5550_);
return v___x_5551_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7(void){
_start:
{
lean_object* v___x_5557_; lean_object* v___x_5558_; 
v___x_5557_ = lean_unsigned_to_nat(0u);
v___x_5558_ = l_Lean_Level_ofNat(v___x_5557_);
return v___x_5558_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8(void){
_start:
{
lean_object* v___x_5559_; lean_object* v___x_5560_; lean_object* v___x_5561_; 
v___x_5559_ = lean_box(0);
v___x_5560_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7);
v___x_5561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5561_, 0, v___x_5560_);
lean_ctor_set(v___x_5561_, 1, v___x_5559_);
return v___x_5561_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9(void){
_start:
{
lean_object* v___x_5562_; lean_object* v___x_5563_; lean_object* v___x_5564_; 
v___x_5562_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8);
v___x_5563_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6));
v___x_5564_ = l_Lean_Expr_const___override(v___x_5563_, v___x_5562_);
return v___x_5564_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12(void){
_start:
{
lean_object* v___x_5568_; lean_object* v___x_5569_; lean_object* v___x_5570_; 
v___x_5568_ = lean_box(0);
v___x_5569_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__11));
v___x_5570_ = l_Lean_Expr_const___override(v___x_5569_, v___x_5568_);
return v___x_5570_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15(void){
_start:
{
lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; 
v___x_5575_ = lean_box(0);
v___x_5576_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14));
v___x_5577_ = l_Lean_Expr_const___override(v___x_5576_, v___x_5575_);
return v___x_5577_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28(void){
_start:
{
lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; 
v___x_5614_ = lean_box(0);
v___x_5615_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27));
v___x_5616_ = l_Lean_mkConst(v___x_5615_, v___x_5614_);
return v___x_5616_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30(void){
_start:
{
lean_object* v___x_5618_; lean_object* v___x_5619_; 
v___x_5618_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__29));
v___x_5619_ = l_Lean_stringToMessageData(v___x_5618_);
return v___x_5619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(lean_object* v_c_5620_, lean_object* v_e_5621_, lean_object* v_he_5622_, lean_object* v_a_5623_, lean_object* v_a_5624_, lean_object* v_a_5625_, lean_object* v_a_5626_, lean_object* v_a_5627_, lean_object* v_a_5628_, lean_object* v_a_5629_, lean_object* v_a_5630_, lean_object* v_a_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_){
_start:
{
lean_object* v___y_5636_; lean_object* v___y_5637_; lean_object* v_k_x27_5638_; lean_object* v_h_5639_; uint8_t v_strict_5640_; lean_object* v___y_5641_; lean_object* v___y_5642_; lean_object* v___y_5643_; lean_object* v___y_5644_; lean_object* v___y_5645_; lean_object* v___y_5646_; lean_object* v___y_5647_; lean_object* v___y_5648_; lean_object* v___y_5649_; lean_object* v___y_5650_; lean_object* v___y_5651_; lean_object* v___y_5655_; lean_object* v___y_5656_; lean_object* v___y_5657_; lean_object* v___y_5658_; lean_object* v___y_5659_; lean_object* v___y_5660_; lean_object* v___y_5661_; lean_object* v___y_5662_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5666_; lean_object* v___y_5667_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5673_; lean_object* v___y_5674_; lean_object* v___y_5675_; lean_object* v___y_5679_; lean_object* v___y_5680_; lean_object* v___y_5681_; lean_object* v___y_5682_; lean_object* v___y_5683_; lean_object* v___y_5684_; lean_object* v___y_5685_; lean_object* v___y_5686_; lean_object* v___y_5687_; lean_object* v___y_5688_; lean_object* v___y_5689_; lean_object* v___y_5690_; lean_object* v___y_5691_; lean_object* v___y_5692_; lean_object* v___y_5693_; lean_object* v___y_5694_; lean_object* v___y_5695_; uint8_t v___y_5696_; lean_object* v___x_5742_; 
v___x_5742_ = l_Lean_Meta_Grind_Order_isLinearPreorder(v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_, v_a_5627_, v_a_5628_, v_a_5629_, v_a_5630_, v_a_5631_, v_a_5632_, v_a_5633_);
if (lean_ptr_tag(v___x_5742_) == 0)
{
lean_object* v_a_5743_; lean_object* v___x_5745_; uint8_t v_isShared_5746_; uint8_t v_isSharedCheck_6065_; 
v_a_5743_ = lean_ctor_get(v___x_5742_, 0);
v_isSharedCheck_6065_ = !lean_is_exclusive(v___x_5742_);
if (v_isSharedCheck_6065_ == 0)
{
v___x_5745_ = v___x_5742_;
v_isShared_5746_ = v_isSharedCheck_6065_;
goto v_resetjp_5744_;
}
else
{
lean_inc(v_a_5743_);
lean_dec(v___x_5742_);
v___x_5745_ = lean_box(0);
v_isShared_5746_ = v_isSharedCheck_6065_;
goto v_resetjp_5744_;
}
v_resetjp_5744_:
{
lean_object* v___y_5748_; lean_object* v___y_5749_; lean_object* v___y_5750_; lean_object* v___y_5751_; lean_object* v___y_5752_; lean_object* v___y_5753_; lean_object* v___y_5754_; lean_object* v___y_5755_; lean_object* v___y_5756_; lean_object* v___y_5757_; lean_object* v___y_5758_; lean_object* v___y_5759_; lean_object* v___y_5760_; lean_object* v___y_5761_; lean_object* v___y_5762_; lean_object* v___y_5763_; uint8_t v___y_5764_; lean_object* v___y_5765_; lean_object* v___y_5766_; lean_object* v___y_5767_; lean_object* v___y_5768_; lean_object* v___y_5774_; lean_object* v___y_5775_; lean_object* v___y_5776_; lean_object* v___y_5777_; lean_object* v___y_5778_; lean_object* v___y_5779_; lean_object* v___y_5780_; lean_object* v___y_5781_; lean_object* v___y_5782_; lean_object* v___y_5783_; lean_object* v___y_5784_; lean_object* v___y_5785_; lean_object* v___y_5786_; lean_object* v___y_5787_; lean_object* v___y_5788_; uint8_t v___y_5789_; lean_object* v___y_5790_; lean_object* v___y_5791_; lean_object* v___y_5792_; lean_object* v___y_5793_; lean_object* v___y_5806_; lean_object* v___y_5807_; lean_object* v___y_5808_; lean_object* v___y_5809_; lean_object* v___y_5810_; lean_object* v___y_5811_; lean_object* v___y_5812_; lean_object* v___y_5813_; lean_object* v___y_5814_; lean_object* v___y_5815_; lean_object* v___y_5816_; lean_object* v___y_5817_; uint8_t v___y_5818_; lean_object* v___y_5819_; lean_object* v___y_5820_; lean_object* v___y_5821_; lean_object* v___y_5822_; lean_object* v_h_5865_; lean_object* v___y_5866_; lean_object* v___y_5867_; lean_object* v___y_5868_; lean_object* v___y_5869_; lean_object* v___y_5870_; lean_object* v___y_5871_; lean_object* v___y_5872_; lean_object* v___y_5873_; lean_object* v___y_5874_; lean_object* v___y_5875_; lean_object* v___y_5876_; lean_object* v___y_6022_; lean_object* v___y_6023_; lean_object* v___y_6024_; lean_object* v___y_6025_; lean_object* v___y_6026_; lean_object* v___y_6027_; lean_object* v___y_6028_; lean_object* v___y_6029_; lean_object* v___y_6030_; lean_object* v___y_6031_; lean_object* v___y_6032_; uint8_t v___x_6040_; 
v___x_6040_ = lean_unbox(v_a_5743_);
if (v___x_6040_ == 0)
{
lean_object* v___x_6041_; lean_object* v___x_6043_; 
lean_dec(v_a_5743_);
lean_dec_ref(v_he_5622_);
lean_dec_ref(v_e_5621_);
lean_dec_ref(v_c_5620_);
v___x_6041_ = lean_box(0);
if (v_isShared_5746_ == 0)
{
lean_ctor_set(v___x_5745_, 0, v___x_6041_);
v___x_6043_ = v___x_5745_;
goto v_reusejp_6042_;
}
else
{
lean_object* v_reuseFailAlloc_6044_; 
v_reuseFailAlloc_6044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6044_, 0, v___x_6041_);
v___x_6043_ = v_reuseFailAlloc_6044_;
goto v_reusejp_6042_;
}
v_reusejp_6042_:
{
return v___x_6043_;
}
}
else
{
lean_object* v_toCold_6045_; lean_object* v_options_6046_; uint8_t v_hasTrace_6047_; 
lean_del_object(v___x_5745_);
v_toCold_6045_ = lean_ctor_get(v_a_5632_, 0);
v_options_6046_ = lean_ctor_get(v_toCold_6045_, 2);
v_hasTrace_6047_ = lean_ctor_get_uint8(v_options_6046_, sizeof(void*)*1);
if (v_hasTrace_6047_ == 0)
{
v___y_6022_ = v_a_5623_;
v___y_6023_ = v_a_5624_;
v___y_6024_ = v_a_5625_;
v___y_6025_ = v_a_5626_;
v___y_6026_ = v_a_5627_;
v___y_6027_ = v_a_5628_;
v___y_6028_ = v_a_5629_;
v___y_6029_ = v_a_5630_;
v___y_6030_ = v_a_5631_;
v___y_6031_ = v_a_5632_;
v___y_6032_ = v_a_5633_;
goto v___jp_6021_;
}
else
{
lean_object* v_inheritedTraceOptions_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; uint8_t v___x_6051_; 
v_inheritedTraceOptions_6048_ = lean_ctor_get(v_toCold_6045_, 11);
v___x_6049_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_6050_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_6051_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6048_, v_options_6046_, v___x_6050_);
if (v___x_6051_ == 0)
{
v___y_6022_ = v_a_5623_;
v___y_6023_ = v_a_5624_;
v___y_6024_ = v_a_5625_;
v___y_6025_ = v_a_5626_;
v___y_6026_ = v_a_5627_;
v___y_6027_ = v_a_5628_;
v___y_6028_ = v_a_5629_;
v___y_6029_ = v_a_5630_;
v___y_6030_ = v_a_5631_;
v___y_6031_ = v_a_5632_;
v___y_6032_ = v_a_5633_;
goto v___jp_6021_;
}
else
{
lean_object* v___x_6052_; 
v___x_6052_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_5620_, v_a_5623_, v_a_5624_, v_a_5632_);
if (lean_ptr_tag(v___x_6052_) == 0)
{
lean_object* v_a_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; 
v_a_6053_ = lean_ctor_get(v___x_6052_, 0);
lean_inc(v_a_6053_);
lean_dec_ref_known(v___x_6052_, 1);
v___x_6054_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30);
v___x_6055_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6055_, 0, v___x_6054_);
lean_ctor_set(v___x_6055_, 1, v_a_6053_);
v___x_6056_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_6049_, v___x_6055_, v_a_5630_, v_a_5631_, v_a_5632_, v_a_5633_);
if (lean_ptr_tag(v___x_6056_) == 0)
{
lean_dec_ref_known(v___x_6056_, 1);
v___y_6022_ = v_a_5623_;
v___y_6023_ = v_a_5624_;
v___y_6024_ = v_a_5625_;
v___y_6025_ = v_a_5626_;
v___y_6026_ = v_a_5627_;
v___y_6027_ = v_a_5628_;
v___y_6028_ = v_a_5629_;
v___y_6029_ = v_a_5630_;
v___y_6030_ = v_a_5631_;
v___y_6031_ = v_a_5632_;
v___y_6032_ = v_a_5633_;
goto v___jp_6021_;
}
else
{
lean_dec(v_a_5743_);
lean_dec_ref(v_he_5622_);
lean_dec_ref(v_e_5621_);
lean_dec_ref(v_c_5620_);
return v___x_6056_;
}
}
else
{
lean_object* v_a_6057_; lean_object* v___x_6059_; uint8_t v_isShared_6060_; uint8_t v_isSharedCheck_6064_; 
lean_dec(v_a_5743_);
lean_dec_ref(v_he_5622_);
lean_dec_ref(v_e_5621_);
lean_dec_ref(v_c_5620_);
v_a_6057_ = lean_ctor_get(v___x_6052_, 0);
v_isSharedCheck_6064_ = !lean_is_exclusive(v___x_6052_);
if (v_isSharedCheck_6064_ == 0)
{
v___x_6059_ = v___x_6052_;
v_isShared_6060_ = v_isSharedCheck_6064_;
goto v_resetjp_6058_;
}
else
{
lean_inc(v_a_6057_);
lean_dec(v___x_6052_);
v___x_6059_ = lean_box(0);
v_isShared_6060_ = v_isSharedCheck_6064_;
goto v_resetjp_6058_;
}
v_resetjp_6058_:
{
lean_object* v___x_6062_; 
if (v_isShared_6060_ == 0)
{
v___x_6062_ = v___x_6059_;
goto v_reusejp_6061_;
}
else
{
lean_object* v_reuseFailAlloc_6063_; 
v_reuseFailAlloc_6063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6063_, 0, v_a_6057_);
v___x_6062_ = v_reuseFailAlloc_6063_;
goto v_reusejp_6061_;
}
v_reusejp_6061_:
{
return v___x_6062_;
}
}
}
}
}
}
v___jp_5747_:
{
lean_object* v___x_5769_; lean_object* v___x_5770_; 
v___x_5769_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_5768_);
v___x_5770_ = l_Lean_mkApp6(v___y_5750_, v___y_5759_, v___y_5748_, v___y_5761_, v___y_5768_, v___x_5769_, v___y_5751_);
if (v___y_5764_ == 0)
{
uint8_t v___x_5771_; 
v___x_5771_ = lean_unbox(v_a_5743_);
lean_dec(v_a_5743_);
v___y_5679_ = v___y_5749_;
v___y_5680_ = v___x_5770_;
v___y_5681_ = v___y_5752_;
v___y_5682_ = v___y_5753_;
v___y_5683_ = v___y_5754_;
v___y_5684_ = v___y_5755_;
v___y_5685_ = v___y_5768_;
v___y_5686_ = v___y_5756_;
v___y_5687_ = v___y_5757_;
v___y_5688_ = v___y_5758_;
v___y_5689_ = v___x_5769_;
v___y_5690_ = v___y_5760_;
v___y_5691_ = v___y_5763_;
v___y_5692_ = v___y_5762_;
v___y_5693_ = v___y_5767_;
v___y_5694_ = v___y_5766_;
v___y_5695_ = v___y_5765_;
v___y_5696_ = v___x_5771_;
goto v___jp_5678_;
}
else
{
uint8_t v___x_5772_; 
lean_dec(v_a_5743_);
v___x_5772_ = 0;
v___y_5679_ = v___y_5749_;
v___y_5680_ = v___x_5770_;
v___y_5681_ = v___y_5752_;
v___y_5682_ = v___y_5753_;
v___y_5683_ = v___y_5754_;
v___y_5684_ = v___y_5755_;
v___y_5685_ = v___y_5768_;
v___y_5686_ = v___y_5756_;
v___y_5687_ = v___y_5757_;
v___y_5688_ = v___y_5758_;
v___y_5689_ = v___x_5769_;
v___y_5690_ = v___y_5760_;
v___y_5691_ = v___y_5763_;
v___y_5692_ = v___y_5762_;
v___y_5693_ = v___y_5767_;
v___y_5694_ = v___y_5766_;
v___y_5695_ = v___y_5765_;
v___y_5696_ = v___x_5772_;
goto v___jp_5678_;
}
}
v___jp_5773_:
{
lean_object* v___x_5794_; uint8_t v___x_5795_; 
v___x_5794_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5795_ = lean_int_dec_le(v___x_5794_, v___y_5781_);
if (v___x_5795_ == 0)
{
lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; 
v___x_5796_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5797_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5798_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5799_ = lean_int_neg(v___y_5781_);
v___x_5800_ = l_Int_toNat(v___x_5799_);
lean_dec(v___x_5799_);
v___x_5801_ = l_Lean_instToExprInt_mkNat(v___x_5800_);
v___x_5802_ = l_Lean_mkApp3(v___x_5796_, v___x_5797_, v___x_5798_, v___x_5801_);
v___y_5748_ = v___y_5774_;
v___y_5749_ = v___y_5775_;
v___y_5750_ = v___y_5776_;
v___y_5751_ = v___y_5777_;
v___y_5752_ = v___y_5778_;
v___y_5753_ = v___y_5779_;
v___y_5754_ = v___y_5780_;
v___y_5755_ = v___y_5781_;
v___y_5756_ = v___y_5782_;
v___y_5757_ = v___y_5783_;
v___y_5758_ = v___y_5784_;
v___y_5759_ = v___y_5785_;
v___y_5760_ = v___y_5786_;
v___y_5761_ = v___y_5793_;
v___y_5762_ = v___y_5788_;
v___y_5763_ = v___y_5787_;
v___y_5764_ = v___y_5789_;
v___y_5765_ = v___y_5792_;
v___y_5766_ = v___y_5791_;
v___y_5767_ = v___y_5790_;
v___y_5768_ = v___x_5802_;
goto v___jp_5747_;
}
else
{
lean_object* v___x_5803_; lean_object* v___x_5804_; 
v___x_5803_ = l_Int_toNat(v___y_5781_);
v___x_5804_ = l_Lean_instToExprInt_mkNat(v___x_5803_);
v___y_5748_ = v___y_5774_;
v___y_5749_ = v___y_5775_;
v___y_5750_ = v___y_5776_;
v___y_5751_ = v___y_5777_;
v___y_5752_ = v___y_5778_;
v___y_5753_ = v___y_5779_;
v___y_5754_ = v___y_5780_;
v___y_5755_ = v___y_5781_;
v___y_5756_ = v___y_5782_;
v___y_5757_ = v___y_5783_;
v___y_5758_ = v___y_5784_;
v___y_5759_ = v___y_5785_;
v___y_5760_ = v___y_5786_;
v___y_5761_ = v___y_5793_;
v___y_5762_ = v___y_5788_;
v___y_5763_ = v___y_5787_;
v___y_5764_ = v___y_5789_;
v___y_5765_ = v___y_5792_;
v___y_5766_ = v___y_5791_;
v___y_5767_ = v___y_5790_;
v___y_5768_ = v___x_5804_;
goto v___jp_5747_;
}
}
v___jp_5805_:
{
lean_object* v___x_5823_; 
lean_inc(v___y_5822_);
v___x_5823_ = l_Lean_Meta_Grind_Order_mkLinearOrdRingPrefix(v___y_5822_, v___y_5809_, v___y_5811_, v___y_5820_, v___y_5816_, v___y_5808_, v___y_5821_, v___y_5817_, v___y_5814_, v___y_5813_, v___y_5812_, v___y_5810_);
if (lean_ptr_tag(v___x_5823_) == 0)
{
lean_object* v_a_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; 
v_a_5824_ = lean_ctor_get(v___x_5823_, 0);
lean_inc(v_a_5824_);
lean_dec_ref_known(v___x_5823_, 1);
v___x_5825_ = lean_int_neg(v___y_5815_);
v___x_5826_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5806_, v___y_5809_, v___y_5811_, v___y_5812_);
if (lean_ptr_tag(v___x_5826_) == 0)
{
lean_object* v_a_5827_; lean_object* v___x_5828_; 
v_a_5827_ = lean_ctor_get(v___x_5826_, 0);
lean_inc(v_a_5827_);
lean_dec_ref_known(v___x_5826_, 1);
v___x_5828_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5819_, v___y_5809_, v___y_5811_, v___y_5812_);
if (lean_ptr_tag(v___x_5828_) == 0)
{
lean_object* v_a_5829_; lean_object* v___x_5830_; uint8_t v___x_5831_; 
v_a_5829_ = lean_ctor_get(v___x_5828_, 0);
lean_inc(v_a_5829_);
lean_dec_ref_known(v___x_5828_, 1);
v___x_5830_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5831_ = lean_int_dec_le(v___x_5830_, v___y_5815_);
if (v___x_5831_ == 0)
{
lean_object* v___x_5832_; lean_object* v___x_5833_; lean_object* v___x_5834_; lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; 
lean_dec(v___y_5815_);
v___x_5832_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5833_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5834_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5835_ = l_Int_toNat(v___x_5825_);
v___x_5836_ = l_Lean_instToExprInt_mkNat(v___x_5835_);
v___x_5837_ = l_Lean_mkApp3(v___x_5832_, v___x_5833_, v___x_5834_, v___x_5836_);
v___y_5774_ = v_a_5829_;
v___y_5775_ = v___y_5806_;
v___y_5776_ = v_a_5824_;
v___y_5777_ = v___y_5807_;
v___y_5778_ = v___y_5808_;
v___y_5779_ = v___y_5809_;
v___y_5780_ = v___y_5810_;
v___y_5781_ = v___x_5825_;
v___y_5782_ = v___y_5811_;
v___y_5783_ = v___y_5812_;
v___y_5784_ = v___y_5813_;
v___y_5785_ = v_a_5827_;
v___y_5786_ = v___y_5814_;
v___y_5787_ = v___y_5816_;
v___y_5788_ = v___y_5817_;
v___y_5789_ = v___y_5818_;
v___y_5790_ = v___y_5819_;
v___y_5791_ = v___y_5820_;
v___y_5792_ = v___y_5821_;
v___y_5793_ = v___x_5837_;
goto v___jp_5773_;
}
else
{
lean_object* v___x_5838_; lean_object* v___x_5839_; 
v___x_5838_ = l_Int_toNat(v___y_5815_);
lean_dec(v___y_5815_);
v___x_5839_ = l_Lean_instToExprInt_mkNat(v___x_5838_);
v___y_5774_ = v_a_5829_;
v___y_5775_ = v___y_5806_;
v___y_5776_ = v_a_5824_;
v___y_5777_ = v___y_5807_;
v___y_5778_ = v___y_5808_;
v___y_5779_ = v___y_5809_;
v___y_5780_ = v___y_5810_;
v___y_5781_ = v___x_5825_;
v___y_5782_ = v___y_5811_;
v___y_5783_ = v___y_5812_;
v___y_5784_ = v___y_5813_;
v___y_5785_ = v_a_5827_;
v___y_5786_ = v___y_5814_;
v___y_5787_ = v___y_5816_;
v___y_5788_ = v___y_5817_;
v___y_5789_ = v___y_5818_;
v___y_5790_ = v___y_5819_;
v___y_5791_ = v___y_5820_;
v___y_5792_ = v___y_5821_;
v___y_5793_ = v___x_5839_;
goto v___jp_5773_;
}
}
else
{
lean_object* v_a_5840_; lean_object* v___x_5842_; uint8_t v_isShared_5843_; uint8_t v_isSharedCheck_5847_; 
lean_dec(v_a_5827_);
lean_dec(v___x_5825_);
lean_dec(v_a_5824_);
lean_dec(v___y_5819_);
lean_dec(v___y_5815_);
lean_dec_ref(v___y_5807_);
lean_dec(v___y_5806_);
lean_dec(v_a_5743_);
v_a_5840_ = lean_ctor_get(v___x_5828_, 0);
v_isSharedCheck_5847_ = !lean_is_exclusive(v___x_5828_);
if (v_isSharedCheck_5847_ == 0)
{
v___x_5842_ = v___x_5828_;
v_isShared_5843_ = v_isSharedCheck_5847_;
goto v_resetjp_5841_;
}
else
{
lean_inc(v_a_5840_);
lean_dec(v___x_5828_);
v___x_5842_ = lean_box(0);
v_isShared_5843_ = v_isSharedCheck_5847_;
goto v_resetjp_5841_;
}
v_resetjp_5841_:
{
lean_object* v___x_5845_; 
if (v_isShared_5843_ == 0)
{
v___x_5845_ = v___x_5842_;
goto v_reusejp_5844_;
}
else
{
lean_object* v_reuseFailAlloc_5846_; 
v_reuseFailAlloc_5846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5846_, 0, v_a_5840_);
v___x_5845_ = v_reuseFailAlloc_5846_;
goto v_reusejp_5844_;
}
v_reusejp_5844_:
{
return v___x_5845_;
}
}
}
}
else
{
lean_object* v_a_5848_; lean_object* v___x_5850_; uint8_t v_isShared_5851_; uint8_t v_isSharedCheck_5855_; 
lean_dec(v___x_5825_);
lean_dec(v_a_5824_);
lean_dec(v___y_5819_);
lean_dec(v___y_5815_);
lean_dec_ref(v___y_5807_);
lean_dec(v___y_5806_);
lean_dec(v_a_5743_);
v_a_5848_ = lean_ctor_get(v___x_5826_, 0);
v_isSharedCheck_5855_ = !lean_is_exclusive(v___x_5826_);
if (v_isSharedCheck_5855_ == 0)
{
v___x_5850_ = v___x_5826_;
v_isShared_5851_ = v_isSharedCheck_5855_;
goto v_resetjp_5849_;
}
else
{
lean_inc(v_a_5848_);
lean_dec(v___x_5826_);
v___x_5850_ = lean_box(0);
v_isShared_5851_ = v_isSharedCheck_5855_;
goto v_resetjp_5849_;
}
v_resetjp_5849_:
{
lean_object* v___x_5853_; 
if (v_isShared_5851_ == 0)
{
v___x_5853_ = v___x_5850_;
goto v_reusejp_5852_;
}
else
{
lean_object* v_reuseFailAlloc_5854_; 
v_reuseFailAlloc_5854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5854_, 0, v_a_5848_);
v___x_5853_ = v_reuseFailAlloc_5854_;
goto v_reusejp_5852_;
}
v_reusejp_5852_:
{
return v___x_5853_;
}
}
}
}
else
{
lean_object* v_a_5856_; lean_object* v___x_5858_; uint8_t v_isShared_5859_; uint8_t v_isSharedCheck_5863_; 
lean_dec(v___y_5819_);
lean_dec(v___y_5815_);
lean_dec_ref(v___y_5807_);
lean_dec(v___y_5806_);
lean_dec(v_a_5743_);
v_a_5856_ = lean_ctor_get(v___x_5823_, 0);
v_isSharedCheck_5863_ = !lean_is_exclusive(v___x_5823_);
if (v_isSharedCheck_5863_ == 0)
{
v___x_5858_ = v___x_5823_;
v_isShared_5859_ = v_isSharedCheck_5863_;
goto v_resetjp_5857_;
}
else
{
lean_inc(v_a_5856_);
lean_dec(v___x_5823_);
v___x_5858_ = lean_box(0);
v_isShared_5859_ = v_isSharedCheck_5863_;
goto v_resetjp_5857_;
}
v_resetjp_5857_:
{
lean_object* v___x_5861_; 
if (v_isShared_5859_ == 0)
{
v___x_5861_ = v___x_5858_;
goto v_reusejp_5860_;
}
else
{
lean_object* v_reuseFailAlloc_5862_; 
v_reuseFailAlloc_5862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5862_, 0, v_a_5856_);
v___x_5861_ = v_reuseFailAlloc_5862_;
goto v_reusejp_5860_;
}
v_reusejp_5860_:
{
return v___x_5861_;
}
}
}
}
v___jp_5864_:
{
lean_object* v___x_5877_; 
v___x_5877_ = l_Lean_Meta_Grind_Order_isRing(v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
if (lean_ptr_tag(v___x_5877_) == 0)
{
lean_object* v_a_5878_; uint8_t v___x_5879_; 
v_a_5878_ = lean_ctor_get(v___x_5877_, 0);
lean_inc(v_a_5878_);
lean_dec_ref_known(v___x_5877_, 1);
v___x_5879_ = lean_unbox(v_a_5878_);
if (v___x_5879_ == 0)
{
uint8_t v_kind_5880_; 
v_kind_5880_ = lean_ctor_get_uint8(v_c_5620_, sizeof(void*)*5);
if (v_kind_5880_ == 1)
{
lean_object* v_u_5881_; lean_object* v_v_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; 
lean_dec(v_a_5743_);
v_u_5881_ = lean_ctor_get(v_c_5620_, 0);
lean_inc(v_u_5881_);
v_v_5882_ = lean_ctor_get(v_c_5620_, 1);
lean_inc(v_v_5882_);
lean_dec_ref(v_c_5620_);
v___x_5883_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17));
v___x_5884_ = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_5883_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
if (lean_ptr_tag(v___x_5884_) == 0)
{
lean_object* v_a_5885_; lean_object* v___x_5886_; 
v_a_5885_ = lean_ctor_get(v___x_5884_, 0);
lean_inc(v_a_5885_);
lean_dec_ref_known(v___x_5884_, 1);
v___x_5886_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5881_, v___y_5866_, v___y_5867_, v___y_5875_);
if (lean_ptr_tag(v___x_5886_) == 0)
{
lean_object* v_a_5887_; lean_object* v___x_5888_; 
v_a_5887_ = lean_ctor_get(v___x_5886_, 0);
lean_inc(v_a_5887_);
lean_dec_ref_known(v___x_5886_, 1);
v___x_5888_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5882_, v___y_5866_, v___y_5867_, v___y_5875_);
if (lean_ptr_tag(v___x_5888_) == 0)
{
lean_object* v_a_5889_; lean_object* v___x_5890_; lean_object* v___x_5891_; lean_object* v___x_5892_; uint8_t v___x_5893_; lean_object* v___x_5894_; 
v_a_5889_ = lean_ctor_get(v___x_5888_, 0);
lean_inc(v_a_5889_);
lean_dec_ref_known(v___x_5888_, 1);
v___x_5890_ = l_Lean_mkApp3(v_a_5885_, v_a_5887_, v_a_5889_, v_h_5865_);
v___x_5891_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5892_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5892_, 0, v___x_5891_);
v___x_5893_ = lean_unbox(v_a_5878_);
lean_dec(v_a_5878_);
lean_ctor_set_uint8(v___x_5892_, sizeof(void*)*1, v___x_5893_);
v___x_5894_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5882_, v_u_5881_, v___x_5892_, v___x_5890_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
return v___x_5894_;
}
else
{
lean_object* v_a_5895_; lean_object* v___x_5897_; uint8_t v_isShared_5898_; uint8_t v_isSharedCheck_5902_; 
lean_dec(v_a_5887_);
lean_dec(v_a_5885_);
lean_dec(v_v_5882_);
lean_dec(v_u_5881_);
lean_dec(v_a_5878_);
lean_dec_ref(v_h_5865_);
v_a_5895_ = lean_ctor_get(v___x_5888_, 0);
v_isSharedCheck_5902_ = !lean_is_exclusive(v___x_5888_);
if (v_isSharedCheck_5902_ == 0)
{
v___x_5897_ = v___x_5888_;
v_isShared_5898_ = v_isSharedCheck_5902_;
goto v_resetjp_5896_;
}
else
{
lean_inc(v_a_5895_);
lean_dec(v___x_5888_);
v___x_5897_ = lean_box(0);
v_isShared_5898_ = v_isSharedCheck_5902_;
goto v_resetjp_5896_;
}
v_resetjp_5896_:
{
lean_object* v___x_5900_; 
if (v_isShared_5898_ == 0)
{
v___x_5900_ = v___x_5897_;
goto v_reusejp_5899_;
}
else
{
lean_object* v_reuseFailAlloc_5901_; 
v_reuseFailAlloc_5901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5901_, 0, v_a_5895_);
v___x_5900_ = v_reuseFailAlloc_5901_;
goto v_reusejp_5899_;
}
v_reusejp_5899_:
{
return v___x_5900_;
}
}
}
}
else
{
lean_object* v_a_5903_; lean_object* v___x_5905_; uint8_t v_isShared_5906_; uint8_t v_isSharedCheck_5910_; 
lean_dec(v_a_5885_);
lean_dec(v_v_5882_);
lean_dec(v_u_5881_);
lean_dec(v_a_5878_);
lean_dec_ref(v_h_5865_);
v_a_5903_ = lean_ctor_get(v___x_5886_, 0);
v_isSharedCheck_5910_ = !lean_is_exclusive(v___x_5886_);
if (v_isSharedCheck_5910_ == 0)
{
v___x_5905_ = v___x_5886_;
v_isShared_5906_ = v_isSharedCheck_5910_;
goto v_resetjp_5904_;
}
else
{
lean_inc(v_a_5903_);
lean_dec(v___x_5886_);
v___x_5905_ = lean_box(0);
v_isShared_5906_ = v_isSharedCheck_5910_;
goto v_resetjp_5904_;
}
v_resetjp_5904_:
{
lean_object* v___x_5908_; 
if (v_isShared_5906_ == 0)
{
v___x_5908_ = v___x_5905_;
goto v_reusejp_5907_;
}
else
{
lean_object* v_reuseFailAlloc_5909_; 
v_reuseFailAlloc_5909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5909_, 0, v_a_5903_);
v___x_5908_ = v_reuseFailAlloc_5909_;
goto v_reusejp_5907_;
}
v_reusejp_5907_:
{
return v___x_5908_;
}
}
}
}
else
{
lean_object* v_a_5911_; lean_object* v___x_5913_; uint8_t v_isShared_5914_; uint8_t v_isSharedCheck_5918_; 
lean_dec(v_v_5882_);
lean_dec(v_u_5881_);
lean_dec(v_a_5878_);
lean_dec_ref(v_h_5865_);
v_a_5911_ = lean_ctor_get(v___x_5884_, 0);
v_isSharedCheck_5918_ = !lean_is_exclusive(v___x_5884_);
if (v_isSharedCheck_5918_ == 0)
{
v___x_5913_ = v___x_5884_;
v_isShared_5914_ = v_isSharedCheck_5918_;
goto v_resetjp_5912_;
}
else
{
lean_inc(v_a_5911_);
lean_dec(v___x_5884_);
v___x_5913_ = lean_box(0);
v_isShared_5914_ = v_isSharedCheck_5918_;
goto v_resetjp_5912_;
}
v_resetjp_5912_:
{
lean_object* v___x_5916_; 
if (v_isShared_5914_ == 0)
{
v___x_5916_ = v___x_5913_;
goto v_reusejp_5915_;
}
else
{
lean_object* v_reuseFailAlloc_5917_; 
v_reuseFailAlloc_5917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5917_, 0, v_a_5911_);
v___x_5916_ = v_reuseFailAlloc_5917_;
goto v_reusejp_5915_;
}
v_reusejp_5915_:
{
return v___x_5916_;
}
}
}
}
else
{
lean_object* v_u_5919_; lean_object* v_v_5920_; lean_object* v___x_5921_; 
lean_dec(v_a_5878_);
v_u_5919_ = lean_ctor_get(v_c_5620_, 0);
lean_inc(v_u_5919_);
v_v_5920_ = lean_ctor_get(v_c_5620_, 1);
lean_inc(v_v_5920_);
lean_dec_ref(v_c_5620_);
v___x_5921_ = l_Lean_Meta_Grind_Order_hasLt(v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
if (lean_ptr_tag(v___x_5921_) == 0)
{
lean_object* v_a_5922_; uint8_t v___x_5923_; 
v_a_5922_ = lean_ctor_get(v___x_5921_, 0);
lean_inc(v_a_5922_);
lean_dec_ref_known(v___x_5921_, 1);
v___x_5923_ = lean_unbox(v_a_5922_);
if (v___x_5923_ == 0)
{
lean_object* v___x_5924_; lean_object* v___x_5925_; 
lean_dec(v_a_5743_);
v___x_5924_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19));
v___x_5925_ = l_Lean_Meta_Grind_Order_mkLeLinearPrefix(v___x_5924_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
if (lean_ptr_tag(v___x_5925_) == 0)
{
lean_object* v_a_5926_; lean_object* v___x_5927_; 
v_a_5926_ = lean_ctor_get(v___x_5925_, 0);
lean_inc(v_a_5926_);
lean_dec_ref_known(v___x_5925_, 1);
v___x_5927_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5919_, v___y_5866_, v___y_5867_, v___y_5875_);
if (lean_ptr_tag(v___x_5927_) == 0)
{
lean_object* v_a_5928_; lean_object* v___x_5929_; 
v_a_5928_ = lean_ctor_get(v___x_5927_, 0);
lean_inc(v_a_5928_);
lean_dec_ref_known(v___x_5927_, 1);
v___x_5929_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5920_, v___y_5866_, v___y_5867_, v___y_5875_);
if (lean_ptr_tag(v___x_5929_) == 0)
{
lean_object* v_a_5930_; lean_object* v___x_5931_; lean_object* v___x_5932_; lean_object* v___x_5933_; uint8_t v___x_5934_; lean_object* v___x_5935_; 
v_a_5930_ = lean_ctor_get(v___x_5929_, 0);
lean_inc(v_a_5930_);
lean_dec_ref_known(v___x_5929_, 1);
v___x_5931_ = l_Lean_mkApp3(v_a_5926_, v_a_5928_, v_a_5930_, v_h_5865_);
v___x_5932_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5933_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5933_, 0, v___x_5932_);
v___x_5934_ = lean_unbox(v_a_5922_);
lean_dec(v_a_5922_);
lean_ctor_set_uint8(v___x_5933_, sizeof(void*)*1, v___x_5934_);
v___x_5935_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5920_, v_u_5919_, v___x_5933_, v___x_5931_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
return v___x_5935_;
}
else
{
lean_object* v_a_5936_; lean_object* v___x_5938_; uint8_t v_isShared_5939_; uint8_t v_isSharedCheck_5943_; 
lean_dec(v_a_5928_);
lean_dec(v_a_5926_);
lean_dec(v_a_5922_);
lean_dec(v_v_5920_);
lean_dec(v_u_5919_);
lean_dec_ref(v_h_5865_);
v_a_5936_ = lean_ctor_get(v___x_5929_, 0);
v_isSharedCheck_5943_ = !lean_is_exclusive(v___x_5929_);
if (v_isSharedCheck_5943_ == 0)
{
v___x_5938_ = v___x_5929_;
v_isShared_5939_ = v_isSharedCheck_5943_;
goto v_resetjp_5937_;
}
else
{
lean_inc(v_a_5936_);
lean_dec(v___x_5929_);
v___x_5938_ = lean_box(0);
v_isShared_5939_ = v_isSharedCheck_5943_;
goto v_resetjp_5937_;
}
v_resetjp_5937_:
{
lean_object* v___x_5941_; 
if (v_isShared_5939_ == 0)
{
v___x_5941_ = v___x_5938_;
goto v_reusejp_5940_;
}
else
{
lean_object* v_reuseFailAlloc_5942_; 
v_reuseFailAlloc_5942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5942_, 0, v_a_5936_);
v___x_5941_ = v_reuseFailAlloc_5942_;
goto v_reusejp_5940_;
}
v_reusejp_5940_:
{
return v___x_5941_;
}
}
}
}
else
{
lean_object* v_a_5944_; lean_object* v___x_5946_; uint8_t v_isShared_5947_; uint8_t v_isSharedCheck_5951_; 
lean_dec(v_a_5926_);
lean_dec(v_a_5922_);
lean_dec(v_v_5920_);
lean_dec(v_u_5919_);
lean_dec_ref(v_h_5865_);
v_a_5944_ = lean_ctor_get(v___x_5927_, 0);
v_isSharedCheck_5951_ = !lean_is_exclusive(v___x_5927_);
if (v_isSharedCheck_5951_ == 0)
{
v___x_5946_ = v___x_5927_;
v_isShared_5947_ = v_isSharedCheck_5951_;
goto v_resetjp_5945_;
}
else
{
lean_inc(v_a_5944_);
lean_dec(v___x_5927_);
v___x_5946_ = lean_box(0);
v_isShared_5947_ = v_isSharedCheck_5951_;
goto v_resetjp_5945_;
}
v_resetjp_5945_:
{
lean_object* v___x_5949_; 
if (v_isShared_5947_ == 0)
{
v___x_5949_ = v___x_5946_;
goto v_reusejp_5948_;
}
else
{
lean_object* v_reuseFailAlloc_5950_; 
v_reuseFailAlloc_5950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5950_, 0, v_a_5944_);
v___x_5949_ = v_reuseFailAlloc_5950_;
goto v_reusejp_5948_;
}
v_reusejp_5948_:
{
return v___x_5949_;
}
}
}
}
else
{
lean_object* v_a_5952_; lean_object* v___x_5954_; uint8_t v_isShared_5955_; uint8_t v_isSharedCheck_5959_; 
lean_dec(v_a_5922_);
lean_dec(v_v_5920_);
lean_dec(v_u_5919_);
lean_dec_ref(v_h_5865_);
v_a_5952_ = lean_ctor_get(v___x_5925_, 0);
v_isSharedCheck_5959_ = !lean_is_exclusive(v___x_5925_);
if (v_isSharedCheck_5959_ == 0)
{
v___x_5954_ = v___x_5925_;
v_isShared_5955_ = v_isSharedCheck_5959_;
goto v_resetjp_5953_;
}
else
{
lean_inc(v_a_5952_);
lean_dec(v___x_5925_);
v___x_5954_ = lean_box(0);
v_isShared_5955_ = v_isSharedCheck_5959_;
goto v_resetjp_5953_;
}
v_resetjp_5953_:
{
lean_object* v___x_5957_; 
if (v_isShared_5955_ == 0)
{
v___x_5957_ = v___x_5954_;
goto v_reusejp_5956_;
}
else
{
lean_object* v_reuseFailAlloc_5958_; 
v_reuseFailAlloc_5958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5958_, 0, v_a_5952_);
v___x_5957_ = v_reuseFailAlloc_5958_;
goto v_reusejp_5956_;
}
v_reusejp_5956_:
{
return v___x_5957_;
}
}
}
}
else
{
lean_object* v___x_5960_; lean_object* v___x_5961_; 
lean_dec(v_a_5922_);
v___x_5960_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21));
v___x_5961_ = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_5960_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
if (lean_ptr_tag(v___x_5961_) == 0)
{
lean_object* v_a_5962_; lean_object* v___x_5963_; 
v_a_5962_ = lean_ctor_get(v___x_5961_, 0);
lean_inc(v_a_5962_);
lean_dec_ref_known(v___x_5961_, 1);
v___x_5963_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5919_, v___y_5866_, v___y_5867_, v___y_5875_);
if (lean_ptr_tag(v___x_5963_) == 0)
{
lean_object* v_a_5964_; lean_object* v___x_5965_; 
v_a_5964_ = lean_ctor_get(v___x_5963_, 0);
lean_inc(v_a_5964_);
lean_dec_ref_known(v___x_5963_, 1);
v___x_5965_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5920_, v___y_5866_, v___y_5867_, v___y_5875_);
if (lean_ptr_tag(v___x_5965_) == 0)
{
lean_object* v_a_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; uint8_t v___x_5970_; lean_object* v___x_5971_; 
v_a_5966_ = lean_ctor_get(v___x_5965_, 0);
lean_inc(v_a_5966_);
lean_dec_ref_known(v___x_5965_, 1);
v___x_5967_ = l_Lean_mkApp3(v_a_5962_, v_a_5964_, v_a_5966_, v_h_5865_);
v___x_5968_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5969_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5969_, 0, v___x_5968_);
v___x_5970_ = lean_unbox(v_a_5743_);
lean_dec(v_a_5743_);
lean_ctor_set_uint8(v___x_5969_, sizeof(void*)*1, v___x_5970_);
v___x_5971_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5920_, v_u_5919_, v___x_5969_, v___x_5967_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
return v___x_5971_;
}
else
{
lean_object* v_a_5972_; lean_object* v___x_5974_; uint8_t v_isShared_5975_; uint8_t v_isSharedCheck_5979_; 
lean_dec(v_a_5964_);
lean_dec(v_a_5962_);
lean_dec(v_v_5920_);
lean_dec(v_u_5919_);
lean_dec_ref(v_h_5865_);
lean_dec(v_a_5743_);
v_a_5972_ = lean_ctor_get(v___x_5965_, 0);
v_isSharedCheck_5979_ = !lean_is_exclusive(v___x_5965_);
if (v_isSharedCheck_5979_ == 0)
{
v___x_5974_ = v___x_5965_;
v_isShared_5975_ = v_isSharedCheck_5979_;
goto v_resetjp_5973_;
}
else
{
lean_inc(v_a_5972_);
lean_dec(v___x_5965_);
v___x_5974_ = lean_box(0);
v_isShared_5975_ = v_isSharedCheck_5979_;
goto v_resetjp_5973_;
}
v_resetjp_5973_:
{
lean_object* v___x_5977_; 
if (v_isShared_5975_ == 0)
{
v___x_5977_ = v___x_5974_;
goto v_reusejp_5976_;
}
else
{
lean_object* v_reuseFailAlloc_5978_; 
v_reuseFailAlloc_5978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5978_, 0, v_a_5972_);
v___x_5977_ = v_reuseFailAlloc_5978_;
goto v_reusejp_5976_;
}
v_reusejp_5976_:
{
return v___x_5977_;
}
}
}
}
else
{
lean_object* v_a_5980_; lean_object* v___x_5982_; uint8_t v_isShared_5983_; uint8_t v_isSharedCheck_5987_; 
lean_dec(v_a_5962_);
lean_dec(v_v_5920_);
lean_dec(v_u_5919_);
lean_dec_ref(v_h_5865_);
lean_dec(v_a_5743_);
v_a_5980_ = lean_ctor_get(v___x_5963_, 0);
v_isSharedCheck_5987_ = !lean_is_exclusive(v___x_5963_);
if (v_isSharedCheck_5987_ == 0)
{
v___x_5982_ = v___x_5963_;
v_isShared_5983_ = v_isSharedCheck_5987_;
goto v_resetjp_5981_;
}
else
{
lean_inc(v_a_5980_);
lean_dec(v___x_5963_);
v___x_5982_ = lean_box(0);
v_isShared_5983_ = v_isSharedCheck_5987_;
goto v_resetjp_5981_;
}
v_resetjp_5981_:
{
lean_object* v___x_5985_; 
if (v_isShared_5983_ == 0)
{
v___x_5985_ = v___x_5982_;
goto v_reusejp_5984_;
}
else
{
lean_object* v_reuseFailAlloc_5986_; 
v_reuseFailAlloc_5986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5986_, 0, v_a_5980_);
v___x_5985_ = v_reuseFailAlloc_5986_;
goto v_reusejp_5984_;
}
v_reusejp_5984_:
{
return v___x_5985_;
}
}
}
}
else
{
lean_object* v_a_5988_; lean_object* v___x_5990_; uint8_t v_isShared_5991_; uint8_t v_isSharedCheck_5995_; 
lean_dec(v_v_5920_);
lean_dec(v_u_5919_);
lean_dec_ref(v_h_5865_);
lean_dec(v_a_5743_);
v_a_5988_ = lean_ctor_get(v___x_5961_, 0);
v_isSharedCheck_5995_ = !lean_is_exclusive(v___x_5961_);
if (v_isSharedCheck_5995_ == 0)
{
v___x_5990_ = v___x_5961_;
v_isShared_5991_ = v_isSharedCheck_5995_;
goto v_resetjp_5989_;
}
else
{
lean_inc(v_a_5988_);
lean_dec(v___x_5961_);
v___x_5990_ = lean_box(0);
v_isShared_5991_ = v_isSharedCheck_5995_;
goto v_resetjp_5989_;
}
v_resetjp_5989_:
{
lean_object* v___x_5993_; 
if (v_isShared_5991_ == 0)
{
v___x_5993_ = v___x_5990_;
goto v_reusejp_5992_;
}
else
{
lean_object* v_reuseFailAlloc_5994_; 
v_reuseFailAlloc_5994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5994_, 0, v_a_5988_);
v___x_5993_ = v_reuseFailAlloc_5994_;
goto v_reusejp_5992_;
}
v_reusejp_5992_:
{
return v___x_5993_;
}
}
}
}
}
else
{
lean_object* v_a_5996_; lean_object* v___x_5998_; uint8_t v_isShared_5999_; uint8_t v_isSharedCheck_6003_; 
lean_dec(v_v_5920_);
lean_dec(v_u_5919_);
lean_dec_ref(v_h_5865_);
lean_dec(v_a_5743_);
v_a_5996_ = lean_ctor_get(v___x_5921_, 0);
v_isSharedCheck_6003_ = !lean_is_exclusive(v___x_5921_);
if (v_isSharedCheck_6003_ == 0)
{
v___x_5998_ = v___x_5921_;
v_isShared_5999_ = v_isSharedCheck_6003_;
goto v_resetjp_5997_;
}
else
{
lean_inc(v_a_5996_);
lean_dec(v___x_5921_);
v___x_5998_ = lean_box(0);
v_isShared_5999_ = v_isSharedCheck_6003_;
goto v_resetjp_5997_;
}
v_resetjp_5997_:
{
lean_object* v___x_6001_; 
if (v_isShared_5999_ == 0)
{
v___x_6001_ = v___x_5998_;
goto v_reusejp_6000_;
}
else
{
lean_object* v_reuseFailAlloc_6002_; 
v_reuseFailAlloc_6002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6002_, 0, v_a_5996_);
v___x_6001_ = v_reuseFailAlloc_6002_;
goto v_reusejp_6000_;
}
v_reusejp_6000_:
{
return v___x_6001_;
}
}
}
}
}
else
{
uint8_t v_kind_6004_; 
lean_dec(v_a_5878_);
v_kind_6004_ = lean_ctor_get_uint8(v_c_5620_, sizeof(void*)*5);
if (v_kind_6004_ == 1)
{
lean_object* v_u_6005_; lean_object* v_v_6006_; lean_object* v_k_6007_; lean_object* v___x_6008_; 
v_u_6005_ = lean_ctor_get(v_c_5620_, 0);
lean_inc(v_u_6005_);
v_v_6006_ = lean_ctor_get(v_c_5620_, 1);
lean_inc(v_v_6006_);
v_k_6007_ = lean_ctor_get(v_c_5620_, 2);
lean_inc(v_k_6007_);
lean_dec_ref(v_c_5620_);
v___x_6008_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23));
v___y_5806_ = v_u_6005_;
v___y_5807_ = v_h_5865_;
v___y_5808_ = v___y_5870_;
v___y_5809_ = v___y_5866_;
v___y_5810_ = v___y_5876_;
v___y_5811_ = v___y_5867_;
v___y_5812_ = v___y_5875_;
v___y_5813_ = v___y_5874_;
v___y_5814_ = v___y_5873_;
v___y_5815_ = v_k_6007_;
v___y_5816_ = v___y_5869_;
v___y_5817_ = v___y_5872_;
v___y_5818_ = v_kind_6004_;
v___y_5819_ = v_v_6006_;
v___y_5820_ = v___y_5868_;
v___y_5821_ = v___y_5871_;
v___y_5822_ = v___x_6008_;
goto v___jp_5805_;
}
else
{
lean_object* v_u_6009_; lean_object* v_v_6010_; lean_object* v_k_6011_; lean_object* v___x_6012_; 
v_u_6009_ = lean_ctor_get(v_c_5620_, 0);
lean_inc(v_u_6009_);
v_v_6010_ = lean_ctor_get(v_c_5620_, 1);
lean_inc(v_v_6010_);
v_k_6011_ = lean_ctor_get(v_c_5620_, 2);
lean_inc(v_k_6011_);
lean_dec_ref(v_c_5620_);
v___x_6012_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25));
v___y_5806_ = v_u_6009_;
v___y_5807_ = v_h_5865_;
v___y_5808_ = v___y_5870_;
v___y_5809_ = v___y_5866_;
v___y_5810_ = v___y_5876_;
v___y_5811_ = v___y_5867_;
v___y_5812_ = v___y_5875_;
v___y_5813_ = v___y_5874_;
v___y_5814_ = v___y_5873_;
v___y_5815_ = v_k_6011_;
v___y_5816_ = v___y_5869_;
v___y_5817_ = v___y_5872_;
v___y_5818_ = v_kind_6004_;
v___y_5819_ = v_v_6010_;
v___y_5820_ = v___y_5868_;
v___y_5821_ = v___y_5871_;
v___y_5822_ = v___x_6012_;
goto v___jp_5805_;
}
}
}
else
{
lean_object* v_a_6013_; lean_object* v___x_6015_; uint8_t v_isShared_6016_; uint8_t v_isSharedCheck_6020_; 
lean_dec_ref(v_h_5865_);
lean_dec(v_a_5743_);
lean_dec_ref(v_c_5620_);
v_a_6013_ = lean_ctor_get(v___x_5877_, 0);
v_isSharedCheck_6020_ = !lean_is_exclusive(v___x_5877_);
if (v_isSharedCheck_6020_ == 0)
{
v___x_6015_ = v___x_5877_;
v_isShared_6016_ = v_isSharedCheck_6020_;
goto v_resetjp_6014_;
}
else
{
lean_inc(v_a_6013_);
lean_dec(v___x_5877_);
v___x_6015_ = lean_box(0);
v_isShared_6016_ = v_isSharedCheck_6020_;
goto v_resetjp_6014_;
}
v_resetjp_6014_:
{
lean_object* v___x_6018_; 
if (v_isShared_6016_ == 0)
{
v___x_6018_ = v___x_6015_;
goto v_reusejp_6017_;
}
else
{
lean_object* v_reuseFailAlloc_6019_; 
v_reuseFailAlloc_6019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6019_, 0, v_a_6013_);
v___x_6018_ = v_reuseFailAlloc_6019_;
goto v_reusejp_6017_;
}
v_reusejp_6017_:
{
return v___x_6018_;
}
}
}
}
v___jp_6021_:
{
lean_object* v_h_x3f_6033_; 
v_h_x3f_6033_ = lean_ctor_get(v_c_5620_, 4);
if (lean_obj_tag(v_h_x3f_6033_) == 1)
{
lean_object* v_e_6034_; lean_object* v_val_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; 
v_e_6034_ = lean_ctor_get(v_c_5620_, 3);
v_val_6035_ = lean_ctor_get(v_h_x3f_6033_, 0);
v___x_6036_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28);
lean_inc_ref(v_e_5621_);
v___x_6037_ = l_Lean_Meta_mkOfEqFalseCore(v_e_5621_, v_he_5622_);
lean_inc(v_val_6035_);
lean_inc_ref(v_e_6034_);
v___x_6038_ = l_Lean_mkApp4(v___x_6036_, v_e_5621_, v_e_6034_, v_val_6035_, v___x_6037_);
v_h_5865_ = v___x_6038_;
v___y_5866_ = v___y_6022_;
v___y_5867_ = v___y_6023_;
v___y_5868_ = v___y_6024_;
v___y_5869_ = v___y_6025_;
v___y_5870_ = v___y_6026_;
v___y_5871_ = v___y_6027_;
v___y_5872_ = v___y_6028_;
v___y_5873_ = v___y_6029_;
v___y_5874_ = v___y_6030_;
v___y_5875_ = v___y_6031_;
v___y_5876_ = v___y_6032_;
goto v___jp_5864_;
}
else
{
lean_object* v___x_6039_; 
v___x_6039_ = l_Lean_Meta_mkOfEqFalseCore(v_e_5621_, v_he_5622_);
v_h_5865_ = v___x_6039_;
v___y_5866_ = v___y_6022_;
v___y_5867_ = v___y_6023_;
v___y_5868_ = v___y_6024_;
v___y_5869_ = v___y_6025_;
v___y_5870_ = v___y_6026_;
v___y_5871_ = v___y_6027_;
v___y_5872_ = v___y_6028_;
v___y_5873_ = v___y_6029_;
v___y_5874_ = v___y_6030_;
v___y_5875_ = v___y_6031_;
v___y_5876_ = v___y_6032_;
goto v___jp_5864_;
}
}
}
}
else
{
lean_object* v_a_6066_; lean_object* v___x_6068_; uint8_t v_isShared_6069_; uint8_t v_isSharedCheck_6073_; 
lean_dec_ref(v_he_5622_);
lean_dec_ref(v_e_5621_);
lean_dec_ref(v_c_5620_);
v_a_6066_ = lean_ctor_get(v___x_5742_, 0);
v_isSharedCheck_6073_ = !lean_is_exclusive(v___x_5742_);
if (v_isSharedCheck_6073_ == 0)
{
v___x_6068_ = v___x_5742_;
v_isShared_6069_ = v_isSharedCheck_6073_;
goto v_resetjp_6067_;
}
else
{
lean_inc(v_a_6066_);
lean_dec(v___x_5742_);
v___x_6068_ = lean_box(0);
v_isShared_6069_ = v_isSharedCheck_6073_;
goto v_resetjp_6067_;
}
v_resetjp_6067_:
{
lean_object* v___x_6071_; 
if (v_isShared_6069_ == 0)
{
v___x_6071_ = v___x_6068_;
goto v_reusejp_6070_;
}
else
{
lean_object* v_reuseFailAlloc_6072_; 
v_reuseFailAlloc_6072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6072_, 0, v_a_6066_);
v___x_6071_ = v_reuseFailAlloc_6072_;
goto v_reusejp_6070_;
}
v_reusejp_6070_:
{
return v___x_6071_;
}
}
}
v___jp_5635_:
{
lean_object* v___x_5652_; lean_object* v___x_5653_; 
v___x_5652_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5652_, 0, v_k_x27_5638_);
lean_ctor_set_uint8(v___x_5652_, sizeof(void*)*1, v_strict_5640_);
v___x_5653_ = l_Lean_Meta_Grind_Order_addEdge(v___y_5637_, v___y_5636_, v___x_5652_, v_h_5639_, v___y_5641_, v___y_5642_, v___y_5643_, v___y_5644_, v___y_5645_, v___y_5646_, v___y_5647_, v___y_5648_, v___y_5649_, v___y_5650_, v___y_5651_);
return v___x_5653_;
}
v___jp_5654_:
{
lean_object* v___x_5676_; uint8_t v___x_5677_; 
lean_inc_ref(v___y_5661_);
v___x_5676_ = l_Lean_mkApp6(v___y_5661_, v___y_5668_, v___y_5664_, v___y_5662_, v___y_5675_, v___y_5667_, v___y_5656_);
v___x_5677_ = 0;
v___y_5636_ = v___y_5655_;
v___y_5637_ = v___y_5672_;
v_k_x27_5638_ = v___y_5658_;
v_h_5639_ = v___x_5676_;
v_strict_5640_ = v___x_5677_;
v___y_5641_ = v___y_5660_;
v___y_5642_ = v___y_5665_;
v___y_5643_ = v___y_5673_;
v___y_5644_ = v___y_5671_;
v___y_5645_ = v___y_5657_;
v___y_5646_ = v___y_5674_;
v___y_5647_ = v___y_5670_;
v___y_5648_ = v___y_5669_;
v___y_5649_ = v___y_5666_;
v___y_5650_ = v___y_5663_;
v___y_5651_ = v___y_5659_;
goto v___jp_5635_;
}
v___jp_5678_:
{
lean_object* v___x_5697_; 
v___x_5697_ = l_Lean_Meta_Grind_Order_isInt(v___y_5682_, v___y_5686_, v___y_5694_, v___y_5691_, v___y_5681_, v___y_5695_, v___y_5692_, v___y_5690_, v___y_5688_, v___y_5687_, v___y_5683_);
if (lean_ptr_tag(v___x_5697_) == 0)
{
lean_object* v_a_5698_; uint8_t v___x_5699_; 
v_a_5698_ = lean_ctor_get(v___x_5697_, 0);
lean_inc(v_a_5698_);
lean_dec_ref_known(v___x_5697_, 1);
v___x_5699_ = lean_unbox(v_a_5698_);
lean_dec(v_a_5698_);
if (v___x_5699_ == 0)
{
lean_dec_ref(v___y_5689_);
lean_dec_ref(v___y_5685_);
v___y_5636_ = v___y_5679_;
v___y_5637_ = v___y_5693_;
v_k_x27_5638_ = v___y_5684_;
v_h_5639_ = v___y_5680_;
v_strict_5640_ = v___y_5696_;
v___y_5641_ = v___y_5682_;
v___y_5642_ = v___y_5686_;
v___y_5643_ = v___y_5694_;
v___y_5644_ = v___y_5691_;
v___y_5645_ = v___y_5681_;
v___y_5646_ = v___y_5695_;
v___y_5647_ = v___y_5692_;
v___y_5648_ = v___y_5690_;
v___y_5649_ = v___y_5688_;
v___y_5650_ = v___y_5687_;
v___y_5651_ = v___y_5683_;
goto v___jp_5635_;
}
else
{
if (v___y_5696_ == 0)
{
lean_dec_ref(v___y_5689_);
lean_dec_ref(v___y_5685_);
v___y_5636_ = v___y_5679_;
v___y_5637_ = v___y_5693_;
v_k_x27_5638_ = v___y_5684_;
v_h_5639_ = v___y_5680_;
v_strict_5640_ = v___y_5696_;
v___y_5641_ = v___y_5682_;
v___y_5642_ = v___y_5686_;
v___y_5643_ = v___y_5694_;
v___y_5644_ = v___y_5691_;
v___y_5645_ = v___y_5681_;
v___y_5646_ = v___y_5695_;
v___y_5647_ = v___y_5692_;
v___y_5648_ = v___y_5690_;
v___y_5649_ = v___y_5688_;
v___y_5650_ = v___y_5687_;
v___y_5651_ = v___y_5683_;
goto v___jp_5635_;
}
else
{
lean_object* v___x_5700_; 
v___x_5700_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5693_, v___y_5682_, v___y_5686_, v___y_5687_);
if (lean_ptr_tag(v___x_5700_) == 0)
{
lean_object* v_a_5701_; lean_object* v___x_5702_; 
v_a_5701_ = lean_ctor_get(v___x_5700_, 0);
lean_inc(v_a_5701_);
lean_dec_ref_known(v___x_5700_, 1);
v___x_5702_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5679_, v___y_5682_, v___y_5686_, v___y_5687_);
if (lean_ptr_tag(v___x_5702_) == 0)
{
lean_object* v_a_5703_; lean_object* v___x_5704_; lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; uint8_t v___x_5708_; 
v_a_5703_ = lean_ctor_get(v___x_5702_, 0);
lean_inc(v_a_5703_);
lean_dec_ref_known(v___x_5702_, 1);
v___x_5704_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2);
v___x_5705_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3);
v___x_5706_ = lean_int_sub(v___y_5684_, v___x_5705_);
lean_dec(v___y_5684_);
v___x_5707_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5708_ = lean_int_dec_le(v___x_5707_, v___x_5706_);
if (v___x_5708_ == 0)
{
lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; 
v___x_5709_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5710_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5711_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5712_ = lean_int_neg(v___x_5706_);
v___x_5713_ = l_Int_toNat(v___x_5712_);
lean_dec(v___x_5712_);
v___x_5714_ = l_Lean_instToExprInt_mkNat(v___x_5713_);
v___x_5715_ = l_Lean_mkApp3(v___x_5709_, v___x_5710_, v___x_5711_, v___x_5714_);
v___y_5655_ = v___y_5679_;
v___y_5656_ = v___y_5680_;
v___y_5657_ = v___y_5681_;
v___y_5658_ = v___x_5706_;
v___y_5659_ = v___y_5683_;
v___y_5660_ = v___y_5682_;
v___y_5661_ = v___x_5704_;
v___y_5662_ = v___y_5685_;
v___y_5663_ = v___y_5687_;
v___y_5664_ = v_a_5703_;
v___y_5665_ = v___y_5686_;
v___y_5666_ = v___y_5688_;
v___y_5667_ = v___y_5689_;
v___y_5668_ = v_a_5701_;
v___y_5669_ = v___y_5690_;
v___y_5670_ = v___y_5692_;
v___y_5671_ = v___y_5691_;
v___y_5672_ = v___y_5693_;
v___y_5673_ = v___y_5694_;
v___y_5674_ = v___y_5695_;
v___y_5675_ = v___x_5715_;
goto v___jp_5654_;
}
else
{
lean_object* v___x_5716_; lean_object* v___x_5717_; 
v___x_5716_ = l_Int_toNat(v___x_5706_);
v___x_5717_ = l_Lean_instToExprInt_mkNat(v___x_5716_);
v___y_5655_ = v___y_5679_;
v___y_5656_ = v___y_5680_;
v___y_5657_ = v___y_5681_;
v___y_5658_ = v___x_5706_;
v___y_5659_ = v___y_5683_;
v___y_5660_ = v___y_5682_;
v___y_5661_ = v___x_5704_;
v___y_5662_ = v___y_5685_;
v___y_5663_ = v___y_5687_;
v___y_5664_ = v_a_5703_;
v___y_5665_ = v___y_5686_;
v___y_5666_ = v___y_5688_;
v___y_5667_ = v___y_5689_;
v___y_5668_ = v_a_5701_;
v___y_5669_ = v___y_5690_;
v___y_5670_ = v___y_5692_;
v___y_5671_ = v___y_5691_;
v___y_5672_ = v___y_5693_;
v___y_5673_ = v___y_5694_;
v___y_5674_ = v___y_5695_;
v___y_5675_ = v___x_5717_;
goto v___jp_5654_;
}
}
else
{
lean_object* v_a_5718_; lean_object* v___x_5720_; uint8_t v_isShared_5721_; uint8_t v_isSharedCheck_5725_; 
lean_dec(v_a_5701_);
lean_dec(v___y_5693_);
lean_dec_ref(v___y_5689_);
lean_dec_ref(v___y_5685_);
lean_dec(v___y_5684_);
lean_dec_ref(v___y_5680_);
lean_dec(v___y_5679_);
v_a_5718_ = lean_ctor_get(v___x_5702_, 0);
v_isSharedCheck_5725_ = !lean_is_exclusive(v___x_5702_);
if (v_isSharedCheck_5725_ == 0)
{
v___x_5720_ = v___x_5702_;
v_isShared_5721_ = v_isSharedCheck_5725_;
goto v_resetjp_5719_;
}
else
{
lean_inc(v_a_5718_);
lean_dec(v___x_5702_);
v___x_5720_ = lean_box(0);
v_isShared_5721_ = v_isSharedCheck_5725_;
goto v_resetjp_5719_;
}
v_resetjp_5719_:
{
lean_object* v___x_5723_; 
if (v_isShared_5721_ == 0)
{
v___x_5723_ = v___x_5720_;
goto v_reusejp_5722_;
}
else
{
lean_object* v_reuseFailAlloc_5724_; 
v_reuseFailAlloc_5724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5724_, 0, v_a_5718_);
v___x_5723_ = v_reuseFailAlloc_5724_;
goto v_reusejp_5722_;
}
v_reusejp_5722_:
{
return v___x_5723_;
}
}
}
}
else
{
lean_object* v_a_5726_; lean_object* v___x_5728_; uint8_t v_isShared_5729_; uint8_t v_isSharedCheck_5733_; 
lean_dec(v___y_5693_);
lean_dec_ref(v___y_5689_);
lean_dec_ref(v___y_5685_);
lean_dec(v___y_5684_);
lean_dec_ref(v___y_5680_);
lean_dec(v___y_5679_);
v_a_5726_ = lean_ctor_get(v___x_5700_, 0);
v_isSharedCheck_5733_ = !lean_is_exclusive(v___x_5700_);
if (v_isSharedCheck_5733_ == 0)
{
v___x_5728_ = v___x_5700_;
v_isShared_5729_ = v_isSharedCheck_5733_;
goto v_resetjp_5727_;
}
else
{
lean_inc(v_a_5726_);
lean_dec(v___x_5700_);
v___x_5728_ = lean_box(0);
v_isShared_5729_ = v_isSharedCheck_5733_;
goto v_resetjp_5727_;
}
v_resetjp_5727_:
{
lean_object* v___x_5731_; 
if (v_isShared_5729_ == 0)
{
v___x_5731_ = v___x_5728_;
goto v_reusejp_5730_;
}
else
{
lean_object* v_reuseFailAlloc_5732_; 
v_reuseFailAlloc_5732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5732_, 0, v_a_5726_);
v___x_5731_ = v_reuseFailAlloc_5732_;
goto v_reusejp_5730_;
}
v_reusejp_5730_:
{
return v___x_5731_;
}
}
}
}
}
}
else
{
lean_object* v_a_5734_; lean_object* v___x_5736_; uint8_t v_isShared_5737_; uint8_t v_isSharedCheck_5741_; 
lean_dec(v___y_5693_);
lean_dec_ref(v___y_5689_);
lean_dec_ref(v___y_5685_);
lean_dec(v___y_5684_);
lean_dec_ref(v___y_5680_);
lean_dec(v___y_5679_);
v_a_5734_ = lean_ctor_get(v___x_5697_, 0);
v_isSharedCheck_5741_ = !lean_is_exclusive(v___x_5697_);
if (v_isSharedCheck_5741_ == 0)
{
v___x_5736_ = v___x_5697_;
v_isShared_5737_ = v_isSharedCheck_5741_;
goto v_resetjp_5735_;
}
else
{
lean_inc(v_a_5734_);
lean_dec(v___x_5697_);
v___x_5736_ = lean_box(0);
v_isShared_5737_ = v_isSharedCheck_5741_;
goto v_resetjp_5735_;
}
v_resetjp_5735_:
{
lean_object* v___x_5739_; 
if (v_isShared_5737_ == 0)
{
v___x_5739_ = v___x_5736_;
goto v_reusejp_5738_;
}
else
{
lean_object* v_reuseFailAlloc_5740_; 
v_reuseFailAlloc_5740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5740_, 0, v_a_5734_);
v___x_5739_ = v_reuseFailAlloc_5740_;
goto v_reusejp_5738_;
}
v_reusejp_5738_:
{
return v___x_5739_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___boxed(lean_object* v_c_6074_, lean_object* v_e_6075_, lean_object* v_he_6076_, lean_object* v_a_6077_, lean_object* v_a_6078_, lean_object* v_a_6079_, lean_object* v_a_6080_, lean_object* v_a_6081_, lean_object* v_a_6082_, lean_object* v_a_6083_, lean_object* v_a_6084_, lean_object* v_a_6085_, lean_object* v_a_6086_, lean_object* v_a_6087_, lean_object* v_a_6088_){
_start:
{
lean_object* v_res_6089_; 
v_res_6089_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_c_6074_, v_e_6075_, v_he_6076_, v_a_6077_, v_a_6078_, v_a_6079_, v_a_6080_, v_a_6081_, v_a_6082_, v_a_6083_, v_a_6084_, v_a_6085_, v_a_6086_, v_a_6087_);
lean_dec(v_a_6087_);
lean_dec_ref(v_a_6086_);
lean_dec(v_a_6085_);
lean_dec_ref(v_a_6084_);
lean_dec(v_a_6083_);
lean_dec_ref(v_a_6082_);
lean_dec(v_a_6081_);
lean_dec_ref(v_a_6080_);
lean_dec(v_a_6079_);
lean_dec(v_a_6078_);
lean_dec(v_a_6077_);
return v_res_6089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(lean_object* v_e_6090_, lean_object* v_a_6091_, lean_object* v_a_6092_){
_start:
{
lean_object* v___x_6094_; 
v___x_6094_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6091_, v_a_6092_);
if (lean_ptr_tag(v___x_6094_) == 0)
{
lean_object* v_a_6095_; lean_object* v___x_6097_; uint8_t v_isShared_6098_; uint8_t v_isSharedCheck_6104_; 
v_a_6095_ = lean_ctor_get(v___x_6094_, 0);
v_isSharedCheck_6104_ = !lean_is_exclusive(v___x_6094_);
if (v_isSharedCheck_6104_ == 0)
{
v___x_6097_ = v___x_6094_;
v_isShared_6098_ = v_isSharedCheck_6104_;
goto v_resetjp_6096_;
}
else
{
lean_inc(v_a_6095_);
lean_dec(v___x_6094_);
v___x_6097_ = lean_box(0);
v_isShared_6098_ = v_isSharedCheck_6104_;
goto v_resetjp_6096_;
}
v_resetjp_6096_:
{
lean_object* v_exprToStructId_6099_; lean_object* v___x_6100_; lean_object* v___x_6102_; 
v_exprToStructId_6099_ = lean_ctor_get(v_a_6095_, 2);
lean_inc_ref(v_exprToStructId_6099_);
lean_dec(v_a_6095_);
v___x_6100_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_exprToStructId_6099_, v_e_6090_);
lean_dec_ref(v_exprToStructId_6099_);
if (v_isShared_6098_ == 0)
{
lean_ctor_set(v___x_6097_, 0, v___x_6100_);
v___x_6102_ = v___x_6097_;
goto v_reusejp_6101_;
}
else
{
lean_object* v_reuseFailAlloc_6103_; 
v_reuseFailAlloc_6103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6103_, 0, v___x_6100_);
v___x_6102_ = v_reuseFailAlloc_6103_;
goto v_reusejp_6101_;
}
v_reusejp_6101_:
{
return v___x_6102_;
}
}
}
else
{
lean_object* v_a_6105_; lean_object* v___x_6107_; uint8_t v_isShared_6108_; uint8_t v_isSharedCheck_6112_; 
v_a_6105_ = lean_ctor_get(v___x_6094_, 0);
v_isSharedCheck_6112_ = !lean_is_exclusive(v___x_6094_);
if (v_isSharedCheck_6112_ == 0)
{
v___x_6107_ = v___x_6094_;
v_isShared_6108_ = v_isSharedCheck_6112_;
goto v_resetjp_6106_;
}
else
{
lean_inc(v_a_6105_);
lean_dec(v___x_6094_);
v___x_6107_ = lean_box(0);
v_isShared_6108_ = v_isSharedCheck_6112_;
goto v_resetjp_6106_;
}
v_resetjp_6106_:
{
lean_object* v___x_6110_; 
if (v_isShared_6108_ == 0)
{
v___x_6110_ = v___x_6107_;
goto v_reusejp_6109_;
}
else
{
lean_object* v_reuseFailAlloc_6111_; 
v_reuseFailAlloc_6111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6111_, 0, v_a_6105_);
v___x_6110_ = v_reuseFailAlloc_6111_;
goto v_reusejp_6109_;
}
v_reusejp_6109_:
{
return v___x_6110_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg___boxed(lean_object* v_e_6113_, lean_object* v_a_6114_, lean_object* v_a_6115_, lean_object* v_a_6116_){
_start:
{
lean_object* v_res_6117_; 
v_res_6117_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_6113_, v_a_6114_, v_a_6115_);
lean_dec_ref(v_a_6115_);
lean_dec(v_a_6114_);
lean_dec_ref(v_e_6113_);
return v_res_6117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(lean_object* v_e_6118_, lean_object* v_a_6119_, lean_object* v_a_6120_, lean_object* v_a_6121_, lean_object* v_a_6122_, lean_object* v_a_6123_, lean_object* v_a_6124_, lean_object* v_a_6125_, lean_object* v_a_6126_, lean_object* v_a_6127_, lean_object* v_a_6128_){
_start:
{
lean_object* v___x_6130_; 
v___x_6130_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_6118_, v_a_6119_, v_a_6127_);
return v___x_6130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___boxed(lean_object* v_e_6131_, lean_object* v_a_6132_, lean_object* v_a_6133_, lean_object* v_a_6134_, lean_object* v_a_6135_, lean_object* v_a_6136_, lean_object* v_a_6137_, lean_object* v_a_6138_, lean_object* v_a_6139_, lean_object* v_a_6140_, lean_object* v_a_6141_, lean_object* v_a_6142_){
_start:
{
lean_object* v_res_6143_; 
v_res_6143_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(v_e_6131_, v_a_6132_, v_a_6133_, v_a_6134_, v_a_6135_, v_a_6136_, v_a_6137_, v_a_6138_, v_a_6139_, v_a_6140_, v_a_6141_);
lean_dec(v_a_6141_);
lean_dec_ref(v_a_6140_);
lean_dec(v_a_6139_);
lean_dec_ref(v_a_6138_);
lean_dec(v_a_6137_);
lean_dec_ref(v_a_6136_);
lean_dec(v_a_6135_);
lean_dec_ref(v_a_6134_);
lean_dec(v_a_6133_);
lean_dec(v_a_6132_);
lean_dec_ref(v_e_6131_);
return v_res_6143_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2(void){
_start:
{
lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; 
v___x_6150_ = lean_box(0);
v___x_6151_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1));
v___x_6152_ = l_Lean_mkConst(v___x_6151_, v___x_6150_);
return v___x_6152_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5(void){
_start:
{
lean_object* v___x_6159_; lean_object* v___x_6160_; lean_object* v___x_6161_; 
v___x_6159_ = lean_box(0);
v___x_6160_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4));
v___x_6161_ = l_Lean_mkConst(v___x_6160_, v___x_6159_);
return v___x_6161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(lean_object* v_e_6162_, lean_object* v_e_x27_6163_, lean_object* v_he_x3f_6164_, lean_object* v_a_6165_, lean_object* v_a_6166_, lean_object* v_a_6167_, lean_object* v_a_6168_, lean_object* v_a_6169_, lean_object* v_a_6170_, lean_object* v_a_6171_, lean_object* v_a_6172_, lean_object* v_a_6173_, lean_object* v_a_6174_){
_start:
{
lean_object* v___x_6176_; 
v___x_6176_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_x27_6163_, v_a_6165_, v_a_6173_);
if (lean_ptr_tag(v___x_6176_) == 0)
{
lean_object* v_a_6177_; lean_object* v___x_6179_; uint8_t v_isShared_6180_; uint8_t v_isSharedCheck_6267_; 
v_a_6177_ = lean_ctor_get(v___x_6176_, 0);
v_isSharedCheck_6267_ = !lean_is_exclusive(v___x_6176_);
if (v_isSharedCheck_6267_ == 0)
{
v___x_6179_ = v___x_6176_;
v_isShared_6180_ = v_isSharedCheck_6267_;
goto v_resetjp_6178_;
}
else
{
lean_inc(v_a_6177_);
lean_dec(v___x_6176_);
v___x_6179_ = lean_box(0);
v_isShared_6180_ = v_isSharedCheck_6267_;
goto v_resetjp_6178_;
}
v_resetjp_6178_:
{
if (lean_obj_tag(v_a_6177_) == 1)
{
lean_object* v_val_6181_; lean_object* v___x_6182_; 
lean_del_object(v___x_6179_);
v_val_6181_ = lean_ctor_get(v_a_6177_, 0);
lean_inc(v_val_6181_);
lean_dec_ref_known(v_a_6177_, 1);
v___x_6182_ = l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(v_e_x27_6163_, v_val_6181_, v_a_6165_, v_a_6173_);
if (lean_ptr_tag(v___x_6182_) == 0)
{
lean_object* v_a_6183_; lean_object* v___x_6185_; uint8_t v_isShared_6186_; uint8_t v_isSharedCheck_6254_; 
v_a_6183_ = lean_ctor_get(v___x_6182_, 0);
v_isSharedCheck_6254_ = !lean_is_exclusive(v___x_6182_);
if (v_isSharedCheck_6254_ == 0)
{
v___x_6185_ = v___x_6182_;
v_isShared_6186_ = v_isSharedCheck_6254_;
goto v_resetjp_6184_;
}
else
{
lean_inc(v_a_6183_);
lean_dec(v___x_6182_);
v___x_6185_ = lean_box(0);
v_isShared_6186_ = v_isSharedCheck_6254_;
goto v_resetjp_6184_;
}
v_resetjp_6184_:
{
if (lean_obj_tag(v_a_6183_) == 1)
{
lean_object* v_val_6187_; lean_object* v___x_6188_; 
lean_del_object(v___x_6185_);
v_val_6187_ = lean_ctor_get(v_a_6183_, 0);
lean_inc(v_val_6187_);
lean_dec_ref_known(v_a_6183_, 1);
lean_inc_ref(v_e_6162_);
v___x_6188_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_6162_, v_a_6165_, v_a_6169_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
if (lean_ptr_tag(v___x_6188_) == 0)
{
lean_object* v_a_6189_; uint8_t v___x_6190_; 
v_a_6189_ = lean_ctor_get(v___x_6188_, 0);
lean_inc(v_a_6189_);
lean_dec_ref_known(v___x_6188_, 1);
v___x_6190_ = lean_unbox(v_a_6189_);
lean_dec(v_a_6189_);
if (v___x_6190_ == 0)
{
lean_object* v___x_6191_; 
lean_inc_ref(v_e_6162_);
v___x_6191_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_6162_, v_a_6165_, v_a_6169_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
if (lean_ptr_tag(v___x_6191_) == 0)
{
lean_object* v_a_6192_; lean_object* v___x_6194_; uint8_t v_isShared_6195_; uint8_t v_isSharedCheck_6217_; 
v_a_6192_ = lean_ctor_get(v___x_6191_, 0);
v_isSharedCheck_6217_ = !lean_is_exclusive(v___x_6191_);
if (v_isSharedCheck_6217_ == 0)
{
v___x_6194_ = v___x_6191_;
v_isShared_6195_ = v_isSharedCheck_6217_;
goto v_resetjp_6193_;
}
else
{
lean_inc(v_a_6192_);
lean_dec(v___x_6191_);
v___x_6194_ = lean_box(0);
v_isShared_6195_ = v_isSharedCheck_6217_;
goto v_resetjp_6193_;
}
v_resetjp_6193_:
{
uint8_t v___x_6196_; 
v___x_6196_ = lean_unbox(v_a_6192_);
lean_dec(v_a_6192_);
if (v___x_6196_ == 0)
{
lean_object* v___x_6197_; lean_object* v___x_6199_; 
lean_dec(v_val_6187_);
lean_dec(v_val_6181_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v___x_6197_ = lean_box(0);
if (v_isShared_6195_ == 0)
{
lean_ctor_set(v___x_6194_, 0, v___x_6197_);
v___x_6199_ = v___x_6194_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6200_; 
v_reuseFailAlloc_6200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6200_, 0, v___x_6197_);
v___x_6199_ = v_reuseFailAlloc_6200_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
return v___x_6199_;
}
}
else
{
lean_object* v___x_6201_; 
lean_del_object(v___x_6194_);
lean_inc_ref(v_e_6162_);
v___x_6201_ = l_Lean_Meta_Grind_mkEqFalseProof(v_e_6162_, v_a_6165_, v_a_6166_, v_a_6167_, v_a_6168_, v_a_6169_, v_a_6170_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
if (lean_ptr_tag(v___x_6201_) == 0)
{
if (lean_obj_tag(v_he_x3f_6164_) == 1)
{
lean_object* v_a_6202_; lean_object* v_val_6203_; lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; 
v_a_6202_ = lean_ctor_get(v___x_6201_, 0);
lean_inc(v_a_6202_);
lean_dec_ref_known(v___x_6201_, 1);
v_val_6203_ = lean_ctor_get(v_he_x3f_6164_, 0);
lean_inc(v_val_6203_);
lean_dec_ref_known(v_he_x3f_6164_, 1);
v___x_6204_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2);
lean_inc_ref(v_e_x27_6163_);
v___x_6205_ = l_Lean_mkApp4(v___x_6204_, v_e_6162_, v_e_x27_6163_, v_val_6203_, v_a_6202_);
v___x_6206_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_6187_, v_e_x27_6163_, v___x_6205_, v_val_6181_, v_a_6165_, v_a_6166_, v_a_6167_, v_a_6168_, v_a_6169_, v_a_6170_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
lean_dec(v_val_6181_);
return v___x_6206_;
}
else
{
lean_object* v_a_6207_; lean_object* v___x_6208_; 
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_6162_);
v_a_6207_ = lean_ctor_get(v___x_6201_, 0);
lean_inc(v_a_6207_);
lean_dec_ref_known(v___x_6201_, 1);
v___x_6208_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_6187_, v_e_x27_6163_, v_a_6207_, v_val_6181_, v_a_6165_, v_a_6166_, v_a_6167_, v_a_6168_, v_a_6169_, v_a_6170_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
lean_dec(v_val_6181_);
return v___x_6208_;
}
}
else
{
lean_object* v_a_6209_; lean_object* v___x_6211_; uint8_t v_isShared_6212_; uint8_t v_isSharedCheck_6216_; 
lean_dec(v_val_6187_);
lean_dec(v_val_6181_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v_a_6209_ = lean_ctor_get(v___x_6201_, 0);
v_isSharedCheck_6216_ = !lean_is_exclusive(v___x_6201_);
if (v_isSharedCheck_6216_ == 0)
{
v___x_6211_ = v___x_6201_;
v_isShared_6212_ = v_isSharedCheck_6216_;
goto v_resetjp_6210_;
}
else
{
lean_inc(v_a_6209_);
lean_dec(v___x_6201_);
v___x_6211_ = lean_box(0);
v_isShared_6212_ = v_isSharedCheck_6216_;
goto v_resetjp_6210_;
}
v_resetjp_6210_:
{
lean_object* v___x_6214_; 
if (v_isShared_6212_ == 0)
{
v___x_6214_ = v___x_6211_;
goto v_reusejp_6213_;
}
else
{
lean_object* v_reuseFailAlloc_6215_; 
v_reuseFailAlloc_6215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6215_, 0, v_a_6209_);
v___x_6214_ = v_reuseFailAlloc_6215_;
goto v_reusejp_6213_;
}
v_reusejp_6213_:
{
return v___x_6214_;
}
}
}
}
}
}
else
{
lean_object* v_a_6218_; lean_object* v___x_6220_; uint8_t v_isShared_6221_; uint8_t v_isSharedCheck_6225_; 
lean_dec(v_val_6187_);
lean_dec(v_val_6181_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v_a_6218_ = lean_ctor_get(v___x_6191_, 0);
v_isSharedCheck_6225_ = !lean_is_exclusive(v___x_6191_);
if (v_isSharedCheck_6225_ == 0)
{
v___x_6220_ = v___x_6191_;
v_isShared_6221_ = v_isSharedCheck_6225_;
goto v_resetjp_6219_;
}
else
{
lean_inc(v_a_6218_);
lean_dec(v___x_6191_);
v___x_6220_ = lean_box(0);
v_isShared_6221_ = v_isSharedCheck_6225_;
goto v_resetjp_6219_;
}
v_resetjp_6219_:
{
lean_object* v___x_6223_; 
if (v_isShared_6221_ == 0)
{
v___x_6223_ = v___x_6220_;
goto v_reusejp_6222_;
}
else
{
lean_object* v_reuseFailAlloc_6224_; 
v_reuseFailAlloc_6224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6224_, 0, v_a_6218_);
v___x_6223_ = v_reuseFailAlloc_6224_;
goto v_reusejp_6222_;
}
v_reusejp_6222_:
{
return v___x_6223_;
}
}
}
}
else
{
lean_object* v___x_6226_; 
lean_inc_ref(v_e_6162_);
v___x_6226_ = l_Lean_Meta_Grind_mkEqTrueProof(v_e_6162_, v_a_6165_, v_a_6166_, v_a_6167_, v_a_6168_, v_a_6169_, v_a_6170_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
if (lean_ptr_tag(v___x_6226_) == 0)
{
if (lean_obj_tag(v_he_x3f_6164_) == 1)
{
lean_object* v_a_6227_; lean_object* v_val_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; 
v_a_6227_ = lean_ctor_get(v___x_6226_, 0);
lean_inc(v_a_6227_);
lean_dec_ref_known(v___x_6226_, 1);
v_val_6228_ = lean_ctor_get(v_he_x3f_6164_, 0);
lean_inc(v_val_6228_);
lean_dec_ref_known(v_he_x3f_6164_, 1);
v___x_6229_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5);
lean_inc_ref(v_e_x27_6163_);
v___x_6230_ = l_Lean_mkApp4(v___x_6229_, v_e_6162_, v_e_x27_6163_, v_val_6228_, v_a_6227_);
v___x_6231_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_6187_, v_e_x27_6163_, v___x_6230_, v_val_6181_, v_a_6165_, v_a_6166_, v_a_6167_, v_a_6168_, v_a_6169_, v_a_6170_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
lean_dec(v_val_6181_);
return v___x_6231_;
}
else
{
lean_object* v_a_6232_; lean_object* v___x_6233_; 
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_6162_);
v_a_6232_ = lean_ctor_get(v___x_6226_, 0);
lean_inc(v_a_6232_);
lean_dec_ref_known(v___x_6226_, 1);
v___x_6233_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_6187_, v_e_x27_6163_, v_a_6232_, v_val_6181_, v_a_6165_, v_a_6166_, v_a_6167_, v_a_6168_, v_a_6169_, v_a_6170_, v_a_6171_, v_a_6172_, v_a_6173_, v_a_6174_);
lean_dec(v_val_6181_);
return v___x_6233_;
}
}
else
{
lean_object* v_a_6234_; lean_object* v___x_6236_; uint8_t v_isShared_6237_; uint8_t v_isSharedCheck_6241_; 
lean_dec(v_val_6187_);
lean_dec(v_val_6181_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v_a_6234_ = lean_ctor_get(v___x_6226_, 0);
v_isSharedCheck_6241_ = !lean_is_exclusive(v___x_6226_);
if (v_isSharedCheck_6241_ == 0)
{
v___x_6236_ = v___x_6226_;
v_isShared_6237_ = v_isSharedCheck_6241_;
goto v_resetjp_6235_;
}
else
{
lean_inc(v_a_6234_);
lean_dec(v___x_6226_);
v___x_6236_ = lean_box(0);
v_isShared_6237_ = v_isSharedCheck_6241_;
goto v_resetjp_6235_;
}
v_resetjp_6235_:
{
lean_object* v___x_6239_; 
if (v_isShared_6237_ == 0)
{
v___x_6239_ = v___x_6236_;
goto v_reusejp_6238_;
}
else
{
lean_object* v_reuseFailAlloc_6240_; 
v_reuseFailAlloc_6240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6240_, 0, v_a_6234_);
v___x_6239_ = v_reuseFailAlloc_6240_;
goto v_reusejp_6238_;
}
v_reusejp_6238_:
{
return v___x_6239_;
}
}
}
}
}
else
{
lean_object* v_a_6242_; lean_object* v___x_6244_; uint8_t v_isShared_6245_; uint8_t v_isSharedCheck_6249_; 
lean_dec(v_val_6187_);
lean_dec(v_val_6181_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v_a_6242_ = lean_ctor_get(v___x_6188_, 0);
v_isSharedCheck_6249_ = !lean_is_exclusive(v___x_6188_);
if (v_isSharedCheck_6249_ == 0)
{
v___x_6244_ = v___x_6188_;
v_isShared_6245_ = v_isSharedCheck_6249_;
goto v_resetjp_6243_;
}
else
{
lean_inc(v_a_6242_);
lean_dec(v___x_6188_);
v___x_6244_ = lean_box(0);
v_isShared_6245_ = v_isSharedCheck_6249_;
goto v_resetjp_6243_;
}
v_resetjp_6243_:
{
lean_object* v___x_6247_; 
if (v_isShared_6245_ == 0)
{
v___x_6247_ = v___x_6244_;
goto v_reusejp_6246_;
}
else
{
lean_object* v_reuseFailAlloc_6248_; 
v_reuseFailAlloc_6248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6248_, 0, v_a_6242_);
v___x_6247_ = v_reuseFailAlloc_6248_;
goto v_reusejp_6246_;
}
v_reusejp_6246_:
{
return v___x_6247_;
}
}
}
}
else
{
lean_object* v___x_6250_; lean_object* v___x_6252_; 
lean_dec(v_a_6183_);
lean_dec(v_val_6181_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v___x_6250_ = lean_box(0);
if (v_isShared_6186_ == 0)
{
lean_ctor_set(v___x_6185_, 0, v___x_6250_);
v___x_6252_ = v___x_6185_;
goto v_reusejp_6251_;
}
else
{
lean_object* v_reuseFailAlloc_6253_; 
v_reuseFailAlloc_6253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6253_, 0, v___x_6250_);
v___x_6252_ = v_reuseFailAlloc_6253_;
goto v_reusejp_6251_;
}
v_reusejp_6251_:
{
return v___x_6252_;
}
}
}
}
else
{
lean_object* v_a_6255_; lean_object* v___x_6257_; uint8_t v_isShared_6258_; uint8_t v_isSharedCheck_6262_; 
lean_dec(v_val_6181_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v_a_6255_ = lean_ctor_get(v___x_6182_, 0);
v_isSharedCheck_6262_ = !lean_is_exclusive(v___x_6182_);
if (v_isSharedCheck_6262_ == 0)
{
v___x_6257_ = v___x_6182_;
v_isShared_6258_ = v_isSharedCheck_6262_;
goto v_resetjp_6256_;
}
else
{
lean_inc(v_a_6255_);
lean_dec(v___x_6182_);
v___x_6257_ = lean_box(0);
v_isShared_6258_ = v_isSharedCheck_6262_;
goto v_resetjp_6256_;
}
v_resetjp_6256_:
{
lean_object* v___x_6260_; 
if (v_isShared_6258_ == 0)
{
v___x_6260_ = v___x_6257_;
goto v_reusejp_6259_;
}
else
{
lean_object* v_reuseFailAlloc_6261_; 
v_reuseFailAlloc_6261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6261_, 0, v_a_6255_);
v___x_6260_ = v_reuseFailAlloc_6261_;
goto v_reusejp_6259_;
}
v_reusejp_6259_:
{
return v___x_6260_;
}
}
}
}
else
{
lean_object* v___x_6263_; lean_object* v___x_6265_; 
lean_dec(v_a_6177_);
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v___x_6263_ = lean_box(0);
if (v_isShared_6180_ == 0)
{
lean_ctor_set(v___x_6179_, 0, v___x_6263_);
v___x_6265_ = v___x_6179_;
goto v_reusejp_6264_;
}
else
{
lean_object* v_reuseFailAlloc_6266_; 
v_reuseFailAlloc_6266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6266_, 0, v___x_6263_);
v___x_6265_ = v_reuseFailAlloc_6266_;
goto v_reusejp_6264_;
}
v_reusejp_6264_:
{
return v___x_6265_;
}
}
}
}
else
{
lean_object* v_a_6268_; lean_object* v___x_6270_; uint8_t v_isShared_6271_; uint8_t v_isSharedCheck_6275_; 
lean_dec(v_he_x3f_6164_);
lean_dec_ref(v_e_x27_6163_);
lean_dec_ref(v_e_6162_);
v_a_6268_ = lean_ctor_get(v___x_6176_, 0);
v_isSharedCheck_6275_ = !lean_is_exclusive(v___x_6176_);
if (v_isSharedCheck_6275_ == 0)
{
v___x_6270_ = v___x_6176_;
v_isShared_6271_ = v_isSharedCheck_6275_;
goto v_resetjp_6269_;
}
else
{
lean_inc(v_a_6268_);
lean_dec(v___x_6176_);
v___x_6270_ = lean_box(0);
v_isShared_6271_ = v_isSharedCheck_6275_;
goto v_resetjp_6269_;
}
v_resetjp_6269_:
{
lean_object* v___x_6273_; 
if (v_isShared_6271_ == 0)
{
v___x_6273_ = v___x_6270_;
goto v_reusejp_6272_;
}
else
{
lean_object* v_reuseFailAlloc_6274_; 
v_reuseFailAlloc_6274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6274_, 0, v_a_6268_);
v___x_6273_ = v_reuseFailAlloc_6274_;
goto v_reusejp_6272_;
}
v_reusejp_6272_:
{
return v___x_6273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___boxed(lean_object* v_e_6276_, lean_object* v_e_x27_6277_, lean_object* v_he_x3f_6278_, lean_object* v_a_6279_, lean_object* v_a_6280_, lean_object* v_a_6281_, lean_object* v_a_6282_, lean_object* v_a_6283_, lean_object* v_a_6284_, lean_object* v_a_6285_, lean_object* v_a_6286_, lean_object* v_a_6287_, lean_object* v_a_6288_, lean_object* v_a_6289_){
_start:
{
lean_object* v_res_6290_; 
v_res_6290_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6276_, v_e_x27_6277_, v_he_x3f_6278_, v_a_6279_, v_a_6280_, v_a_6281_, v_a_6282_, v_a_6283_, v_a_6284_, v_a_6285_, v_a_6286_, v_a_6287_, v_a_6288_);
lean_dec(v_a_6288_);
lean_dec_ref(v_a_6287_);
lean_dec(v_a_6286_);
lean_dec_ref(v_a_6285_);
lean_dec(v_a_6284_);
lean_dec_ref(v_a_6283_);
lean_dec(v_a_6282_);
lean_dec_ref(v_a_6281_);
lean_dec(v_a_6280_);
lean_dec(v_a_6279_);
return v_res_6290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(lean_object* v_e_6291_, lean_object* v_a_6292_, lean_object* v_a_6293_, lean_object* v_a_6294_, lean_object* v_a_6295_, lean_object* v_a_6296_, lean_object* v_a_6297_, lean_object* v_a_6298_, lean_object* v_a_6299_, lean_object* v_a_6300_, lean_object* v_a_6301_){
_start:
{
lean_object* v___x_6303_; 
v___x_6303_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6292_, v_a_6300_);
if (lean_ptr_tag(v___x_6303_) == 0)
{
lean_object* v_a_6304_; lean_object* v_termMap_6305_; lean_object* v___x_6306_; 
v_a_6304_ = lean_ctor_get(v___x_6303_, 0);
lean_inc(v_a_6304_);
lean_dec_ref_known(v___x_6303_, 1);
v_termMap_6305_ = lean_ctor_get(v_a_6304_, 3);
lean_inc_ref(v_termMap_6305_);
lean_dec(v_a_6304_);
v___x_6306_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_6305_, v_e_6291_);
lean_dec_ref(v_termMap_6305_);
if (lean_obj_tag(v___x_6306_) == 1)
{
lean_object* v_val_6307_; lean_object* v___x_6309_; uint8_t v_isShared_6310_; uint8_t v_isSharedCheck_6317_; 
v_val_6307_ = lean_ctor_get(v___x_6306_, 0);
v_isSharedCheck_6317_ = !lean_is_exclusive(v___x_6306_);
if (v_isSharedCheck_6317_ == 0)
{
v___x_6309_ = v___x_6306_;
v_isShared_6310_ = v_isSharedCheck_6317_;
goto v_resetjp_6308_;
}
else
{
lean_inc(v_val_6307_);
lean_dec(v___x_6306_);
v___x_6309_ = lean_box(0);
v_isShared_6310_ = v_isSharedCheck_6317_;
goto v_resetjp_6308_;
}
v_resetjp_6308_:
{
lean_object* v_e_6311_; lean_object* v_h_6312_; lean_object* v___x_6314_; 
v_e_6311_ = lean_ctor_get(v_val_6307_, 0);
lean_inc_ref(v_e_6311_);
v_h_6312_ = lean_ctor_get(v_val_6307_, 1);
lean_inc_ref(v_h_6312_);
lean_dec(v_val_6307_);
if (v_isShared_6310_ == 0)
{
lean_ctor_set(v___x_6309_, 0, v_h_6312_);
v___x_6314_ = v___x_6309_;
goto v_reusejp_6313_;
}
else
{
lean_object* v_reuseFailAlloc_6316_; 
v_reuseFailAlloc_6316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6316_, 0, v_h_6312_);
v___x_6314_ = v_reuseFailAlloc_6316_;
goto v_reusejp_6313_;
}
v_reusejp_6313_:
{
lean_object* v___x_6315_; 
v___x_6315_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6291_, v_e_6311_, v___x_6314_, v_a_6292_, v_a_6293_, v_a_6294_, v_a_6295_, v_a_6296_, v_a_6297_, v_a_6298_, v_a_6299_, v_a_6300_, v_a_6301_);
return v___x_6315_;
}
}
}
else
{
lean_object* v___x_6318_; lean_object* v___x_6319_; 
lean_dec(v___x_6306_);
v___x_6318_ = lean_box(0);
lean_inc_ref(v_e_6291_);
v___x_6319_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6291_, v_e_6291_, v___x_6318_, v_a_6292_, v_a_6293_, v_a_6294_, v_a_6295_, v_a_6296_, v_a_6297_, v_a_6298_, v_a_6299_, v_a_6300_, v_a_6301_);
return v___x_6319_;
}
}
else
{
lean_object* v_a_6320_; lean_object* v___x_6322_; uint8_t v_isShared_6323_; uint8_t v_isSharedCheck_6327_; 
lean_dec_ref(v_e_6291_);
v_a_6320_ = lean_ctor_get(v___x_6303_, 0);
v_isSharedCheck_6327_ = !lean_is_exclusive(v___x_6303_);
if (v_isSharedCheck_6327_ == 0)
{
v___x_6322_ = v___x_6303_;
v_isShared_6323_ = v_isSharedCheck_6327_;
goto v_resetjp_6321_;
}
else
{
lean_inc(v_a_6320_);
lean_dec(v___x_6303_);
v___x_6322_ = lean_box(0);
v_isShared_6323_ = v_isSharedCheck_6327_;
goto v_resetjp_6321_;
}
v_resetjp_6321_:
{
lean_object* v___x_6325_; 
if (v_isShared_6323_ == 0)
{
v___x_6325_ = v___x_6322_;
goto v_reusejp_6324_;
}
else
{
lean_object* v_reuseFailAlloc_6326_; 
v_reuseFailAlloc_6326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6326_, 0, v_a_6320_);
v___x_6325_ = v_reuseFailAlloc_6326_;
goto v_reusejp_6324_;
}
v_reusejp_6324_:
{
return v___x_6325_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq___boxed(lean_object* v_e_6328_, lean_object* v_a_6329_, lean_object* v_a_6330_, lean_object* v_a_6331_, lean_object* v_a_6332_, lean_object* v_a_6333_, lean_object* v_a_6334_, lean_object* v_a_6335_, lean_object* v_a_6336_, lean_object* v_a_6337_, lean_object* v_a_6338_, lean_object* v_a_6339_){
_start:
{
lean_object* v_res_6340_; 
v_res_6340_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6328_, v_a_6329_, v_a_6330_, v_a_6331_, v_a_6332_, v_a_6333_, v_a_6334_, v_a_6335_, v_a_6336_, v_a_6337_, v_a_6338_);
lean_dec(v_a_6338_);
lean_dec_ref(v_a_6337_);
lean_dec(v_a_6336_);
lean_dec_ref(v_a_6335_);
lean_dec(v_a_6334_);
lean_dec_ref(v_a_6333_);
lean_dec(v_a_6332_);
lean_dec_ref(v_a_6331_);
lean_dec(v_a_6330_);
lean_dec(v_a_6329_);
return v_res_6340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(lean_object* v_e_6341_, lean_object* v_a_6342_, lean_object* v_a_6343_, lean_object* v_a_6344_, lean_object* v_a_6345_, lean_object* v_a_6346_, lean_object* v_a_6347_, lean_object* v_a_6348_, lean_object* v_a_6349_, lean_object* v_a_6350_, lean_object* v_a_6351_){
_start:
{
lean_object* v___x_6353_; 
v___x_6353_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6341_, v_a_6342_, v_a_6343_, v_a_6344_, v_a_6345_, v_a_6346_, v_a_6347_, v_a_6348_, v_a_6349_, v_a_6350_, v_a_6351_);
return v___x_6353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___boxed(lean_object* v_e_6354_, lean_object* v_a_6355_, lean_object* v_a_6356_, lean_object* v_a_6357_, lean_object* v_a_6358_, lean_object* v_a_6359_, lean_object* v_a_6360_, lean_object* v_a_6361_, lean_object* v_a_6362_, lean_object* v_a_6363_, lean_object* v_a_6364_, lean_object* v_a_6365_){
_start:
{
lean_object* v_res_6366_; 
v_res_6366_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(v_e_6354_, v_a_6355_, v_a_6356_, v_a_6357_, v_a_6358_, v_a_6359_, v_a_6360_, v_a_6361_, v_a_6362_, v_a_6363_, v_a_6364_);
lean_dec(v_a_6364_);
lean_dec_ref(v_a_6363_);
lean_dec(v_a_6362_);
lean_dec_ref(v_a_6361_);
lean_dec(v_a_6360_);
lean_dec_ref(v_a_6359_);
lean_dec(v_a_6358_);
lean_dec_ref(v_a_6357_);
lean_dec(v_a_6356_);
lean_dec(v_a_6355_);
return v_res_6366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_6374_; lean_object* v___x_6375_; lean_object* v___x_6376_; 
v___f_6374_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6375_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6376_ = l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_6375_, v___f_6374_);
return v___x_6376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9____boxed(lean_object* v_a_6377_){
_start:
{
lean_object* v_res_6378_; 
v_res_6378_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_();
return v_res_6378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(lean_object* v_e_6379_, lean_object* v_a_6380_, lean_object* v_a_6381_, lean_object* v_a_6382_, lean_object* v_a_6383_, lean_object* v_a_6384_, lean_object* v_a_6385_, lean_object* v_a_6386_, lean_object* v_a_6387_, lean_object* v_a_6388_, lean_object* v_a_6389_){
_start:
{
lean_object* v___x_6391_; 
v___x_6391_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6379_, v_a_6380_, v_a_6381_, v_a_6382_, v_a_6383_, v_a_6384_, v_a_6385_, v_a_6386_, v_a_6387_, v_a_6388_, v_a_6389_);
return v___x_6391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___boxed(lean_object* v_e_6392_, lean_object* v_a_6393_, lean_object* v_a_6394_, lean_object* v_a_6395_, lean_object* v_a_6396_, lean_object* v_a_6397_, lean_object* v_a_6398_, lean_object* v_a_6399_, lean_object* v_a_6400_, lean_object* v_a_6401_, lean_object* v_a_6402_, lean_object* v_a_6403_){
_start:
{
lean_object* v_res_6404_; 
v_res_6404_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(v_e_6392_, v_a_6393_, v_a_6394_, v_a_6395_, v_a_6396_, v_a_6397_, v_a_6398_, v_a_6399_, v_a_6400_, v_a_6401_, v_a_6402_);
lean_dec(v_a_6402_);
lean_dec_ref(v_a_6401_);
lean_dec(v_a_6400_);
lean_dec_ref(v_a_6399_);
lean_dec(v_a_6398_);
lean_dec_ref(v_a_6397_);
lean_dec(v_a_6396_);
lean_dec_ref(v_a_6395_);
lean_dec(v_a_6394_);
lean_dec(v_a_6393_);
return v_res_6404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_6411_; lean_object* v___x_6412_; lean_object* v___x_6413_; 
v___f_6411_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6412_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_));
v___x_6413_ = l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_6412_, v___f_6411_);
return v___x_6413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9____boxed(lean_object* v_a_6414_){
_start:
{
lean_object* v_res_6415_; 
v_res_6415_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_();
return v_res_6415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(lean_object* v_e_6416_, lean_object* v_a_6417_, lean_object* v_a_6418_){
_start:
{
lean_object* v___x_6420_; 
v___x_6420_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6417_, v_a_6418_);
if (lean_ptr_tag(v___x_6420_) == 0)
{
lean_object* v_a_6421_; lean_object* v___x_6423_; uint8_t v_isShared_6424_; uint8_t v_isSharedCheck_6430_; 
v_a_6421_ = lean_ctor_get(v___x_6420_, 0);
v_isSharedCheck_6430_ = !lean_is_exclusive(v___x_6420_);
if (v_isSharedCheck_6430_ == 0)
{
v___x_6423_ = v___x_6420_;
v_isShared_6424_ = v_isSharedCheck_6430_;
goto v_resetjp_6422_;
}
else
{
lean_inc(v_a_6421_);
lean_dec(v___x_6420_);
v___x_6423_ = lean_box(0);
v_isShared_6424_ = v_isSharedCheck_6430_;
goto v_resetjp_6422_;
}
v_resetjp_6422_:
{
lean_object* v_termMap_6425_; lean_object* v___x_6426_; lean_object* v___x_6428_; 
v_termMap_6425_ = lean_ctor_get(v_a_6421_, 3);
lean_inc_ref(v_termMap_6425_);
lean_dec(v_a_6421_);
v___x_6426_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_6425_, v_e_6416_);
lean_dec_ref(v_termMap_6425_);
if (v_isShared_6424_ == 0)
{
lean_ctor_set(v___x_6423_, 0, v___x_6426_);
v___x_6428_ = v___x_6423_;
goto v_reusejp_6427_;
}
else
{
lean_object* v_reuseFailAlloc_6429_; 
v_reuseFailAlloc_6429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6429_, 0, v___x_6426_);
v___x_6428_ = v_reuseFailAlloc_6429_;
goto v_reusejp_6427_;
}
v_reusejp_6427_:
{
return v___x_6428_;
}
}
}
else
{
lean_object* v_a_6431_; lean_object* v___x_6433_; uint8_t v_isShared_6434_; uint8_t v_isSharedCheck_6438_; 
v_a_6431_ = lean_ctor_get(v___x_6420_, 0);
v_isSharedCheck_6438_ = !lean_is_exclusive(v___x_6420_);
if (v_isSharedCheck_6438_ == 0)
{
v___x_6433_ = v___x_6420_;
v_isShared_6434_ = v_isSharedCheck_6438_;
goto v_resetjp_6432_;
}
else
{
lean_inc(v_a_6431_);
lean_dec(v___x_6420_);
v___x_6433_ = lean_box(0);
v_isShared_6434_ = v_isSharedCheck_6438_;
goto v_resetjp_6432_;
}
v_resetjp_6432_:
{
lean_object* v___x_6436_; 
if (v_isShared_6434_ == 0)
{
v___x_6436_ = v___x_6433_;
goto v_reusejp_6435_;
}
else
{
lean_object* v_reuseFailAlloc_6437_; 
v_reuseFailAlloc_6437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6437_, 0, v_a_6431_);
v___x_6436_ = v_reuseFailAlloc_6437_;
goto v_reusejp_6435_;
}
v_reusejp_6435_:
{
return v___x_6436_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg___boxed(lean_object* v_e_6439_, lean_object* v_a_6440_, lean_object* v_a_6441_, lean_object* v_a_6442_){
_start:
{
lean_object* v_res_6443_; 
v_res_6443_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_6439_, v_a_6440_, v_a_6441_);
lean_dec_ref(v_a_6441_);
lean_dec(v_a_6440_);
lean_dec_ref(v_e_6439_);
return v_res_6443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(lean_object* v_e_6444_, lean_object* v_a_6445_, lean_object* v_a_6446_, lean_object* v_a_6447_, lean_object* v_a_6448_, lean_object* v_a_6449_, lean_object* v_a_6450_, lean_object* v_a_6451_, lean_object* v_a_6452_, lean_object* v_a_6453_, lean_object* v_a_6454_){
_start:
{
lean_object* v___x_6456_; 
v___x_6456_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_6444_, v_a_6445_, v_a_6453_);
return v___x_6456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___boxed(lean_object* v_e_6457_, lean_object* v_a_6458_, lean_object* v_a_6459_, lean_object* v_a_6460_, lean_object* v_a_6461_, lean_object* v_a_6462_, lean_object* v_a_6463_, lean_object* v_a_6464_, lean_object* v_a_6465_, lean_object* v_a_6466_, lean_object* v_a_6467_, lean_object* v_a_6468_){
_start:
{
lean_object* v_res_6469_; 
v_res_6469_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(v_e_6457_, v_a_6458_, v_a_6459_, v_a_6460_, v_a_6461_, v_a_6462_, v_a_6463_, v_a_6464_, v_a_6465_, v_a_6466_, v_a_6467_);
lean_dec(v_a_6467_);
lean_dec_ref(v_a_6466_);
lean_dec(v_a_6465_);
lean_dec_ref(v_a_6464_);
lean_dec(v_a_6463_);
lean_dec_ref(v_a_6462_);
lean_dec(v_a_6461_);
lean_dec_ref(v_a_6460_);
lean_dec(v_a_6459_);
lean_dec(v_a_6458_);
lean_dec_ref(v_e_6457_);
return v_res_6469_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8(void){
_start:
{
uint8_t v___x_6494_; lean_object* v___x_6495_; lean_object* v___x_6496_; 
v___x_6494_ = 0;
v___x_6495_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_6496_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6496_, 0, v___x_6495_);
lean_ctor_set_uint8(v___x_6496_, sizeof(void*)*1, v___x_6494_);
return v___x_6496_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10(void){
_start:
{
lean_object* v___x_6498_; lean_object* v___x_6499_; 
v___x_6498_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__9));
v___x_6499_ = l_Lean_stringToMessageData(v___x_6498_);
return v___x_6499_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(lean_object* v_a_6500_, lean_object* v_b_6501_, lean_object* v_h_6502_, lean_object* v_a_6503_, lean_object* v_a_6504_, lean_object* v_a_6505_, lean_object* v_a_6506_, lean_object* v_a_6507_, lean_object* v_a_6508_, lean_object* v_a_6509_, lean_object* v_a_6510_, lean_object* v_a_6511_, lean_object* v_a_6512_){
_start:
{
lean_object* v___y_6515_; lean_object* v___y_6516_; lean_object* v___y_6517_; lean_object* v___y_6518_; lean_object* v___y_6519_; lean_object* v___y_6520_; lean_object* v___y_6521_; lean_object* v___y_6522_; lean_object* v___y_6523_; lean_object* v___y_6524_; lean_object* v___y_6525_; lean_object* v___x_6613_; 
v___x_6613_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_a_6500_, v_a_6503_, v_a_6511_);
if (lean_ptr_tag(v___x_6613_) == 0)
{
lean_object* v_a_6614_; lean_object* v___x_6616_; uint8_t v_isShared_6617_; uint8_t v_isSharedCheck_6660_; 
v_a_6614_ = lean_ctor_get(v___x_6613_, 0);
v_isSharedCheck_6660_ = !lean_is_exclusive(v___x_6613_);
if (v_isSharedCheck_6660_ == 0)
{
v___x_6616_ = v___x_6613_;
v_isShared_6617_ = v_isSharedCheck_6660_;
goto v_resetjp_6615_;
}
else
{
lean_inc(v_a_6614_);
lean_dec(v___x_6613_);
v___x_6616_ = lean_box(0);
v_isShared_6617_ = v_isSharedCheck_6660_;
goto v_resetjp_6615_;
}
v_resetjp_6615_:
{
if (lean_obj_tag(v_a_6614_) == 1)
{
lean_object* v_val_6618_; lean_object* v___x_6619_; 
lean_del_object(v___x_6616_);
v_val_6618_ = lean_ctor_get(v_a_6614_, 0);
lean_inc(v_val_6618_);
lean_dec_ref_known(v_a_6614_, 1);
v___x_6619_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_b_6501_, v_a_6503_, v_a_6511_);
if (lean_ptr_tag(v___x_6619_) == 0)
{
lean_object* v_a_6620_; lean_object* v___x_6622_; uint8_t v_isShared_6623_; uint8_t v_isSharedCheck_6647_; 
v_a_6620_ = lean_ctor_get(v___x_6619_, 0);
v_isSharedCheck_6647_ = !lean_is_exclusive(v___x_6619_);
if (v_isSharedCheck_6647_ == 0)
{
v___x_6622_ = v___x_6619_;
v_isShared_6623_ = v_isSharedCheck_6647_;
goto v_resetjp_6621_;
}
else
{
lean_inc(v_a_6620_);
lean_dec(v___x_6619_);
v___x_6622_ = lean_box(0);
v_isShared_6623_ = v_isSharedCheck_6647_;
goto v_resetjp_6621_;
}
v_resetjp_6621_:
{
if (lean_obj_tag(v_a_6620_) == 1)
{
lean_object* v_val_6624_; uint8_t v___x_6625_; 
v_val_6624_ = lean_ctor_get(v_a_6620_, 0);
lean_inc(v_val_6624_);
lean_dec_ref_known(v_a_6620_, 1);
v___x_6625_ = lean_nat_dec_eq(v_val_6618_, v_val_6624_);
lean_dec(v_val_6624_);
if (v___x_6625_ == 0)
{
lean_object* v___x_6626_; lean_object* v___x_6628_; 
lean_dec(v_val_6618_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v___x_6626_ = lean_box(0);
if (v_isShared_6623_ == 0)
{
lean_ctor_set(v___x_6622_, 0, v___x_6626_);
v___x_6628_ = v___x_6622_;
goto v_reusejp_6627_;
}
else
{
lean_object* v_reuseFailAlloc_6629_; 
v_reuseFailAlloc_6629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6629_, 0, v___x_6626_);
v___x_6628_ = v_reuseFailAlloc_6629_;
goto v_reusejp_6627_;
}
v_reusejp_6627_:
{
return v___x_6628_;
}
}
else
{
lean_object* v_toCold_6630_; lean_object* v_options_6631_; uint8_t v_hasTrace_6632_; 
lean_del_object(v___x_6622_);
v_toCold_6630_ = lean_ctor_get(v_a_6511_, 0);
v_options_6631_ = lean_ctor_get(v_toCold_6630_, 2);
v_hasTrace_6632_ = lean_ctor_get_uint8(v_options_6631_, sizeof(void*)*1);
if (v_hasTrace_6632_ == 0)
{
v___y_6515_ = v_val_6618_;
v___y_6516_ = v_a_6503_;
v___y_6517_ = v_a_6504_;
v___y_6518_ = v_a_6505_;
v___y_6519_ = v_a_6506_;
v___y_6520_ = v_a_6507_;
v___y_6521_ = v_a_6508_;
v___y_6522_ = v_a_6509_;
v___y_6523_ = v_a_6510_;
v___y_6524_ = v_a_6511_;
v___y_6525_ = v_a_6512_;
goto v___jp_6514_;
}
else
{
lean_object* v_inheritedTraceOptions_6633_; lean_object* v___x_6634_; lean_object* v___x_6635_; uint8_t v___x_6636_; 
v_inheritedTraceOptions_6633_ = lean_ctor_get(v_toCold_6630_, 11);
v___x_6634_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_6635_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_6636_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6633_, v_options_6631_, v___x_6635_);
if (v___x_6636_ == 0)
{
v___y_6515_ = v_val_6618_;
v___y_6516_ = v_a_6503_;
v___y_6517_ = v_a_6504_;
v___y_6518_ = v_a_6505_;
v___y_6519_ = v_a_6506_;
v___y_6520_ = v_a_6507_;
v___y_6521_ = v_a_6508_;
v___y_6522_ = v_a_6509_;
v___y_6523_ = v_a_6510_;
v___y_6524_ = v_a_6511_;
v___y_6525_ = v_a_6512_;
goto v___jp_6514_;
}
else
{
lean_object* v___x_6637_; lean_object* v___x_6638_; lean_object* v___x_6639_; lean_object* v___x_6640_; lean_object* v___x_6641_; lean_object* v___x_6642_; 
lean_inc_ref(v_a_6500_);
v___x_6637_ = l_Lean_MessageData_ofExpr(v_a_6500_);
v___x_6638_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10);
v___x_6639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6639_, 0, v___x_6637_);
lean_ctor_set(v___x_6639_, 1, v___x_6638_);
lean_inc_ref(v_b_6501_);
v___x_6640_ = l_Lean_MessageData_ofExpr(v_b_6501_);
v___x_6641_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6641_, 0, v___x_6639_);
lean_ctor_set(v___x_6641_, 1, v___x_6640_);
v___x_6642_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_6634_, v___x_6641_, v_a_6509_, v_a_6510_, v_a_6511_, v_a_6512_);
if (lean_ptr_tag(v___x_6642_) == 0)
{
lean_dec_ref_known(v___x_6642_, 1);
v___y_6515_ = v_val_6618_;
v___y_6516_ = v_a_6503_;
v___y_6517_ = v_a_6504_;
v___y_6518_ = v_a_6505_;
v___y_6519_ = v_a_6506_;
v___y_6520_ = v_a_6507_;
v___y_6521_ = v_a_6508_;
v___y_6522_ = v_a_6509_;
v___y_6523_ = v_a_6510_;
v___y_6524_ = v_a_6511_;
v___y_6525_ = v_a_6512_;
goto v___jp_6514_;
}
else
{
lean_dec(v_val_6618_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
return v___x_6642_;
}
}
}
}
}
else
{
lean_object* v___x_6643_; lean_object* v___x_6645_; 
lean_dec(v_a_6620_);
lean_dec(v_val_6618_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v___x_6643_ = lean_box(0);
if (v_isShared_6623_ == 0)
{
lean_ctor_set(v___x_6622_, 0, v___x_6643_);
v___x_6645_ = v___x_6622_;
goto v_reusejp_6644_;
}
else
{
lean_object* v_reuseFailAlloc_6646_; 
v_reuseFailAlloc_6646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6646_, 0, v___x_6643_);
v___x_6645_ = v_reuseFailAlloc_6646_;
goto v_reusejp_6644_;
}
v_reusejp_6644_:
{
return v___x_6645_;
}
}
}
}
else
{
lean_object* v_a_6648_; lean_object* v___x_6650_; uint8_t v_isShared_6651_; uint8_t v_isSharedCheck_6655_; 
lean_dec(v_val_6618_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6648_ = lean_ctor_get(v___x_6619_, 0);
v_isSharedCheck_6655_ = !lean_is_exclusive(v___x_6619_);
if (v_isSharedCheck_6655_ == 0)
{
v___x_6650_ = v___x_6619_;
v_isShared_6651_ = v_isSharedCheck_6655_;
goto v_resetjp_6649_;
}
else
{
lean_inc(v_a_6648_);
lean_dec(v___x_6619_);
v___x_6650_ = lean_box(0);
v_isShared_6651_ = v_isSharedCheck_6655_;
goto v_resetjp_6649_;
}
v_resetjp_6649_:
{
lean_object* v___x_6653_; 
if (v_isShared_6651_ == 0)
{
v___x_6653_ = v___x_6650_;
goto v_reusejp_6652_;
}
else
{
lean_object* v_reuseFailAlloc_6654_; 
v_reuseFailAlloc_6654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6654_, 0, v_a_6648_);
v___x_6653_ = v_reuseFailAlloc_6654_;
goto v_reusejp_6652_;
}
v_reusejp_6652_:
{
return v___x_6653_;
}
}
}
}
else
{
lean_object* v___x_6656_; lean_object* v___x_6658_; 
lean_dec(v_a_6614_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v___x_6656_ = lean_box(0);
if (v_isShared_6617_ == 0)
{
lean_ctor_set(v___x_6616_, 0, v___x_6656_);
v___x_6658_ = v___x_6616_;
goto v_reusejp_6657_;
}
else
{
lean_object* v_reuseFailAlloc_6659_; 
v_reuseFailAlloc_6659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6659_, 0, v___x_6656_);
v___x_6658_ = v_reuseFailAlloc_6659_;
goto v_reusejp_6657_;
}
v_reusejp_6657_:
{
return v___x_6658_;
}
}
}
}
else
{
lean_object* v_a_6661_; lean_object* v___x_6663_; uint8_t v_isShared_6664_; uint8_t v_isSharedCheck_6668_; 
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6661_ = lean_ctor_get(v___x_6613_, 0);
v_isSharedCheck_6668_ = !lean_is_exclusive(v___x_6613_);
if (v_isSharedCheck_6668_ == 0)
{
v___x_6663_ = v___x_6613_;
v_isShared_6664_ = v_isSharedCheck_6668_;
goto v_resetjp_6662_;
}
else
{
lean_inc(v_a_6661_);
lean_dec(v___x_6613_);
v___x_6663_ = lean_box(0);
v_isShared_6664_ = v_isSharedCheck_6668_;
goto v_resetjp_6662_;
}
v_resetjp_6662_:
{
lean_object* v___x_6666_; 
if (v_isShared_6664_ == 0)
{
v___x_6666_ = v___x_6663_;
goto v_reusejp_6665_;
}
else
{
lean_object* v_reuseFailAlloc_6667_; 
v_reuseFailAlloc_6667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6667_, 0, v_a_6661_);
v___x_6666_ = v_reuseFailAlloc_6667_;
goto v_reusejp_6665_;
}
v_reusejp_6665_:
{
return v___x_6666_;
}
}
}
v___jp_6514_:
{
lean_object* v___x_6526_; 
lean_inc_ref(v_a_6500_);
v___x_6526_ = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_a_6500_, v___y_6515_, v___y_6516_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6526_) == 0)
{
lean_object* v_a_6527_; lean_object* v___x_6528_; 
v_a_6527_ = lean_ctor_get(v___x_6526_, 0);
lean_inc(v_a_6527_);
lean_dec_ref_known(v___x_6526_, 1);
lean_inc_ref(v_b_6501_);
v___x_6528_ = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_b_6501_, v___y_6515_, v___y_6516_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6528_) == 0)
{
lean_object* v_a_6529_; lean_object* v___x_6530_; 
v_a_6529_ = lean_ctor_get(v___x_6528_, 0);
lean_inc(v_a_6529_);
lean_dec_ref_known(v___x_6528_, 1);
v___x_6530_ = l_Lean_Meta_Grind_Order_isRing(v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6530_) == 0)
{
lean_object* v_a_6531_; uint8_t v___x_6532_; 
v_a_6531_ = lean_ctor_get(v___x_6530_, 0);
lean_inc(v_a_6531_);
lean_dec_ref_known(v___x_6530_, 1);
v___x_6532_ = lean_unbox(v_a_6531_);
if (v___x_6532_ == 0)
{
lean_object* v___x_6533_; lean_object* v___x_6534_; 
v___x_6533_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1));
v___x_6534_ = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_6533_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6534_) == 0)
{
lean_object* v_a_6535_; lean_object* v___x_6536_; lean_object* v___x_6537_; lean_object* v___x_6538_; 
v_a_6535_ = lean_ctor_get(v___x_6534_, 0);
lean_inc(v_a_6535_);
lean_dec_ref_known(v___x_6534_, 1);
lean_inc_ref(v_h_6502_);
lean_inc_ref(v_b_6501_);
lean_inc_ref(v_a_6500_);
v___x_6536_ = l_Lean_mkApp3(v_a_6535_, v_a_6500_, v_b_6501_, v_h_6502_);
v___x_6537_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3));
v___x_6538_ = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_6537_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6538_) == 0)
{
lean_object* v_a_6539_; lean_object* v___x_6540_; lean_object* v___x_6541_; lean_object* v___x_6542_; uint8_t v___x_6543_; lean_object* v___x_6544_; 
v_a_6539_ = lean_ctor_get(v___x_6538_, 0);
lean_inc(v_a_6539_);
lean_dec_ref_known(v___x_6538_, 1);
v___x_6540_ = l_Lean_mkApp3(v_a_6539_, v_a_6500_, v_b_6501_, v_h_6502_);
v___x_6541_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_6542_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6542_, 0, v___x_6541_);
v___x_6543_ = lean_unbox(v_a_6531_);
lean_dec(v_a_6531_);
lean_ctor_set_uint8(v___x_6542_, sizeof(void*)*1, v___x_6543_);
lean_inc_ref(v___x_6542_);
lean_inc(v_a_6529_);
lean_inc(v_a_6527_);
v___x_6544_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6527_, v_a_6529_, v___x_6542_, v___x_6536_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6544_) == 0)
{
lean_object* v___x_6545_; 
lean_dec_ref_known(v___x_6544_, 1);
v___x_6545_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6529_, v_a_6527_, v___x_6542_, v___x_6540_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
lean_dec(v___y_6515_);
return v___x_6545_;
}
else
{
lean_dec_ref_known(v___x_6542_, 1);
lean_dec_ref(v___x_6540_);
lean_dec(v_a_6529_);
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
return v___x_6544_;
}
}
else
{
lean_object* v_a_6546_; lean_object* v___x_6548_; uint8_t v_isShared_6549_; uint8_t v_isSharedCheck_6553_; 
lean_dec_ref(v___x_6536_);
lean_dec(v_a_6531_);
lean_dec(v_a_6529_);
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6546_ = lean_ctor_get(v___x_6538_, 0);
v_isSharedCheck_6553_ = !lean_is_exclusive(v___x_6538_);
if (v_isSharedCheck_6553_ == 0)
{
v___x_6548_ = v___x_6538_;
v_isShared_6549_ = v_isSharedCheck_6553_;
goto v_resetjp_6547_;
}
else
{
lean_inc(v_a_6546_);
lean_dec(v___x_6538_);
v___x_6548_ = lean_box(0);
v_isShared_6549_ = v_isSharedCheck_6553_;
goto v_resetjp_6547_;
}
v_resetjp_6547_:
{
lean_object* v___x_6551_; 
if (v_isShared_6549_ == 0)
{
v___x_6551_ = v___x_6548_;
goto v_reusejp_6550_;
}
else
{
lean_object* v_reuseFailAlloc_6552_; 
v_reuseFailAlloc_6552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6552_, 0, v_a_6546_);
v___x_6551_ = v_reuseFailAlloc_6552_;
goto v_reusejp_6550_;
}
v_reusejp_6550_:
{
return v___x_6551_;
}
}
}
}
else
{
lean_object* v_a_6554_; lean_object* v___x_6556_; uint8_t v_isShared_6557_; uint8_t v_isSharedCheck_6561_; 
lean_dec(v_a_6531_);
lean_dec(v_a_6529_);
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6554_ = lean_ctor_get(v___x_6534_, 0);
v_isSharedCheck_6561_ = !lean_is_exclusive(v___x_6534_);
if (v_isSharedCheck_6561_ == 0)
{
v___x_6556_ = v___x_6534_;
v_isShared_6557_ = v_isSharedCheck_6561_;
goto v_resetjp_6555_;
}
else
{
lean_inc(v_a_6554_);
lean_dec(v___x_6534_);
v___x_6556_ = lean_box(0);
v_isShared_6557_ = v_isSharedCheck_6561_;
goto v_resetjp_6555_;
}
v_resetjp_6555_:
{
lean_object* v___x_6559_; 
if (v_isShared_6557_ == 0)
{
v___x_6559_ = v___x_6556_;
goto v_reusejp_6558_;
}
else
{
lean_object* v_reuseFailAlloc_6560_; 
v_reuseFailAlloc_6560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6560_, 0, v_a_6554_);
v___x_6559_ = v_reuseFailAlloc_6560_;
goto v_reusejp_6558_;
}
v_reusejp_6558_:
{
return v___x_6559_;
}
}
}
}
else
{
lean_object* v___x_6562_; lean_object* v___x_6563_; 
lean_dec(v_a_6531_);
v___x_6562_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5));
v___x_6563_ = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_6562_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6563_) == 0)
{
lean_object* v_a_6564_; lean_object* v___x_6565_; lean_object* v___x_6566_; lean_object* v___x_6567_; 
v_a_6564_ = lean_ctor_get(v___x_6563_, 0);
lean_inc(v_a_6564_);
lean_dec_ref_known(v___x_6563_, 1);
lean_inc_ref(v_h_6502_);
lean_inc_ref(v_b_6501_);
lean_inc_ref(v_a_6500_);
v___x_6565_ = l_Lean_mkApp3(v_a_6564_, v_a_6500_, v_b_6501_, v_h_6502_);
v___x_6566_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7));
v___x_6567_ = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_6566_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6567_) == 0)
{
lean_object* v_a_6568_; lean_object* v___x_6569_; lean_object* v___x_6570_; lean_object* v___x_6571_; 
v_a_6568_ = lean_ctor_get(v___x_6567_, 0);
lean_inc(v_a_6568_);
lean_dec_ref_known(v___x_6567_, 1);
v___x_6569_ = l_Lean_mkApp3(v_a_6568_, v_a_6500_, v_b_6501_, v_h_6502_);
v___x_6570_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8);
lean_inc(v_a_6529_);
lean_inc(v_a_6527_);
v___x_6571_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6527_, v_a_6529_, v___x_6570_, v___x_6565_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
if (lean_ptr_tag(v___x_6571_) == 0)
{
lean_object* v___x_6572_; 
lean_dec_ref_known(v___x_6571_, 1);
v___x_6572_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6529_, v_a_6527_, v___x_6570_, v___x_6569_, v___y_6515_, v___y_6516_, v___y_6517_, v___y_6518_, v___y_6519_, v___y_6520_, v___y_6521_, v___y_6522_, v___y_6523_, v___y_6524_, v___y_6525_);
lean_dec(v___y_6515_);
return v___x_6572_;
}
else
{
lean_dec_ref(v___x_6569_);
lean_dec(v_a_6529_);
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
return v___x_6571_;
}
}
else
{
lean_object* v_a_6573_; lean_object* v___x_6575_; uint8_t v_isShared_6576_; uint8_t v_isSharedCheck_6580_; 
lean_dec_ref(v___x_6565_);
lean_dec(v_a_6529_);
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6573_ = lean_ctor_get(v___x_6567_, 0);
v_isSharedCheck_6580_ = !lean_is_exclusive(v___x_6567_);
if (v_isSharedCheck_6580_ == 0)
{
v___x_6575_ = v___x_6567_;
v_isShared_6576_ = v_isSharedCheck_6580_;
goto v_resetjp_6574_;
}
else
{
lean_inc(v_a_6573_);
lean_dec(v___x_6567_);
v___x_6575_ = lean_box(0);
v_isShared_6576_ = v_isSharedCheck_6580_;
goto v_resetjp_6574_;
}
v_resetjp_6574_:
{
lean_object* v___x_6578_; 
if (v_isShared_6576_ == 0)
{
v___x_6578_ = v___x_6575_;
goto v_reusejp_6577_;
}
else
{
lean_object* v_reuseFailAlloc_6579_; 
v_reuseFailAlloc_6579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6579_, 0, v_a_6573_);
v___x_6578_ = v_reuseFailAlloc_6579_;
goto v_reusejp_6577_;
}
v_reusejp_6577_:
{
return v___x_6578_;
}
}
}
}
else
{
lean_object* v_a_6581_; lean_object* v___x_6583_; uint8_t v_isShared_6584_; uint8_t v_isSharedCheck_6588_; 
lean_dec(v_a_6529_);
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6581_ = lean_ctor_get(v___x_6563_, 0);
v_isSharedCheck_6588_ = !lean_is_exclusive(v___x_6563_);
if (v_isSharedCheck_6588_ == 0)
{
v___x_6583_ = v___x_6563_;
v_isShared_6584_ = v_isSharedCheck_6588_;
goto v_resetjp_6582_;
}
else
{
lean_inc(v_a_6581_);
lean_dec(v___x_6563_);
v___x_6583_ = lean_box(0);
v_isShared_6584_ = v_isSharedCheck_6588_;
goto v_resetjp_6582_;
}
v_resetjp_6582_:
{
lean_object* v___x_6586_; 
if (v_isShared_6584_ == 0)
{
v___x_6586_ = v___x_6583_;
goto v_reusejp_6585_;
}
else
{
lean_object* v_reuseFailAlloc_6587_; 
v_reuseFailAlloc_6587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6587_, 0, v_a_6581_);
v___x_6586_ = v_reuseFailAlloc_6587_;
goto v_reusejp_6585_;
}
v_reusejp_6585_:
{
return v___x_6586_;
}
}
}
}
}
else
{
lean_object* v_a_6589_; lean_object* v___x_6591_; uint8_t v_isShared_6592_; uint8_t v_isSharedCheck_6596_; 
lean_dec(v_a_6529_);
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6589_ = lean_ctor_get(v___x_6530_, 0);
v_isSharedCheck_6596_ = !lean_is_exclusive(v___x_6530_);
if (v_isSharedCheck_6596_ == 0)
{
v___x_6591_ = v___x_6530_;
v_isShared_6592_ = v_isSharedCheck_6596_;
goto v_resetjp_6590_;
}
else
{
lean_inc(v_a_6589_);
lean_dec(v___x_6530_);
v___x_6591_ = lean_box(0);
v_isShared_6592_ = v_isSharedCheck_6596_;
goto v_resetjp_6590_;
}
v_resetjp_6590_:
{
lean_object* v___x_6594_; 
if (v_isShared_6592_ == 0)
{
v___x_6594_ = v___x_6591_;
goto v_reusejp_6593_;
}
else
{
lean_object* v_reuseFailAlloc_6595_; 
v_reuseFailAlloc_6595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6595_, 0, v_a_6589_);
v___x_6594_ = v_reuseFailAlloc_6595_;
goto v_reusejp_6593_;
}
v_reusejp_6593_:
{
return v___x_6594_;
}
}
}
}
else
{
lean_object* v_a_6597_; lean_object* v___x_6599_; uint8_t v_isShared_6600_; uint8_t v_isSharedCheck_6604_; 
lean_dec(v_a_6527_);
lean_dec(v___y_6515_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6597_ = lean_ctor_get(v___x_6528_, 0);
v_isSharedCheck_6604_ = !lean_is_exclusive(v___x_6528_);
if (v_isSharedCheck_6604_ == 0)
{
v___x_6599_ = v___x_6528_;
v_isShared_6600_ = v_isSharedCheck_6604_;
goto v_resetjp_6598_;
}
else
{
lean_inc(v_a_6597_);
lean_dec(v___x_6528_);
v___x_6599_ = lean_box(0);
v_isShared_6600_ = v_isSharedCheck_6604_;
goto v_resetjp_6598_;
}
v_resetjp_6598_:
{
lean_object* v___x_6602_; 
if (v_isShared_6600_ == 0)
{
v___x_6602_ = v___x_6599_;
goto v_reusejp_6601_;
}
else
{
lean_object* v_reuseFailAlloc_6603_; 
v_reuseFailAlloc_6603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6603_, 0, v_a_6597_);
v___x_6602_ = v_reuseFailAlloc_6603_;
goto v_reusejp_6601_;
}
v_reusejp_6601_:
{
return v___x_6602_;
}
}
}
}
else
{
lean_object* v_a_6605_; lean_object* v___x_6607_; uint8_t v_isShared_6608_; uint8_t v_isSharedCheck_6612_; 
lean_dec(v___y_6515_);
lean_dec_ref(v_h_6502_);
lean_dec_ref(v_b_6501_);
lean_dec_ref(v_a_6500_);
v_a_6605_ = lean_ctor_get(v___x_6526_, 0);
v_isSharedCheck_6612_ = !lean_is_exclusive(v___x_6526_);
if (v_isSharedCheck_6612_ == 0)
{
v___x_6607_ = v___x_6526_;
v_isShared_6608_ = v_isSharedCheck_6612_;
goto v_resetjp_6606_;
}
else
{
lean_inc(v_a_6605_);
lean_dec(v___x_6526_);
v___x_6607_ = lean_box(0);
v_isShared_6608_ = v_isSharedCheck_6612_;
goto v_resetjp_6606_;
}
v_resetjp_6606_:
{
lean_object* v___x_6610_; 
if (v_isShared_6608_ == 0)
{
v___x_6610_ = v___x_6607_;
goto v_reusejp_6609_;
}
else
{
lean_object* v_reuseFailAlloc_6611_; 
v_reuseFailAlloc_6611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6611_, 0, v_a_6605_);
v___x_6610_ = v_reuseFailAlloc_6611_;
goto v_reusejp_6609_;
}
v_reusejp_6609_:
{
return v___x_6610_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___boxed(lean_object* v_a_6669_, lean_object* v_b_6670_, lean_object* v_h_6671_, lean_object* v_a_6672_, lean_object* v_a_6673_, lean_object* v_a_6674_, lean_object* v_a_6675_, lean_object* v_a_6676_, lean_object* v_a_6677_, lean_object* v_a_6678_, lean_object* v_a_6679_, lean_object* v_a_6680_, lean_object* v_a_6681_, lean_object* v_a_6682_){
_start:
{
lean_object* v_res_6683_; 
v_res_6683_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_6669_, v_b_6670_, v_h_6671_, v_a_6672_, v_a_6673_, v_a_6674_, v_a_6675_, v_a_6676_, v_a_6677_, v_a_6678_, v_a_6679_, v_a_6680_, v_a_6681_);
lean_dec(v_a_6681_);
lean_dec_ref(v_a_6680_);
lean_dec(v_a_6679_);
lean_dec_ref(v_a_6678_);
lean_dec(v_a_6677_);
lean_dec_ref(v_a_6676_);
lean_dec(v_a_6675_);
lean_dec_ref(v_a_6674_);
lean_dec(v_a_6673_);
lean_dec(v_a_6672_);
return v_res_6683_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6(void){
_start:
{
lean_object* v___x_6699_; lean_object* v___x_6700_; lean_object* v___x_6701_; 
v___x_6699_ = lean_box(0);
v___x_6700_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__5));
v___x_6701_ = l_Lean_mkConst(v___x_6700_, v___x_6699_);
return v___x_6701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq(lean_object* v_a_6702_, lean_object* v_b_6703_, lean_object* v_a_6704_, lean_object* v_a_6705_, lean_object* v_a_6706_, lean_object* v_a_6707_, lean_object* v_a_6708_, lean_object* v_a_6709_, lean_object* v_a_6710_, lean_object* v_a_6711_, lean_object* v_a_6712_, lean_object* v_a_6713_){
_start:
{
size_t v___x_6715_; size_t v___x_6716_; uint8_t v___x_6717_; 
v___x_6715_ = lean_ptr_addr(v_a_6702_);
v___x_6716_ = lean_ptr_addr(v_b_6703_);
v___x_6717_ = lean_usize_dec_eq(v___x_6715_, v___x_6716_);
if (v___x_6717_ == 0)
{
lean_object* v___x_6718_; 
lean_inc_ref(v_b_6703_);
lean_inc_ref(v_a_6702_);
v___x_6718_ = lean_grind_mk_eq_proof(v_a_6702_, v_b_6703_, v_a_6704_, v_a_6705_, v_a_6706_, v_a_6707_, v_a_6708_, v_a_6709_, v_a_6710_, v_a_6711_, v_a_6712_, v_a_6713_);
if (lean_ptr_tag(v___x_6718_) == 0)
{
lean_object* v_a_6719_; lean_object* v___x_6720_; 
v_a_6719_ = lean_ctor_get(v___x_6718_, 0);
lean_inc(v_a_6719_);
lean_dec_ref_known(v___x_6718_, 1);
v___x_6720_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_a_6702_, v_a_6704_, v_a_6712_);
if (lean_ptr_tag(v___x_6720_) == 0)
{
lean_object* v_a_6721_; 
v_a_6721_ = lean_ctor_get(v___x_6720_, 0);
lean_inc(v_a_6721_);
lean_dec_ref_known(v___x_6720_, 1);
if (lean_obj_tag(v_a_6721_) == 1)
{
lean_object* v_val_6722_; lean_object* v_e_6723_; lean_object* v_h_6724_; lean_object* v_00_u03b1_6725_; lean_object* v___x_6726_; 
v_val_6722_ = lean_ctor_get(v_a_6721_, 0);
lean_inc(v_val_6722_);
lean_dec_ref_known(v_a_6721_, 1);
v_e_6723_ = lean_ctor_get(v_val_6722_, 0);
lean_inc_ref(v_e_6723_);
v_h_6724_ = lean_ctor_get(v_val_6722_, 1);
lean_inc_ref(v_h_6724_);
v_00_u03b1_6725_ = lean_ctor_get(v_val_6722_, 2);
lean_inc_ref(v_00_u03b1_6725_);
lean_dec(v_val_6722_);
v___x_6726_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_b_6703_, v_a_6704_, v_a_6712_);
if (lean_ptr_tag(v___x_6726_) == 0)
{
lean_object* v_a_6727_; lean_object* v___x_6729_; uint8_t v_isShared_6730_; uint8_t v_isSharedCheck_6772_; 
v_a_6727_ = lean_ctor_get(v___x_6726_, 0);
v_isSharedCheck_6772_ = !lean_is_exclusive(v___x_6726_);
if (v_isSharedCheck_6772_ == 0)
{
v___x_6729_ = v___x_6726_;
v_isShared_6730_ = v_isSharedCheck_6772_;
goto v_resetjp_6728_;
}
else
{
lean_inc(v_a_6727_);
lean_dec(v___x_6726_);
v___x_6729_ = lean_box(0);
v_isShared_6730_ = v_isSharedCheck_6772_;
goto v_resetjp_6728_;
}
v_resetjp_6728_:
{
if (lean_obj_tag(v_a_6727_) == 1)
{
lean_object* v_val_6731_; lean_object* v_e_6732_; lean_object* v_h_6733_; lean_object* v___x_6734_; uint8_t v___x_6735_; 
lean_del_object(v___x_6729_);
v_val_6731_ = lean_ctor_get(v_a_6727_, 0);
lean_inc(v_val_6731_);
lean_dec_ref_known(v_a_6727_, 1);
v_e_6732_ = lean_ctor_get(v_val_6731_, 0);
lean_inc_ref(v_e_6732_);
v_h_6733_ = lean_ctor_get(v_val_6731_, 1);
lean_inc_ref(v_h_6733_);
lean_dec(v_val_6731_);
v___x_6734_ = l_Lean_Int_mkType;
v___x_6735_ = lean_expr_eqv(v_00_u03b1_6725_, v___x_6734_);
if (v___x_6735_ == 0)
{
lean_object* v___x_6736_; 
lean_inc_ref(v_00_u03b1_6725_);
v___x_6736_ = l_Lean_Meta_getDecLevel(v_00_u03b1_6725_, v_a_6710_, v_a_6711_, v_a_6712_, v_a_6713_);
if (lean_ptr_tag(v___x_6736_) == 0)
{
lean_object* v_a_6737_; lean_object* v___x_6738_; lean_object* v___x_6739_; lean_object* v___x_6740_; lean_object* v___x_6741_; lean_object* v___x_6742_; lean_object* v___x_6743_; 
v_a_6737_ = lean_ctor_get(v___x_6736_, 0);
lean_inc(v_a_6737_);
lean_dec_ref_known(v___x_6736_, 1);
v___x_6738_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__1));
v___x_6739_ = lean_box(0);
v___x_6740_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6740_, 0, v_a_6737_);
lean_ctor_set(v___x_6740_, 1, v___x_6739_);
lean_inc_ref(v___x_6740_);
v___x_6741_ = l_Lean_mkConst(v___x_6738_, v___x_6740_);
lean_inc_ref(v_00_u03b1_6725_);
v___x_6742_ = l_Lean_Expr_app___override(v___x_6741_, v_00_u03b1_6725_);
v___x_6743_ = l_Lean_Meta_Sym_synthInstance(v___x_6742_, v_a_6708_, v_a_6709_, v_a_6710_, v_a_6711_, v_a_6712_, v_a_6713_);
if (lean_ptr_tag(v___x_6743_) == 0)
{
lean_object* v_a_6744_; lean_object* v___x_6745_; lean_object* v___x_6746_; lean_object* v___x_6747_; lean_object* v___x_6748_; 
v_a_6744_ = lean_ctor_get(v___x_6743_, 0);
lean_inc(v_a_6744_);
lean_dec_ref_known(v___x_6743_, 1);
v___x_6745_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__3));
v___x_6746_ = l_Lean_mkConst(v___x_6745_, v___x_6740_);
lean_inc_ref(v_e_6732_);
lean_inc_ref(v_e_6723_);
v___x_6747_ = l_Lean_mkApp9(v___x_6746_, v_00_u03b1_6725_, v_a_6744_, v_a_6702_, v_b_6703_, v_e_6723_, v_e_6732_, v_h_6724_, v_h_6733_, v_a_6719_);
v___x_6748_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_6723_, v_e_6732_, v___x_6747_, v_a_6704_, v_a_6705_, v_a_6706_, v_a_6707_, v_a_6708_, v_a_6709_, v_a_6710_, v_a_6711_, v_a_6712_, v_a_6713_);
return v___x_6748_;
}
else
{
lean_object* v_a_6749_; lean_object* v___x_6751_; uint8_t v_isShared_6752_; uint8_t v_isSharedCheck_6756_; 
lean_dec_ref_known(v___x_6740_, 2);
lean_dec_ref(v_h_6733_);
lean_dec_ref(v_e_6732_);
lean_dec_ref(v_00_u03b1_6725_);
lean_dec_ref(v_h_6724_);
lean_dec_ref(v_e_6723_);
lean_dec(v_a_6719_);
lean_dec_ref(v_b_6703_);
lean_dec_ref(v_a_6702_);
v_a_6749_ = lean_ctor_get(v___x_6743_, 0);
v_isSharedCheck_6756_ = !lean_is_exclusive(v___x_6743_);
if (v_isSharedCheck_6756_ == 0)
{
v___x_6751_ = v___x_6743_;
v_isShared_6752_ = v_isSharedCheck_6756_;
goto v_resetjp_6750_;
}
else
{
lean_inc(v_a_6749_);
lean_dec(v___x_6743_);
v___x_6751_ = lean_box(0);
v_isShared_6752_ = v_isSharedCheck_6756_;
goto v_resetjp_6750_;
}
v_resetjp_6750_:
{
lean_object* v___x_6754_; 
if (v_isShared_6752_ == 0)
{
v___x_6754_ = v___x_6751_;
goto v_reusejp_6753_;
}
else
{
lean_object* v_reuseFailAlloc_6755_; 
v_reuseFailAlloc_6755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6755_, 0, v_a_6749_);
v___x_6754_ = v_reuseFailAlloc_6755_;
goto v_reusejp_6753_;
}
v_reusejp_6753_:
{
return v___x_6754_;
}
}
}
}
else
{
lean_object* v_a_6757_; lean_object* v___x_6759_; uint8_t v_isShared_6760_; uint8_t v_isSharedCheck_6764_; 
lean_dec_ref(v_h_6733_);
lean_dec_ref(v_e_6732_);
lean_dec_ref(v_00_u03b1_6725_);
lean_dec_ref(v_h_6724_);
lean_dec_ref(v_e_6723_);
lean_dec(v_a_6719_);
lean_dec_ref(v_b_6703_);
lean_dec_ref(v_a_6702_);
v_a_6757_ = lean_ctor_get(v___x_6736_, 0);
v_isSharedCheck_6764_ = !lean_is_exclusive(v___x_6736_);
if (v_isSharedCheck_6764_ == 0)
{
v___x_6759_ = v___x_6736_;
v_isShared_6760_ = v_isSharedCheck_6764_;
goto v_resetjp_6758_;
}
else
{
lean_inc(v_a_6757_);
lean_dec(v___x_6736_);
v___x_6759_ = lean_box(0);
v_isShared_6760_ = v_isSharedCheck_6764_;
goto v_resetjp_6758_;
}
v_resetjp_6758_:
{
lean_object* v___x_6762_; 
if (v_isShared_6760_ == 0)
{
v___x_6762_ = v___x_6759_;
goto v_reusejp_6761_;
}
else
{
lean_object* v_reuseFailAlloc_6763_; 
v_reuseFailAlloc_6763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6763_, 0, v_a_6757_);
v___x_6762_ = v_reuseFailAlloc_6763_;
goto v_reusejp_6761_;
}
v_reusejp_6761_:
{
return v___x_6762_;
}
}
}
}
else
{
lean_object* v___x_6765_; lean_object* v___x_6766_; lean_object* v___x_6767_; 
lean_dec_ref(v_00_u03b1_6725_);
v___x_6765_ = lean_obj_once(&l_Lean_Meta_Grind_Order_processNewEq___closed__6, &l_Lean_Meta_Grind_Order_processNewEq___closed__6_once, _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6);
lean_inc_ref(v_e_6732_);
lean_inc_ref(v_e_6723_);
v___x_6766_ = l_Lean_mkApp7(v___x_6765_, v_a_6702_, v_b_6703_, v_e_6723_, v_e_6732_, v_h_6724_, v_h_6733_, v_a_6719_);
v___x_6767_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_6723_, v_e_6732_, v___x_6766_, v_a_6704_, v_a_6705_, v_a_6706_, v_a_6707_, v_a_6708_, v_a_6709_, v_a_6710_, v_a_6711_, v_a_6712_, v_a_6713_);
return v___x_6767_;
}
}
else
{
lean_object* v___x_6768_; lean_object* v___x_6770_; 
lean_dec(v_a_6727_);
lean_dec_ref(v_00_u03b1_6725_);
lean_dec_ref(v_h_6724_);
lean_dec_ref(v_e_6723_);
lean_dec(v_a_6719_);
lean_dec_ref(v_b_6703_);
lean_dec_ref(v_a_6702_);
v___x_6768_ = lean_box(0);
if (v_isShared_6730_ == 0)
{
lean_ctor_set(v___x_6729_, 0, v___x_6768_);
v___x_6770_ = v___x_6729_;
goto v_reusejp_6769_;
}
else
{
lean_object* v_reuseFailAlloc_6771_; 
v_reuseFailAlloc_6771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6771_, 0, v___x_6768_);
v___x_6770_ = v_reuseFailAlloc_6771_;
goto v_reusejp_6769_;
}
v_reusejp_6769_:
{
return v___x_6770_;
}
}
}
}
else
{
lean_object* v_a_6773_; lean_object* v___x_6775_; uint8_t v_isShared_6776_; uint8_t v_isSharedCheck_6780_; 
lean_dec_ref(v_00_u03b1_6725_);
lean_dec_ref(v_h_6724_);
lean_dec_ref(v_e_6723_);
lean_dec(v_a_6719_);
lean_dec_ref(v_b_6703_);
lean_dec_ref(v_a_6702_);
v_a_6773_ = lean_ctor_get(v___x_6726_, 0);
v_isSharedCheck_6780_ = !lean_is_exclusive(v___x_6726_);
if (v_isSharedCheck_6780_ == 0)
{
v___x_6775_ = v___x_6726_;
v_isShared_6776_ = v_isSharedCheck_6780_;
goto v_resetjp_6774_;
}
else
{
lean_inc(v_a_6773_);
lean_dec(v___x_6726_);
v___x_6775_ = lean_box(0);
v_isShared_6776_ = v_isSharedCheck_6780_;
goto v_resetjp_6774_;
}
v_resetjp_6774_:
{
lean_object* v___x_6778_; 
if (v_isShared_6776_ == 0)
{
v___x_6778_ = v___x_6775_;
goto v_reusejp_6777_;
}
else
{
lean_object* v_reuseFailAlloc_6779_; 
v_reuseFailAlloc_6779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6779_, 0, v_a_6773_);
v___x_6778_ = v_reuseFailAlloc_6779_;
goto v_reusejp_6777_;
}
v_reusejp_6777_:
{
return v___x_6778_;
}
}
}
}
else
{
lean_object* v___x_6781_; 
lean_dec(v_a_6721_);
v___x_6781_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_6702_, v_b_6703_, v_a_6719_, v_a_6704_, v_a_6705_, v_a_6706_, v_a_6707_, v_a_6708_, v_a_6709_, v_a_6710_, v_a_6711_, v_a_6712_, v_a_6713_);
return v___x_6781_;
}
}
else
{
lean_object* v_a_6782_; lean_object* v___x_6784_; uint8_t v_isShared_6785_; uint8_t v_isSharedCheck_6789_; 
lean_dec(v_a_6719_);
lean_dec_ref(v_b_6703_);
lean_dec_ref(v_a_6702_);
v_a_6782_ = lean_ctor_get(v___x_6720_, 0);
v_isSharedCheck_6789_ = !lean_is_exclusive(v___x_6720_);
if (v_isSharedCheck_6789_ == 0)
{
v___x_6784_ = v___x_6720_;
v_isShared_6785_ = v_isSharedCheck_6789_;
goto v_resetjp_6783_;
}
else
{
lean_inc(v_a_6782_);
lean_dec(v___x_6720_);
v___x_6784_ = lean_box(0);
v_isShared_6785_ = v_isSharedCheck_6789_;
goto v_resetjp_6783_;
}
v_resetjp_6783_:
{
lean_object* v___x_6787_; 
if (v_isShared_6785_ == 0)
{
v___x_6787_ = v___x_6784_;
goto v_reusejp_6786_;
}
else
{
lean_object* v_reuseFailAlloc_6788_; 
v_reuseFailAlloc_6788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6788_, 0, v_a_6782_);
v___x_6787_ = v_reuseFailAlloc_6788_;
goto v_reusejp_6786_;
}
v_reusejp_6786_:
{
return v___x_6787_;
}
}
}
}
else
{
lean_object* v_a_6790_; lean_object* v___x_6792_; uint8_t v_isShared_6793_; uint8_t v_isSharedCheck_6797_; 
lean_dec_ref(v_b_6703_);
lean_dec_ref(v_a_6702_);
v_a_6790_ = lean_ctor_get(v___x_6718_, 0);
v_isSharedCheck_6797_ = !lean_is_exclusive(v___x_6718_);
if (v_isSharedCheck_6797_ == 0)
{
v___x_6792_ = v___x_6718_;
v_isShared_6793_ = v_isSharedCheck_6797_;
goto v_resetjp_6791_;
}
else
{
lean_inc(v_a_6790_);
lean_dec(v___x_6718_);
v___x_6792_ = lean_box(0);
v_isShared_6793_ = v_isSharedCheck_6797_;
goto v_resetjp_6791_;
}
v_resetjp_6791_:
{
lean_object* v___x_6795_; 
if (v_isShared_6793_ == 0)
{
v___x_6795_ = v___x_6792_;
goto v_reusejp_6794_;
}
else
{
lean_object* v_reuseFailAlloc_6796_; 
v_reuseFailAlloc_6796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6796_, 0, v_a_6790_);
v___x_6795_ = v_reuseFailAlloc_6796_;
goto v_reusejp_6794_;
}
v_reusejp_6794_:
{
return v___x_6795_;
}
}
}
}
else
{
lean_object* v___x_6798_; lean_object* v___x_6799_; 
lean_dec_ref(v_b_6703_);
lean_dec_ref(v_a_6702_);
v___x_6798_ = lean_box(0);
v___x_6799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6799_, 0, v___x_6798_);
return v___x_6799_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq___boxed(lean_object* v_a_6800_, lean_object* v_b_6801_, lean_object* v_a_6802_, lean_object* v_a_6803_, lean_object* v_a_6804_, lean_object* v_a_6805_, lean_object* v_a_6806_, lean_object* v_a_6807_, lean_object* v_a_6808_, lean_object* v_a_6809_, lean_object* v_a_6810_, lean_object* v_a_6811_, lean_object* v_a_6812_){
_start:
{
lean_object* v_res_6813_; 
v_res_6813_ = l_Lean_Meta_Grind_Order_processNewEq(v_a_6800_, v_b_6801_, v_a_6802_, v_a_6803_, v_a_6804_, v_a_6805_, v_a_6806_, v_a_6807_, v_a_6808_, v_a_6809_, v_a_6810_, v_a_6811_);
lean_dec(v_a_6811_);
lean_dec_ref(v_a_6810_);
lean_dec(v_a_6809_);
lean_dec_ref(v_a_6808_);
lean_dec(v_a_6807_);
lean_dec_ref(v_a_6806_);
lean_dec(v_a_6805_);
lean_dec_ref(v_a_6804_);
lean_dec(v_a_6803_);
lean_dec(v_a_6802_);
return v_res_6813_;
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
res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_();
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
