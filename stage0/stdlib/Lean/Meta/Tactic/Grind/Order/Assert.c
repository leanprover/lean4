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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Meta_Grind_Order_Weight_add(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Order_Weight_compare(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
size_t lean_array_size(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
v___x_237_ = lean_alloc_ctor(3, 2, 0);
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
v___x_305_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_303_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
v___x_306_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist___closed__3);
v___x_307_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_305_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
v___x_308_ = l_Lean_indentExpr(v_a_302_);
v___x_309_ = lean_alloc_ctor(7, 2, 0);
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
default: 
{
lean_object* v___x_542_; 
v___x_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_542_, 0, v_x_496_);
lean_ctor_set(v___x_542_, 1, v_x_497_);
v___y_512_ = v___x_542_;
goto v___jp_511_;
}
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
v___x_1134_ = lean_alloc_ctor(9, 3, 0);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1252_, lean_object* v_vals_1253_, lean_object* v_i_1254_, lean_object* v_k_1255_){
_start:
{
lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1256_ = lean_array_get_size(v_keys_1252_);
v___x_1257_ = lean_nat_dec_lt(v_i_1254_, v___x_1256_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; 
lean_dec(v_i_1254_);
v___x_1258_ = lean_box(0);
return v___x_1258_;
}
else
{
lean_object* v_k_x27_1259_; size_t v___x_1260_; size_t v___x_1261_; uint8_t v___x_1262_; 
v_k_x27_1259_ = lean_array_fget_borrowed(v_keys_1252_, v_i_1254_);
v___x_1260_ = lean_ptr_addr(v_k_1255_);
v___x_1261_ = lean_ptr_addr(v_k_x27_1259_);
v___x_1262_ = lean_usize_dec_eq(v___x_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1263_; lean_object* v___x_1264_; 
v___x_1263_ = lean_unsigned_to_nat(1u);
v___x_1264_ = lean_nat_add(v_i_1254_, v___x_1263_);
lean_dec(v_i_1254_);
v_i_1254_ = v___x_1264_;
goto _start;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1266_ = lean_array_fget_borrowed(v_vals_1253_, v_i_1254_);
lean_dec(v_i_1254_);
lean_inc(v___x_1266_);
v___x_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
return v___x_1267_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1268_, lean_object* v_vals_1269_, lean_object* v_i_1270_, lean_object* v_k_1271_){
_start:
{
lean_object* v_res_1272_; 
v_res_1272_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1268_, v_vals_1269_, v_i_1270_, v_k_1271_);
lean_dec_ref(v_k_1271_);
lean_dec_ref(v_vals_1269_);
lean_dec_ref(v_keys_1268_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(lean_object* v_x_1273_, size_t v_x_1274_, lean_object* v_x_1275_){
_start:
{
if (lean_ptr_tag(v_x_1273_) == 0)
{
lean_object* v_es_1276_; lean_object* v___x_1277_; size_t v___x_1278_; size_t v___x_1279_; lean_object* v_j_1280_; lean_object* v___x_1281_; 
v_es_1276_ = lean_ctor_get(v_x_1273_, 0);
v___x_1277_ = lean_box(2);
v___x_1278_ = ((size_t)31ULL);
v___x_1279_ = lean_usize_land(v_x_1274_, v___x_1278_);
v_j_1280_ = lean_usize_to_nat(v___x_1279_);
v___x_1281_ = lean_array_get_borrowed(v___x_1277_, v_es_1276_, v_j_1280_);
lean_dec(v_j_1280_);
switch(lean_obj_tag(v___x_1281_))
{
case 0:
{
lean_object* v_key_1282_; lean_object* v_val_1283_; size_t v___x_1284_; size_t v___x_1285_; uint8_t v___x_1286_; 
v_key_1282_ = lean_ctor_get(v___x_1281_, 0);
v_val_1283_ = lean_ctor_get(v___x_1281_, 1);
v___x_1284_ = lean_ptr_addr(v_x_1275_);
v___x_1285_ = lean_ptr_addr(v_key_1282_);
v___x_1286_ = lean_usize_dec_eq(v___x_1284_, v___x_1285_);
if (v___x_1286_ == 0)
{
lean_object* v___x_1287_; 
v___x_1287_ = lean_box(0);
return v___x_1287_;
}
else
{
lean_object* v___x_1288_; 
lean_inc(v_val_1283_);
v___x_1288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1288_, 0, v_val_1283_);
return v___x_1288_;
}
}
case 1:
{
lean_object* v_node_1289_; size_t v___x_1290_; size_t v___x_1291_; 
v_node_1289_ = lean_ctor_get(v___x_1281_, 0);
v___x_1290_ = ((size_t)5ULL);
v___x_1291_ = lean_usize_shift_right(v_x_1274_, v___x_1290_);
v_x_1273_ = v_node_1289_;
v_x_1274_ = v___x_1291_;
goto _start;
}
default: 
{
lean_object* v___x_1293_; 
v___x_1293_ = lean_box(0);
return v___x_1293_;
}
}
}
else
{
lean_object* v_ks_1294_; lean_object* v_vs_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v_ks_1294_ = lean_ctor_get(v_x_1273_, 0);
v_vs_1295_ = lean_ctor_get(v_x_1273_, 1);
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_ks_1294_, v_vs_1295_, v___x_1296_, v_x_1275_);
return v___x_1297_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg___boxed(lean_object* v_x_1298_, lean_object* v_x_1299_, lean_object* v_x_1300_){
_start:
{
size_t v_x_12135__boxed_1301_; lean_object* v_res_1302_; 
v_x_12135__boxed_1301_ = lean_unbox_usize(v_x_1299_);
lean_dec(v_x_1299_);
v_res_1302_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1298_, v_x_12135__boxed_1301_, v_x_1300_);
lean_dec_ref(v_x_1300_);
lean_dec_ref(v_x_1298_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(lean_object* v_x_1303_, lean_object* v_x_1304_){
_start:
{
size_t v___x_1305_; size_t v___x_1306_; size_t v___x_1307_; uint64_t v___x_1308_; size_t v___x_1309_; lean_object* v___x_1310_; 
v___x_1305_ = lean_ptr_addr(v_x_1304_);
v___x_1306_ = ((size_t)3ULL);
v___x_1307_ = lean_usize_shift_right(v___x_1305_, v___x_1306_);
v___x_1308_ = lean_usize_to_uint64(v___x_1307_);
v___x_1309_ = lean_uint64_to_usize(v___x_1308_);
v___x_1310_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1303_, v___x_1309_, v_x_1304_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg___boxed(lean_object* v_x_1311_, lean_object* v_x_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1311_, v_x_1312_);
lean_dec_ref(v_x_1312_);
lean_dec_ref(v_x_1311_);
return v_res_1313_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1323_ = lean_box(0);
v___x_1324_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4));
v___x_1325_ = l_Lean_mkConst(v___x_1324_, v___x_1323_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue(lean_object* v_c_1326_, lean_object* v_e_1327_, lean_object* v_u_1328_, lean_object* v_v_1329_, lean_object* v_k_x27_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_){
_start:
{
lean_object* v_h_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___x_1371_; 
v___x_1371_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1328_, v_v_1329_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_);
if (lean_ptr_tag(v___x_1371_) == 0)
{
lean_object* v_a_1372_; lean_object* v___x_1373_; 
v_a_1372_ = lean_ctor_get(v___x_1371_, 0);
lean_inc(v_a_1372_);
lean_dec_ref_known(v___x_1371_, 1);
v___x_1373_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1328_, v_v_1329_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_);
if (lean_ptr_tag(v___x_1373_) == 0)
{
lean_object* v_a_1374_; lean_object* v___x_1375_; 
v_a_1374_ = lean_ctor_get(v___x_1373_, 0);
lean_inc(v_a_1374_);
lean_dec_ref_known(v___x_1373_, 1);
v___x_1375_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1328_, v_a_1331_, v_a_1332_, v_a_1340_);
if (lean_ptr_tag(v___x_1375_) == 0)
{
lean_object* v_a_1376_; lean_object* v___x_1377_; 
v_a_1376_ = lean_ctor_get(v___x_1375_, 0);
lean_inc(v_a_1376_);
lean_dec_ref_known(v___x_1375_, 1);
v___x_1377_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1329_, v_a_1331_, v_a_1332_, v_a_1340_);
if (lean_ptr_tag(v___x_1377_) == 0)
{
lean_object* v_a_1378_; lean_object* v___x_1379_; 
v_a_1378_ = lean_ctor_get(v___x_1377_, 0);
lean_inc(v_a_1378_);
lean_dec_ref_known(v___x_1377_, 1);
v___x_1379_ = l_Lean_Meta_Grind_Order_mkPropagateEqTrueProof(v_a_1376_, v_a_1378_, v_a_1372_, v_a_1374_, v_k_x27_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_);
lean_dec(v_a_1372_);
if (lean_ptr_tag(v___x_1379_) == 0)
{
lean_object* v_h_x3f_1380_; 
v_h_x3f_1380_ = lean_ctor_get(v_c_1326_, 4);
lean_inc(v_h_x3f_1380_);
if (lean_obj_tag(v_h_x3f_1380_) == 1)
{
lean_object* v_a_1381_; lean_object* v_e_1382_; lean_object* v_val_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v_a_1381_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_a_1381_);
lean_dec_ref_known(v___x_1379_, 1);
v_e_1382_ = lean_ctor_get(v_c_1326_, 3);
lean_inc_ref(v_e_1382_);
lean_dec_ref(v_c_1326_);
v_val_1383_ = lean_ctor_get(v_h_x3f_1380_, 0);
lean_inc(v_val_1383_);
lean_dec_ref_known(v_h_x3f_1380_, 1);
v___x_1384_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1327_);
v___x_1385_ = l_Lean_mkApp4(v___x_1384_, v_e_1327_, v_e_1382_, v_val_1383_, v_a_1381_);
v_h_1344_ = v___x_1385_;
v___y_1345_ = v_a_1332_;
v___y_1346_ = v_a_1334_;
v___y_1347_ = v_a_1336_;
v___y_1348_ = v_a_1338_;
v___y_1349_ = v_a_1339_;
v___y_1350_ = v_a_1340_;
v___y_1351_ = v_a_1341_;
goto v___jp_1343_;
}
else
{
lean_object* v_a_1386_; 
lean_dec(v_h_x3f_1380_);
lean_dec_ref(v_c_1326_);
v_a_1386_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_a_1386_);
lean_dec_ref_known(v___x_1379_, 1);
v_h_1344_ = v_a_1386_;
v___y_1345_ = v_a_1332_;
v___y_1346_ = v_a_1334_;
v___y_1347_ = v_a_1336_;
v___y_1348_ = v_a_1338_;
v___y_1349_ = v_a_1339_;
v___y_1350_ = v_a_1340_;
v___y_1351_ = v_a_1341_;
goto v___jp_1343_;
}
}
else
{
lean_object* v_a_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1394_; 
lean_dec_ref(v_e_1327_);
lean_dec_ref(v_c_1326_);
v_a_1387_ = lean_ctor_get(v___x_1379_, 0);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1379_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1389_ = v___x_1379_;
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_a_1387_);
lean_dec(v___x_1379_);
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
else
{
lean_object* v_a_1395_; lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1402_; 
lean_dec(v_a_1376_);
lean_dec(v_a_1374_);
lean_dec(v_a_1372_);
lean_dec_ref(v_e_1327_);
lean_dec_ref(v_c_1326_);
v_a_1395_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1402_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1402_ == 0)
{
v___x_1397_ = v___x_1377_;
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
else
{
lean_inc(v_a_1395_);
lean_dec(v___x_1377_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v___x_1400_; 
if (v_isShared_1398_ == 0)
{
v___x_1400_ = v___x_1397_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v_a_1395_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
}
else
{
lean_object* v_a_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1410_; 
lean_dec(v_a_1374_);
lean_dec(v_a_1372_);
lean_dec_ref(v_e_1327_);
lean_dec_ref(v_c_1326_);
v_a_1403_ = lean_ctor_get(v___x_1375_, 0);
v_isSharedCheck_1410_ = !lean_is_exclusive(v___x_1375_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1405_ = v___x_1375_;
v_isShared_1406_ = v_isSharedCheck_1410_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_a_1403_);
lean_dec(v___x_1375_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1410_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1408_; 
if (v_isShared_1406_ == 0)
{
v___x_1408_ = v___x_1405_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v_a_1403_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
}
else
{
lean_object* v_a_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1418_; 
lean_dec(v_a_1372_);
lean_dec_ref(v_e_1327_);
lean_dec_ref(v_c_1326_);
v_a_1411_ = lean_ctor_get(v___x_1373_, 0);
v_isSharedCheck_1418_ = !lean_is_exclusive(v___x_1373_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1413_ = v___x_1373_;
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_a_1411_);
lean_dec(v___x_1373_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v___x_1416_; 
if (v_isShared_1414_ == 0)
{
v___x_1416_ = v___x_1413_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_a_1411_);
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
lean_object* v_a_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1426_; 
lean_dec_ref(v_e_1327_);
lean_dec_ref(v_c_1326_);
v_a_1419_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1426_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1421_ = v___x_1371_;
v_isShared_1422_ = v_isSharedCheck_1426_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_a_1419_);
lean_dec(v___x_1371_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1426_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1424_; 
if (v_isShared_1422_ == 0)
{
v___x_1424_ = v___x_1421_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v_a_1419_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
}
v___jp_1343_:
{
lean_object* v___x_1352_; 
v___x_1352_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1345_, v___y_1350_);
if (lean_ptr_tag(v___x_1352_) == 0)
{
lean_object* v_a_1353_; lean_object* v_termMapInv_1354_; lean_object* v___x_1355_; 
v_a_1353_ = lean_ctor_get(v___x_1352_, 0);
lean_inc(v_a_1353_);
lean_dec_ref_known(v___x_1352_, 1);
v_termMapInv_1354_ = lean_ctor_get(v_a_1353_, 4);
lean_inc_ref(v_termMapInv_1354_);
lean_dec(v_a_1353_);
v___x_1355_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1354_, v_e_1327_);
lean_dec_ref(v_termMapInv_1354_);
if (lean_obj_tag(v___x_1355_) == 1)
{
lean_object* v_val_1356_; lean_object* v_fst_1357_; lean_object* v_snd_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v_val_1356_ = lean_ctor_get(v___x_1355_, 0);
lean_inc(v_val_1356_);
lean_dec_ref_known(v___x_1355_, 1);
v_fst_1357_ = lean_ctor_get(v_val_1356_, 0);
lean_inc_n(v_fst_1357_, 2);
v_snd_1358_ = lean_ctor_get(v_val_1356_, 1);
lean_inc(v_snd_1358_);
lean_dec(v_val_1356_);
v___x_1359_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1360_ = l_Lean_mkApp4(v___x_1359_, v_fst_1357_, v_e_1327_, v_snd_1358_, v_h_1344_);
v___x_1361_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1357_, v___x_1360_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_);
return v___x_1361_;
}
else
{
lean_object* v___x_1362_; 
lean_dec(v___x_1355_);
v___x_1362_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1327_, v_h_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_);
return v___x_1362_;
}
}
else
{
lean_object* v_a_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1370_; 
lean_dec_ref(v_h_1344_);
lean_dec_ref(v_e_1327_);
v_a_1363_ = lean_ctor_get(v___x_1352_, 0);
v_isSharedCheck_1370_ = !lean_is_exclusive(v___x_1352_);
if (v_isSharedCheck_1370_ == 0)
{
v___x_1365_ = v___x_1352_;
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_a_1363_);
lean_dec(v___x_1352_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1368_; 
if (v_isShared_1366_ == 0)
{
v___x_1368_ = v___x_1365_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_a_1363_);
v___x_1368_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
return v___x_1368_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___boxed(lean_object** _args){
lean_object* v_c_1427_ = _args[0];
lean_object* v_e_1428_ = _args[1];
lean_object* v_u_1429_ = _args[2];
lean_object* v_v_1430_ = _args[3];
lean_object* v_k_x27_1431_ = _args[4];
lean_object* v_a_1432_ = _args[5];
lean_object* v_a_1433_ = _args[6];
lean_object* v_a_1434_ = _args[7];
lean_object* v_a_1435_ = _args[8];
lean_object* v_a_1436_ = _args[9];
lean_object* v_a_1437_ = _args[10];
lean_object* v_a_1438_ = _args[11];
lean_object* v_a_1439_ = _args[12];
lean_object* v_a_1440_ = _args[13];
lean_object* v_a_1441_ = _args[14];
lean_object* v_a_1442_ = _args[15];
lean_object* v_a_1443_ = _args[16];
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1427_, v_e_1428_, v_u_1429_, v_v_1430_, v_k_x27_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_);
lean_dec(v_a_1442_);
lean_dec_ref(v_a_1441_);
lean_dec(v_a_1440_);
lean_dec_ref(v_a_1439_);
lean_dec(v_a_1438_);
lean_dec_ref(v_a_1437_);
lean_dec(v_a_1436_);
lean_dec_ref(v_a_1435_);
lean_dec(v_a_1434_);
lean_dec(v_a_1433_);
lean_dec(v_a_1432_);
lean_dec_ref(v_k_x27_1431_);
lean_dec(v_v_1430_);
lean_dec(v_u_1429_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(lean_object* v_00_u03b2_1445_, lean_object* v_x_1446_, lean_object* v_x_1447_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1446_, v_x_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___boxed(lean_object* v_00_u03b2_1449_, lean_object* v_x_1450_, lean_object* v_x_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(v_00_u03b2_1449_, v_x_1450_, v_x_1451_);
lean_dec_ref(v_x_1451_);
lean_dec_ref(v_x_1450_);
return v_res_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(lean_object* v_00_u03b2_1453_, lean_object* v_x_1454_, size_t v_x_1455_, lean_object* v_x_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1454_, v_x_1455_, v_x_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1458_, lean_object* v_x_1459_, lean_object* v_x_1460_, lean_object* v_x_1461_){
_start:
{
size_t v_x_12423__boxed_1462_; lean_object* v_res_1463_; 
v_x_12423__boxed_1462_ = lean_unbox_usize(v_x_1460_);
lean_dec(v_x_1460_);
v_res_1463_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(v_00_u03b2_1458_, v_x_1459_, v_x_12423__boxed_1462_, v_x_1461_);
lean_dec_ref(v_x_1461_);
lean_dec_ref(v_x_1459_);
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1464_, lean_object* v_keys_1465_, lean_object* v_vals_1466_, lean_object* v_heq_1467_, lean_object* v_i_1468_, lean_object* v_k_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1465_, v_vals_1466_, v_i_1468_, v_k_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1471_, lean_object* v_keys_1472_, lean_object* v_vals_1473_, lean_object* v_heq_1474_, lean_object* v_i_1475_, lean_object* v_k_1476_){
_start:
{
lean_object* v_res_1477_; 
v_res_1477_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(v_00_u03b2_1471_, v_keys_1472_, v_vals_1473_, v_heq_1474_, v_i_1475_, v_k_1476_);
lean_dec_ref(v_k_1476_);
lean_dec_ref(v_vals_1473_);
lean_dec_ref(v_keys_1472_);
return v_res_1477_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(lean_object* v_msg_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
lean_object* v___x_1491_; lean_object* v___f_1492_; lean_object* v___x_5226__overap_1493_; lean_object* v___x_1494_; 
v___x_1491_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0);
v___f_1492_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1492_, 0, v___x_1491_);
v___x_5226__overap_1493_ = lean_panic_fn_borrowed(v___f_1492_, v_msg_1478_);
lean_dec_ref(v___f_1492_);
lean_inc(v___y_1489_);
lean_inc_ref(v___y_1488_);
lean_inc(v___y_1487_);
lean_inc_ref(v___y_1486_);
lean_inc(v___y_1485_);
lean_inc_ref(v___y_1484_);
lean_inc(v___y_1483_);
lean_inc_ref(v___y_1482_);
lean_inc(v___y_1481_);
lean_inc(v___y_1480_);
lean_inc(v___y_1479_);
v___x_1494_ = lean_apply_12(v___x_5226__overap_1493_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_, lean_box(0));
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0___boxed(lean_object* v_msg_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_res_1508_; 
v_res_1508_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v_msg_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec(v___y_1496_);
return v_res_1508_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2(void){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1511_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1512_ = lean_unsigned_to_nat(2u);
v___x_1513_ = lean_unsigned_to_nat(91u);
v___x_1514_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0));
v___x_1515_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1516_ = l_mkPanicMessageWithDecl(v___x_1515_, v___x_1514_, v___x_1513_, v___x_1512_, v___x_1511_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue(lean_object* v_c_1517_, lean_object* v_e_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_){
_start:
{
lean_object* v_h_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v_u_1559_; lean_object* v_v_1560_; lean_object* v_e_1561_; lean_object* v_h_x3f_1562_; lean_object* v___x_1563_; 
v_u_1559_ = lean_ctor_get(v_c_1517_, 0);
v_v_1560_ = lean_ctor_get(v_c_1517_, 1);
v_e_1561_ = lean_ctor_get(v_c_1517_, 3);
lean_inc_ref(v_e_1561_);
v_h_x3f_1562_ = lean_ctor_get(v_c_1517_, 4);
lean_inc(v_h_x3f_1562_);
v___x_1563_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1559_, v_a_1519_, v_a_1520_, v_a_1528_);
if (lean_ptr_tag(v___x_1563_) == 0)
{
lean_object* v_a_1564_; uint8_t v___x_1565_; 
v_a_1564_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_a_1564_);
lean_dec_ref_known(v___x_1563_, 1);
v___x_1565_ = lean_nat_dec_eq(v_u_1559_, v_v_1560_);
if (v___x_1565_ == 0)
{
lean_object* v___x_1566_; lean_object* v___x_1567_; 
lean_dec(v_a_1564_);
lean_dec(v_h_x3f_1562_);
lean_dec_ref(v_e_1561_);
lean_dec_ref(v_e_1518_);
lean_dec_ref(v_c_1517_);
v___x_1566_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2, &l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2);
v___x_1567_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1566_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_);
return v___x_1567_;
}
else
{
lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1517_);
lean_dec_ref(v_c_1517_);
v___x_1569_ = l_Lean_Meta_Grind_Order_mkPropagateSelfEqTrueProof(v_a_1564_, v___x_1568_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_);
lean_dec_ref(v___x_1568_);
if (lean_ptr_tag(v___x_1569_) == 0)
{
if (lean_obj_tag(v_h_x3f_1562_) == 1)
{
lean_object* v_a_1570_; lean_object* v_val_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_a_1570_);
lean_dec_ref_known(v___x_1569_, 1);
v_val_1571_ = lean_ctor_get(v_h_x3f_1562_, 0);
lean_inc(v_val_1571_);
lean_dec_ref_known(v_h_x3f_1562_, 1);
v___x_1572_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1518_);
v___x_1573_ = l_Lean_mkApp4(v___x_1572_, v_e_1518_, v_e_1561_, v_val_1571_, v_a_1570_);
v_h_1532_ = v___x_1573_;
v___y_1533_ = v_a_1520_;
v___y_1534_ = v_a_1522_;
v___y_1535_ = v_a_1524_;
v___y_1536_ = v_a_1526_;
v___y_1537_ = v_a_1527_;
v___y_1538_ = v_a_1528_;
v___y_1539_ = v_a_1529_;
goto v___jp_1531_;
}
else
{
lean_object* v_a_1574_; 
lean_dec(v_h_x3f_1562_);
lean_dec_ref(v_e_1561_);
v_a_1574_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_a_1574_);
lean_dec_ref_known(v___x_1569_, 1);
v_h_1532_ = v_a_1574_;
v___y_1533_ = v_a_1520_;
v___y_1534_ = v_a_1522_;
v___y_1535_ = v_a_1524_;
v___y_1536_ = v_a_1526_;
v___y_1537_ = v_a_1527_;
v___y_1538_ = v_a_1528_;
v___y_1539_ = v_a_1529_;
goto v___jp_1531_;
}
}
else
{
lean_object* v_a_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1582_; 
lean_dec(v_h_x3f_1562_);
lean_dec_ref(v_e_1561_);
lean_dec_ref(v_e_1518_);
v_a_1575_ = lean_ctor_get(v___x_1569_, 0);
v_isSharedCheck_1582_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1577_ = v___x_1569_;
v_isShared_1578_ = v_isSharedCheck_1582_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_a_1575_);
lean_dec(v___x_1569_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1582_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1580_; 
if (v_isShared_1578_ == 0)
{
v___x_1580_ = v___x_1577_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_a_1575_);
v___x_1580_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
return v___x_1580_;
}
}
}
}
}
else
{
lean_object* v_a_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1590_; 
lean_dec(v_h_x3f_1562_);
lean_dec_ref(v_e_1561_);
lean_dec_ref(v_e_1518_);
lean_dec_ref(v_c_1517_);
v_a_1583_ = lean_ctor_get(v___x_1563_, 0);
v_isSharedCheck_1590_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1585_ = v___x_1563_;
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_a_1583_);
lean_dec(v___x_1563_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1588_; 
if (v_isShared_1586_ == 0)
{
v___x_1588_ = v___x_1585_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_a_1583_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
v___jp_1531_:
{
lean_object* v___x_1540_; 
v___x_1540_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1533_, v___y_1538_);
if (lean_ptr_tag(v___x_1540_) == 0)
{
lean_object* v_a_1541_; lean_object* v_termMapInv_1542_; lean_object* v___x_1543_; 
v_a_1541_ = lean_ctor_get(v___x_1540_, 0);
lean_inc(v_a_1541_);
lean_dec_ref_known(v___x_1540_, 1);
v_termMapInv_1542_ = lean_ctor_get(v_a_1541_, 4);
lean_inc_ref(v_termMapInv_1542_);
lean_dec(v_a_1541_);
v___x_1543_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1542_, v_e_1518_);
lean_dec_ref(v_termMapInv_1542_);
if (lean_obj_tag(v___x_1543_) == 1)
{
lean_object* v_val_1544_; lean_object* v_fst_1545_; lean_object* v_snd_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v_val_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_val_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v_fst_1545_ = lean_ctor_get(v_val_1544_, 0);
lean_inc_n(v_fst_1545_, 2);
v_snd_1546_ = lean_ctor_get(v_val_1544_, 1);
lean_inc(v_snd_1546_);
lean_dec(v_val_1544_);
v___x_1547_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1548_ = l_Lean_mkApp4(v___x_1547_, v_fst_1545_, v_e_1518_, v_snd_1546_, v_h_1532_);
v___x_1549_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1545_, v___x_1548_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
return v___x_1549_;
}
else
{
lean_object* v___x_1550_; 
lean_dec(v___x_1543_);
v___x_1550_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1518_, v_h_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
return v___x_1550_;
}
}
else
{
lean_object* v_a_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1558_; 
lean_dec_ref(v_h_1532_);
lean_dec_ref(v_e_1518_);
v_a_1551_ = lean_ctor_get(v___x_1540_, 0);
v_isSharedCheck_1558_ = !lean_is_exclusive(v___x_1540_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1553_ = v___x_1540_;
v_isShared_1554_ = v_isSharedCheck_1558_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_a_1551_);
lean_dec(v___x_1540_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1558_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1556_; 
if (v_isShared_1554_ == 0)
{
v___x_1556_ = v___x_1553_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_a_1551_);
v___x_1556_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
return v___x_1556_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___boxed(lean_object* v_c_1591_, lean_object* v_e_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Lean_Meta_Grind_Order_propagateSelfEqTrue(v_c_1591_, v_e_1592_, v_a_1593_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_);
lean_dec(v_a_1603_);
lean_dec_ref(v_a_1602_);
lean_dec(v_a_1601_);
lean_dec_ref(v_a_1600_);
lean_dec(v_a_1599_);
lean_dec_ref(v_a_1598_);
lean_dec(v_a_1597_);
lean_dec_ref(v_a_1596_);
lean_dec(v_a_1595_);
lean_dec(v_a_1594_);
lean_dec(v_a_1593_);
return v_res_1605_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2(void){
_start:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1612_ = lean_box(0);
v___x_1613_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1));
v___x_1614_ = l_Lean_mkConst(v___x_1613_, v___x_1612_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse(lean_object* v_c_1615_, lean_object* v_e_1616_, lean_object* v_u_1617_, lean_object* v_v_1618_, lean_object* v_k_x27_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
lean_object* v_h_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___x_1660_; 
v___x_1660_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1617_, v_v_1618_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_);
if (lean_ptr_tag(v___x_1660_) == 0)
{
lean_object* v_a_1661_; lean_object* v___x_1662_; 
v_a_1661_ = lean_ctor_get(v___x_1660_, 0);
lean_inc(v_a_1661_);
lean_dec_ref_known(v___x_1660_, 1);
v___x_1662_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1617_, v_v_1618_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_);
if (lean_ptr_tag(v___x_1662_) == 0)
{
lean_object* v_a_1663_; lean_object* v___x_1664_; 
v_a_1663_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_a_1663_);
lean_dec_ref_known(v___x_1662_, 1);
v___x_1664_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1617_, v_a_1620_, v_a_1621_, v_a_1629_);
if (lean_ptr_tag(v___x_1664_) == 0)
{
lean_object* v_a_1665_; lean_object* v___x_1666_; 
v_a_1665_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_a_1665_);
lean_dec_ref_known(v___x_1664_, 1);
v___x_1666_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1618_, v_a_1620_, v_a_1621_, v_a_1629_);
if (lean_ptr_tag(v___x_1666_) == 0)
{
lean_object* v_a_1667_; lean_object* v___x_1668_; 
v_a_1667_ = lean_ctor_get(v___x_1666_, 0);
lean_inc(v_a_1667_);
lean_dec_ref_known(v___x_1666_, 1);
v___x_1668_ = l_Lean_Meta_Grind_Order_mkPropagateEqFalseProof(v_a_1665_, v_a_1667_, v_a_1661_, v_a_1663_, v_k_x27_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_);
lean_dec(v_a_1661_);
if (lean_ptr_tag(v___x_1668_) == 0)
{
lean_object* v_h_x3f_1669_; 
v_h_x3f_1669_ = lean_ctor_get(v_c_1615_, 4);
lean_inc(v_h_x3f_1669_);
if (lean_obj_tag(v_h_x3f_1669_) == 1)
{
lean_object* v_a_1670_; lean_object* v_e_1671_; lean_object* v_val_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v_a_1670_ = lean_ctor_get(v___x_1668_, 0);
lean_inc(v_a_1670_);
lean_dec_ref_known(v___x_1668_, 1);
v_e_1671_ = lean_ctor_get(v_c_1615_, 3);
lean_inc_ref(v_e_1671_);
lean_dec_ref(v_c_1615_);
v_val_1672_ = lean_ctor_get(v_h_x3f_1669_, 0);
lean_inc(v_val_1672_);
lean_dec_ref_known(v_h_x3f_1669_, 1);
v___x_1673_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1616_);
v___x_1674_ = l_Lean_mkApp4(v___x_1673_, v_e_1616_, v_e_1671_, v_val_1672_, v_a_1670_);
v_h_1633_ = v___x_1674_;
v___y_1634_ = v_a_1621_;
v___y_1635_ = v_a_1623_;
v___y_1636_ = v_a_1625_;
v___y_1637_ = v_a_1627_;
v___y_1638_ = v_a_1628_;
v___y_1639_ = v_a_1629_;
v___y_1640_ = v_a_1630_;
goto v___jp_1632_;
}
else
{
lean_object* v_a_1675_; 
lean_dec(v_h_x3f_1669_);
lean_dec_ref(v_c_1615_);
v_a_1675_ = lean_ctor_get(v___x_1668_, 0);
lean_inc(v_a_1675_);
lean_dec_ref_known(v___x_1668_, 1);
v_h_1633_ = v_a_1675_;
v___y_1634_ = v_a_1621_;
v___y_1635_ = v_a_1623_;
v___y_1636_ = v_a_1625_;
v___y_1637_ = v_a_1627_;
v___y_1638_ = v_a_1628_;
v___y_1639_ = v_a_1629_;
v___y_1640_ = v_a_1630_;
goto v___jp_1632_;
}
}
else
{
lean_object* v_a_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1683_; 
lean_dec_ref(v_e_1616_);
lean_dec_ref(v_c_1615_);
v_a_1676_ = lean_ctor_get(v___x_1668_, 0);
v_isSharedCheck_1683_ = !lean_is_exclusive(v___x_1668_);
if (v_isSharedCheck_1683_ == 0)
{
v___x_1678_ = v___x_1668_;
v_isShared_1679_ = v_isSharedCheck_1683_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_a_1676_);
lean_dec(v___x_1668_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1683_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
lean_object* v___x_1681_; 
if (v_isShared_1679_ == 0)
{
v___x_1681_ = v___x_1678_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v_a_1676_);
v___x_1681_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
return v___x_1681_;
}
}
}
}
else
{
lean_object* v_a_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1691_; 
lean_dec(v_a_1665_);
lean_dec(v_a_1663_);
lean_dec(v_a_1661_);
lean_dec_ref(v_e_1616_);
lean_dec_ref(v_c_1615_);
v_a_1684_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1691_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1691_ == 0)
{
v___x_1686_ = v___x_1666_;
v_isShared_1687_ = v_isSharedCheck_1691_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_a_1684_);
lean_dec(v___x_1666_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1691_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v___x_1689_; 
if (v_isShared_1687_ == 0)
{
v___x_1689_ = v___x_1686_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v_a_1684_);
v___x_1689_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
return v___x_1689_;
}
}
}
}
else
{
lean_object* v_a_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1699_; 
lean_dec(v_a_1663_);
lean_dec(v_a_1661_);
lean_dec_ref(v_e_1616_);
lean_dec_ref(v_c_1615_);
v_a_1692_ = lean_ctor_get(v___x_1664_, 0);
v_isSharedCheck_1699_ = !lean_is_exclusive(v___x_1664_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1694_ = v___x_1664_;
v_isShared_1695_ = v_isSharedCheck_1699_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_a_1692_);
lean_dec(v___x_1664_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1699_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v___x_1697_; 
if (v_isShared_1695_ == 0)
{
v___x_1697_ = v___x_1694_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_a_1692_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
}
}
else
{
lean_object* v_a_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1707_; 
lean_dec(v_a_1661_);
lean_dec_ref(v_e_1616_);
lean_dec_ref(v_c_1615_);
v_a_1700_ = lean_ctor_get(v___x_1662_, 0);
v_isSharedCheck_1707_ = !lean_is_exclusive(v___x_1662_);
if (v_isSharedCheck_1707_ == 0)
{
v___x_1702_ = v___x_1662_;
v_isShared_1703_ = v_isSharedCheck_1707_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_a_1700_);
lean_dec(v___x_1662_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1707_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1705_; 
if (v_isShared_1703_ == 0)
{
v___x_1705_ = v___x_1702_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v_a_1700_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
}
}
else
{
lean_object* v_a_1708_; lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1715_; 
lean_dec_ref(v_e_1616_);
lean_dec_ref(v_c_1615_);
v_a_1708_ = lean_ctor_get(v___x_1660_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v___x_1660_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1710_ = v___x_1660_;
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
else
{
lean_inc(v_a_1708_);
lean_dec(v___x_1660_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v___x_1713_; 
if (v_isShared_1711_ == 0)
{
v___x_1713_ = v___x_1710_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_a_1708_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
}
}
}
v___jp_1632_:
{
lean_object* v___x_1641_; 
v___x_1641_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1634_, v___y_1639_);
if (lean_ptr_tag(v___x_1641_) == 0)
{
lean_object* v_a_1642_; lean_object* v_termMapInv_1643_; lean_object* v___x_1644_; 
v_a_1642_ = lean_ctor_get(v___x_1641_, 0);
lean_inc(v_a_1642_);
lean_dec_ref_known(v___x_1641_, 1);
v_termMapInv_1643_ = lean_ctor_get(v_a_1642_, 4);
lean_inc_ref(v_termMapInv_1643_);
lean_dec(v_a_1642_);
v___x_1644_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1643_, v_e_1616_);
lean_dec_ref(v_termMapInv_1643_);
if (lean_obj_tag(v___x_1644_) == 1)
{
lean_object* v_val_1645_; lean_object* v_fst_1646_; lean_object* v_snd_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v_val_1645_ = lean_ctor_get(v___x_1644_, 0);
lean_inc(v_val_1645_);
lean_dec_ref_known(v___x_1644_, 1);
v_fst_1646_ = lean_ctor_get(v_val_1645_, 0);
lean_inc_n(v_fst_1646_, 2);
v_snd_1647_ = lean_ctor_get(v_val_1645_, 1);
lean_inc(v_snd_1647_);
lean_dec(v_val_1645_);
v___x_1648_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1649_ = l_Lean_mkApp4(v___x_1648_, v_fst_1646_, v_e_1616_, v_snd_1647_, v_h_1633_);
v___x_1650_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1646_, v___x_1649_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
return v___x_1650_;
}
else
{
lean_object* v___x_1651_; 
lean_dec(v___x_1644_);
v___x_1651_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1616_, v_h_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
return v___x_1651_;
}
}
else
{
lean_object* v_a_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1659_; 
lean_dec_ref(v_h_1633_);
lean_dec_ref(v_e_1616_);
v_a_1652_ = lean_ctor_get(v___x_1641_, 0);
v_isSharedCheck_1659_ = !lean_is_exclusive(v___x_1641_);
if (v_isSharedCheck_1659_ == 0)
{
v___x_1654_ = v___x_1641_;
v_isShared_1655_ = v_isSharedCheck_1659_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_a_1652_);
lean_dec(v___x_1641_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1659_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v___x_1657_; 
if (v_isShared_1655_ == 0)
{
v___x_1657_ = v___x_1654_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v_a_1652_);
v___x_1657_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
return v___x_1657_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___boxed(lean_object** _args){
lean_object* v_c_1716_ = _args[0];
lean_object* v_e_1717_ = _args[1];
lean_object* v_u_1718_ = _args[2];
lean_object* v_v_1719_ = _args[3];
lean_object* v_k_x27_1720_ = _args[4];
lean_object* v_a_1721_ = _args[5];
lean_object* v_a_1722_ = _args[6];
lean_object* v_a_1723_ = _args[7];
lean_object* v_a_1724_ = _args[8];
lean_object* v_a_1725_ = _args[9];
lean_object* v_a_1726_ = _args[10];
lean_object* v_a_1727_ = _args[11];
lean_object* v_a_1728_ = _args[12];
lean_object* v_a_1729_ = _args[13];
lean_object* v_a_1730_ = _args[14];
lean_object* v_a_1731_ = _args[15];
lean_object* v_a_1732_ = _args[16];
_start:
{
lean_object* v_res_1733_; 
v_res_1733_ = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1716_, v_e_1717_, v_u_1718_, v_v_1719_, v_k_x27_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_, v_a_1731_);
lean_dec(v_a_1731_);
lean_dec_ref(v_a_1730_);
lean_dec(v_a_1729_);
lean_dec_ref(v_a_1728_);
lean_dec(v_a_1727_);
lean_dec_ref(v_a_1726_);
lean_dec(v_a_1725_);
lean_dec_ref(v_a_1724_);
lean_dec(v_a_1723_);
lean_dec(v_a_1722_);
lean_dec(v_a_1721_);
lean_dec_ref(v_k_x27_1720_);
lean_dec(v_v_1719_);
lean_dec(v_u_1718_);
return v_res_1733_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1(void){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1735_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1736_ = lean_unsigned_to_nat(2u);
v___x_1737_ = lean_unsigned_to_nat(117u);
v___x_1738_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0));
v___x_1739_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1740_ = l_mkPanicMessageWithDecl(v___x_1739_, v___x_1738_, v___x_1737_, v___x_1736_, v___x_1735_);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse(lean_object* v_c_1741_, lean_object* v_e_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_){
_start:
{
lean_object* v_h_1756_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___y_1761_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v_u_1783_; lean_object* v_v_1784_; lean_object* v_e_1785_; lean_object* v_h_x3f_1786_; lean_object* v___x_1787_; 
v_u_1783_ = lean_ctor_get(v_c_1741_, 0);
v_v_1784_ = lean_ctor_get(v_c_1741_, 1);
v_e_1785_ = lean_ctor_get(v_c_1741_, 3);
lean_inc_ref(v_e_1785_);
v_h_x3f_1786_ = lean_ctor_get(v_c_1741_, 4);
lean_inc(v_h_x3f_1786_);
v___x_1787_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1783_, v_a_1743_, v_a_1744_, v_a_1752_);
if (lean_ptr_tag(v___x_1787_) == 0)
{
lean_object* v_a_1788_; uint8_t v___x_1789_; 
v_a_1788_ = lean_ctor_get(v___x_1787_, 0);
lean_inc(v_a_1788_);
lean_dec_ref_known(v___x_1787_, 1);
v___x_1789_ = lean_nat_dec_eq(v_u_1783_, v_v_1784_);
if (v___x_1789_ == 0)
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
lean_dec(v_a_1788_);
lean_dec(v_h_x3f_1786_);
lean_dec_ref(v_e_1785_);
lean_dec_ref(v_e_1742_);
lean_dec_ref(v_c_1741_);
v___x_1790_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1, &l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1);
v___x_1791_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1790_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_);
return v___x_1791_;
}
else
{
lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___x_1792_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1741_);
lean_dec_ref(v_c_1741_);
v___x_1793_ = l_Lean_Meta_Grind_Order_mkPropagateSelfEqFalseProof(v_a_1788_, v___x_1792_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_);
lean_dec_ref(v___x_1792_);
if (lean_ptr_tag(v___x_1793_) == 0)
{
if (lean_obj_tag(v_h_x3f_1786_) == 1)
{
lean_object* v_a_1794_; lean_object* v_val_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v_a_1794_ = lean_ctor_get(v___x_1793_, 0);
lean_inc(v_a_1794_);
lean_dec_ref_known(v___x_1793_, 1);
v_val_1795_ = lean_ctor_get(v_h_x3f_1786_, 0);
lean_inc(v_val_1795_);
lean_dec_ref_known(v_h_x3f_1786_, 1);
v___x_1796_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1742_);
v___x_1797_ = l_Lean_mkApp4(v___x_1796_, v_e_1742_, v_e_1785_, v_val_1795_, v_a_1794_);
v_h_1756_ = v___x_1797_;
v___y_1757_ = v_a_1744_;
v___y_1758_ = v_a_1746_;
v___y_1759_ = v_a_1748_;
v___y_1760_ = v_a_1750_;
v___y_1761_ = v_a_1751_;
v___y_1762_ = v_a_1752_;
v___y_1763_ = v_a_1753_;
goto v___jp_1755_;
}
else
{
lean_object* v_a_1798_; 
lean_dec(v_h_x3f_1786_);
lean_dec_ref(v_e_1785_);
v_a_1798_ = lean_ctor_get(v___x_1793_, 0);
lean_inc(v_a_1798_);
lean_dec_ref_known(v___x_1793_, 1);
v_h_1756_ = v_a_1798_;
v___y_1757_ = v_a_1744_;
v___y_1758_ = v_a_1746_;
v___y_1759_ = v_a_1748_;
v___y_1760_ = v_a_1750_;
v___y_1761_ = v_a_1751_;
v___y_1762_ = v_a_1752_;
v___y_1763_ = v_a_1753_;
goto v___jp_1755_;
}
}
else
{
lean_object* v_a_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1806_; 
lean_dec(v_h_x3f_1786_);
lean_dec_ref(v_e_1785_);
lean_dec_ref(v_e_1742_);
v_a_1799_ = lean_ctor_get(v___x_1793_, 0);
v_isSharedCheck_1806_ = !lean_is_exclusive(v___x_1793_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1801_ = v___x_1793_;
v_isShared_1802_ = v_isSharedCheck_1806_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_a_1799_);
lean_dec(v___x_1793_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1806_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___x_1804_; 
if (v_isShared_1802_ == 0)
{
v___x_1804_ = v___x_1801_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v_a_1799_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
return v___x_1804_;
}
}
}
}
}
else
{
lean_object* v_a_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1814_; 
lean_dec(v_h_x3f_1786_);
lean_dec_ref(v_e_1785_);
lean_dec_ref(v_e_1742_);
lean_dec_ref(v_c_1741_);
v_a_1807_ = lean_ctor_get(v___x_1787_, 0);
v_isSharedCheck_1814_ = !lean_is_exclusive(v___x_1787_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1809_ = v___x_1787_;
v_isShared_1810_ = v_isSharedCheck_1814_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_a_1807_);
lean_dec(v___x_1787_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1814_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1812_; 
if (v_isShared_1810_ == 0)
{
v___x_1812_ = v___x_1809_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v_a_1807_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
return v___x_1812_;
}
}
}
v___jp_1755_:
{
lean_object* v___x_1764_; 
v___x_1764_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1757_, v___y_1762_);
if (lean_ptr_tag(v___x_1764_) == 0)
{
lean_object* v_a_1765_; lean_object* v_termMapInv_1766_; lean_object* v___x_1767_; 
v_a_1765_ = lean_ctor_get(v___x_1764_, 0);
lean_inc(v_a_1765_);
lean_dec_ref_known(v___x_1764_, 1);
v_termMapInv_1766_ = lean_ctor_get(v_a_1765_, 4);
lean_inc_ref(v_termMapInv_1766_);
lean_dec(v_a_1765_);
v___x_1767_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1766_, v_e_1742_);
lean_dec_ref(v_termMapInv_1766_);
if (lean_obj_tag(v___x_1767_) == 1)
{
lean_object* v_val_1768_; lean_object* v_fst_1769_; lean_object* v_snd_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v_val_1768_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_val_1768_);
lean_dec_ref_known(v___x_1767_, 1);
v_fst_1769_ = lean_ctor_get(v_val_1768_, 0);
lean_inc_n(v_fst_1769_, 2);
v_snd_1770_ = lean_ctor_get(v_val_1768_, 1);
lean_inc(v_snd_1770_);
lean_dec(v_val_1768_);
v___x_1771_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1772_ = l_Lean_mkApp4(v___x_1771_, v_fst_1769_, v_e_1742_, v_snd_1770_, v_h_1756_);
v___x_1773_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1769_, v___x_1772_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_);
return v___x_1773_;
}
else
{
lean_object* v___x_1774_; 
lean_dec(v___x_1767_);
v___x_1774_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1742_, v_h_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_);
return v___x_1774_;
}
}
else
{
lean_object* v_a_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1782_; 
lean_dec_ref(v_h_1756_);
lean_dec_ref(v_e_1742_);
v_a_1775_ = lean_ctor_get(v___x_1764_, 0);
v_isSharedCheck_1782_ = !lean_is_exclusive(v___x_1764_);
if (v_isSharedCheck_1782_ == 0)
{
v___x_1777_ = v___x_1764_;
v_isShared_1778_ = v_isSharedCheck_1782_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_a_1775_);
lean_dec(v___x_1764_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1782_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1780_; 
if (v_isShared_1778_ == 0)
{
v___x_1780_ = v___x_1777_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v_a_1775_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___boxed(lean_object* v_c_1815_, lean_object* v_e_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_Lean_Meta_Grind_Order_propagateSelfEqFalse(v_c_1815_, v_e_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_, v_a_1827_);
lean_dec(v_a_1827_);
lean_dec_ref(v_a_1826_);
lean_dec(v_a_1825_);
lean_dec_ref(v_a_1824_);
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_a_1820_);
lean_dec(v_a_1819_);
lean_dec(v_a_1818_);
lean_dec(v_a_1817_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(lean_object* v_e_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_){
_start:
{
lean_object* v___x_1834_; 
v___x_1834_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_1831_, v_a_1832_);
if (lean_ptr_tag(v___x_1834_) == 0)
{
lean_object* v_a_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1844_; 
v_a_1835_ = lean_ctor_get(v___x_1834_, 0);
v_isSharedCheck_1844_ = !lean_is_exclusive(v___x_1834_);
if (v_isSharedCheck_1844_ == 0)
{
v___x_1837_ = v___x_1834_;
v_isShared_1838_ = v_isSharedCheck_1844_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_a_1835_);
lean_dec(v___x_1834_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1844_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v_termMapInv_1839_; lean_object* v___x_1840_; lean_object* v___x_1842_; 
v_termMapInv_1839_ = lean_ctor_get(v_a_1835_, 4);
lean_inc_ref(v_termMapInv_1839_);
lean_dec(v_a_1835_);
v___x_1840_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1839_, v_e_1830_);
lean_dec_ref(v_termMapInv_1839_);
if (v_isShared_1838_ == 0)
{
lean_ctor_set(v___x_1837_, 0, v___x_1840_);
v___x_1842_ = v___x_1837_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v___x_1840_);
v___x_1842_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
return v___x_1842_;
}
}
}
else
{
lean_object* v_a_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1852_; 
v_a_1845_ = lean_ctor_get(v___x_1834_, 0);
v_isSharedCheck_1852_ = !lean_is_exclusive(v___x_1834_);
if (v_isSharedCheck_1852_ == 0)
{
v___x_1847_ = v___x_1834_;
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_a_1845_);
lean_dec(v___x_1834_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1850_; 
if (v_isShared_1848_ == 0)
{
v___x_1850_ = v___x_1847_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1851_; 
v_reuseFailAlloc_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1851_, 0, v_a_1845_);
v___x_1850_ = v_reuseFailAlloc_1851_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
return v___x_1850_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg___boxed(lean_object* v_e_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1853_, v_a_1854_, v_a_1855_);
lean_dec_ref(v_a_1855_);
lean_dec(v_a_1854_);
lean_dec_ref(v_e_1853_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(lean_object* v_e_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v___x_1870_; 
v___x_1870_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1858_, v_a_1859_, v_a_1867_);
return v___x_1870_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___boxed(lean_object* v_e_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_){
_start:
{
lean_object* v_res_1883_; 
v_res_1883_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(v_e_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_);
lean_dec(v_a_1881_);
lean_dec_ref(v_a_1880_);
lean_dec(v_a_1879_);
lean_dec_ref(v_a_1878_);
lean_dec(v_a_1877_);
lean_dec_ref(v_a_1876_);
lean_dec(v_a_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_a_1873_);
lean_dec(v_a_1872_);
lean_dec_ref(v_e_1871_);
return v_res_1883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___lam__0(lean_object* v_s_1884_){
_start:
{
lean_object* v_id_1885_; lean_object* v_nodes_1886_; lean_object* v_nodeMap_1887_; lean_object* v_cnstrs_1888_; lean_object* v_cnstrsOf_1889_; lean_object* v_cnstrPeers_1890_; lean_object* v_zero_x3f_1891_; lean_object* v_fixed_1892_; lean_object* v_sources_1893_; lean_object* v_targets_1894_; lean_object* v_proofs_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1903_; 
v_id_1885_ = lean_ctor_get(v_s_1884_, 0);
v_nodes_1886_ = lean_ctor_get(v_s_1884_, 1);
v_nodeMap_1887_ = lean_ctor_get(v_s_1884_, 2);
v_cnstrs_1888_ = lean_ctor_get(v_s_1884_, 3);
v_cnstrsOf_1889_ = lean_ctor_get(v_s_1884_, 4);
v_cnstrPeers_1890_ = lean_ctor_get(v_s_1884_, 5);
v_zero_x3f_1891_ = lean_ctor_get(v_s_1884_, 6);
v_fixed_1892_ = lean_ctor_get(v_s_1884_, 7);
v_sources_1893_ = lean_ctor_get(v_s_1884_, 8);
v_targets_1894_ = lean_ctor_get(v_s_1884_, 9);
v_proofs_1895_ = lean_ctor_get(v_s_1884_, 10);
v_isSharedCheck_1903_ = !lean_is_exclusive(v_s_1884_);
if (v_isSharedCheck_1903_ == 0)
{
lean_object* v_unused_1904_; 
v_unused_1904_ = lean_ctor_get(v_s_1884_, 11);
lean_dec(v_unused_1904_);
v___x_1897_ = v_s_1884_;
v_isShared_1898_ = v_isSharedCheck_1903_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_proofs_1895_);
lean_inc(v_targets_1894_);
lean_inc(v_sources_1893_);
lean_inc(v_fixed_1892_);
lean_inc(v_zero_x3f_1891_);
lean_inc(v_cnstrPeers_1890_);
lean_inc(v_cnstrsOf_1889_);
lean_inc(v_cnstrs_1888_);
lean_inc(v_nodeMap_1887_);
lean_inc(v_nodes_1886_);
lean_inc(v_id_1885_);
lean_dec(v_s_1884_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1903_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___x_1899_; lean_object* v___x_1901_; 
v___x_1899_ = lean_box(0);
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 11, v___x_1899_);
v___x_1901_ = v___x_1897_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v_id_1885_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v_nodes_1886_);
lean_ctor_set(v_reuseFailAlloc_1902_, 2, v_nodeMap_1887_);
lean_ctor_set(v_reuseFailAlloc_1902_, 3, v_cnstrs_1888_);
lean_ctor_set(v_reuseFailAlloc_1902_, 4, v_cnstrsOf_1889_);
lean_ctor_set(v_reuseFailAlloc_1902_, 5, v_cnstrPeers_1890_);
lean_ctor_set(v_reuseFailAlloc_1902_, 6, v_zero_x3f_1891_);
lean_ctor_set(v_reuseFailAlloc_1902_, 7, v_fixed_1892_);
lean_ctor_set(v_reuseFailAlloc_1902_, 8, v_sources_1893_);
lean_ctor_set(v_reuseFailAlloc_1902_, 9, v_targets_1894_);
lean_ctor_set(v_reuseFailAlloc_1902_, 10, v_proofs_1895_);
lean_ctor_set(v_reuseFailAlloc_1902_, 11, v___x_1899_);
v___x_1901_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
return v___x_1901_;
}
}
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1911_ = lean_box(0);
v___x_1912_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1));
v___x_1913_ = l_Lean_mkConst(v___x_1912_, v___x_1911_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(lean_object* v_as_x27_1914_, lean_object* v_b_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_){
_start:
{
if (!lean_is_scalar(v_as_x27_1914_))
{
lean_object* v_head_1929_; lean_object* v_tail_1930_; lean_object* v___x_1931_; 
v_head_1929_ = lean_ctor_get(v_as_x27_1914_, 0);
v_tail_1930_ = lean_ctor_get(v_as_x27_1914_, 1);
v___x_1931_ = lean_box(0);
switch(lean_obj_tag(v_head_1929_))
{
case 0:
{
lean_object* v_c_1932_; lean_object* v_e_1933_; lean_object* v_u_1934_; lean_object* v_v_1935_; lean_object* v_k_x27_1936_; lean_object* v___x_1937_; 
v_c_1932_ = lean_ctor_get(v_head_1929_, 0);
v_e_1933_ = lean_ctor_get(v_head_1929_, 1);
v_u_1934_ = lean_ctor_get(v_head_1929_, 2);
v_v_1935_ = lean_ctor_get(v_head_1929_, 3);
v_k_x27_1936_ = lean_ctor_get(v_head_1929_, 4);
lean_inc_ref(v_e_1933_);
lean_inc_ref(v_c_1932_);
v___x_1937_ = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1932_, v_e_1933_, v_u_1934_, v_v_1935_, v_k_x27_1936_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
if (lean_ptr_tag(v___x_1937_) == 0)
{
lean_dec_ref_known(v___x_1937_, 1);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
else
{
return v___x_1937_;
}
}
case 1:
{
lean_object* v_c_1939_; lean_object* v_e_1940_; lean_object* v_u_1941_; lean_object* v_v_1942_; lean_object* v_k_x27_1943_; lean_object* v___x_1944_; 
v_c_1939_ = lean_ctor_get(v_head_1929_, 0);
v_e_1940_ = lean_ctor_get(v_head_1929_, 1);
v_u_1941_ = lean_ctor_get(v_head_1929_, 2);
v_v_1942_ = lean_ctor_get(v_head_1929_, 3);
v_k_x27_1943_ = lean_ctor_get(v_head_1929_, 4);
lean_inc_ref(v_e_1940_);
lean_inc_ref(v_c_1939_);
v___x_1944_ = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1939_, v_e_1940_, v_u_1941_, v_v_1942_, v_k_x27_1943_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
if (lean_ptr_tag(v___x_1944_) == 0)
{
lean_dec_ref_known(v___x_1944_, 1);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
else
{
return v___x_1944_;
}
}
default: 
{
lean_object* v_u_1946_; lean_object* v_v_1947_; lean_object* v___x_1948_; 
v_u_1946_ = lean_ctor_get(v_head_1929_, 0);
v_v_1947_ = lean_ctor_get(v_head_1929_, 1);
v___x_1948_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1946_, v___y_1916_, v___y_1917_, v___y_1925_);
if (lean_ptr_tag(v___x_1948_) == 0)
{
lean_object* v_a_1949_; lean_object* v___x_1950_; 
v_a_1949_ = lean_ctor_get(v___x_1948_, 0);
lean_inc(v_a_1949_);
lean_dec_ref_known(v___x_1948_, 1);
v___x_1950_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1947_, v___y_1916_, v___y_1917_, v___y_1925_);
if (lean_ptr_tag(v___x_1950_) == 0)
{
lean_object* v_a_1951_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v___x_2076_; 
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
lean_inc(v_a_1951_);
lean_dec_ref_known(v___x_1950_, 1);
v___x_2076_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_1949_, v___y_1917_);
if (lean_ptr_tag(v___x_2076_) == 0)
{
lean_object* v_a_2077_; uint8_t v___x_2078_; 
v_a_2077_ = lean_ctor_get(v___x_2076_, 0);
lean_inc(v_a_2077_);
lean_dec_ref_known(v___x_2076_, 1);
v___x_2078_ = lean_unbox(v_a_2077_);
lean_dec(v_a_2077_);
if (v___x_2078_ == 0)
{
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
goto v___jp_1952_;
}
else
{
lean_object* v___x_2079_; 
v___x_2079_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_1951_, v___y_1917_);
if (lean_ptr_tag(v___x_2079_) == 0)
{
lean_object* v_a_2080_; uint8_t v___x_2081_; 
v_a_2080_ = lean_ctor_get(v___x_2079_, 0);
lean_inc(v_a_2080_);
lean_dec_ref_known(v___x_2079_, 1);
v___x_2081_ = lean_unbox(v_a_2080_);
lean_dec(v_a_2080_);
if (v___x_2081_ == 0)
{
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
goto v___jp_1952_;
}
else
{
lean_object* v___x_2082_; 
v___x_2082_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_1949_, v_a_1951_, v___y_1917_);
if (lean_ptr_tag(v___x_2082_) == 0)
{
lean_object* v_a_2083_; uint8_t v___x_2084_; 
v_a_2083_ = lean_ctor_get(v___x_2082_, 0);
lean_inc(v_a_2083_);
lean_dec_ref_known(v___x_2082_, 1);
v___x_2084_ = lean_unbox(v_a_2083_);
if (v___x_2084_ == 0)
{
lean_object* v___x_2085_; 
v___x_2085_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1946_, v_v_1947_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
if (lean_ptr_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; lean_object* v___x_2087_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_a_2086_);
lean_dec_ref_known(v___x_2085_, 1);
v___x_2087_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1947_, v_u_1946_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
if (lean_ptr_tag(v___x_2087_) == 0)
{
lean_object* v_a_2088_; lean_object* v___x_2089_; 
v_a_2088_ = lean_ctor_get(v___x_2087_, 0);
lean_inc(v_a_2088_);
lean_dec_ref_known(v___x_2087_, 1);
lean_inc(v_a_1951_);
lean_inc(v_a_1949_);
v___x_2089_ = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v_a_1949_, v_a_1951_, v_a_2086_, v_a_2088_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
if (lean_ptr_tag(v___x_2089_) == 0)
{
lean_object* v_a_2090_; uint8_t v___x_2091_; lean_object* v___x_2092_; 
v_a_2090_ = lean_ctor_get(v___x_2089_, 0);
lean_inc(v_a_2090_);
lean_dec_ref_known(v___x_2089_, 1);
v___x_2091_ = lean_unbox(v_a_2083_);
lean_dec(v_a_2083_);
lean_inc(v_a_1951_);
lean_inc(v_a_1949_);
v___x_2092_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_a_1949_, v_a_1951_, v_a_2090_, v___x_2091_, v___y_1917_, v___y_1919_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
if (lean_ptr_tag(v___x_2092_) == 0)
{
lean_dec_ref_known(v___x_2092_, 1);
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
goto v___jp_1952_;
}
else
{
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
return v___x_2092_;
}
}
else
{
lean_object* v_a_2093_; lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2100_; 
lean_dec(v_a_2083_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2093_ = lean_ctor_get(v___x_2089_, 0);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2089_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2095_ = v___x_2089_;
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
else
{
lean_inc(v_a_2093_);
lean_dec(v___x_2089_);
v___x_2095_ = lean_box(0);
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
v_resetjp_2094_:
{
lean_object* v___x_2098_; 
if (v_isShared_2096_ == 0)
{
v___x_2098_ = v___x_2095_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v_a_2093_);
v___x_2098_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
return v___x_2098_;
}
}
}
}
else
{
lean_object* v_a_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2108_; 
lean_dec(v_a_2086_);
lean_dec(v_a_2083_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2101_ = lean_ctor_get(v___x_2087_, 0);
v_isSharedCheck_2108_ = !lean_is_exclusive(v___x_2087_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2103_ = v___x_2087_;
v_isShared_2104_ = v_isSharedCheck_2108_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_a_2101_);
lean_dec(v___x_2087_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2108_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v___x_2106_; 
if (v_isShared_2104_ == 0)
{
v___x_2106_ = v___x_2103_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v_a_2101_);
v___x_2106_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
return v___x_2106_;
}
}
}
}
else
{
lean_object* v_a_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2116_; 
lean_dec(v_a_2083_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2109_ = lean_ctor_get(v___x_2085_, 0);
v_isSharedCheck_2116_ = !lean_is_exclusive(v___x_2085_);
if (v_isSharedCheck_2116_ == 0)
{
v___x_2111_ = v___x_2085_;
v_isShared_2112_ = v_isSharedCheck_2116_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_a_2109_);
lean_dec(v___x_2085_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2116_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v___x_2114_; 
if (v_isShared_2112_ == 0)
{
v___x_2114_ = v___x_2111_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v_a_2109_);
v___x_2114_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
return v___x_2114_;
}
}
}
}
else
{
lean_dec(v_a_2083_);
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
v___y_1959_ = v___y_1922_;
v___y_1960_ = v___y_1923_;
v___y_1961_ = v___y_1924_;
v___y_1962_ = v___y_1925_;
v___y_1963_ = v___y_1926_;
goto v___jp_1952_;
}
}
else
{
lean_object* v_a_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2124_; 
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2117_ = lean_ctor_get(v___x_2082_, 0);
v_isSharedCheck_2124_ = !lean_is_exclusive(v___x_2082_);
if (v_isSharedCheck_2124_ == 0)
{
v___x_2119_ = v___x_2082_;
v_isShared_2120_ = v_isSharedCheck_2124_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_a_2117_);
lean_dec(v___x_2082_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2124_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v___x_2122_; 
if (v_isShared_2120_ == 0)
{
v___x_2122_ = v___x_2119_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v_a_2117_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
}
}
else
{
lean_object* v_a_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2132_; 
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2125_ = lean_ctor_get(v___x_2079_, 0);
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2079_);
if (v_isSharedCheck_2132_ == 0)
{
v___x_2127_ = v___x_2079_;
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_a_2125_);
lean_dec(v___x_2079_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2132_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2130_; 
if (v_isShared_2128_ == 0)
{
v___x_2130_ = v___x_2127_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v_a_2125_);
v___x_2130_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
return v___x_2130_;
}
}
}
}
}
else
{
lean_object* v_a_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2140_; 
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2133_ = lean_ctor_get(v___x_2076_, 0);
v_isSharedCheck_2140_ = !lean_is_exclusive(v___x_2076_);
if (v_isSharedCheck_2140_ == 0)
{
v___x_2135_ = v___x_2076_;
v_isShared_2136_ = v_isSharedCheck_2140_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_a_2133_);
lean_dec(v___x_2076_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2140_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
lean_object* v___x_2138_; 
if (v_isShared_2136_ == 0)
{
v___x_2138_ = v___x_2135_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v_a_2133_);
v___x_2138_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
return v___x_2138_;
}
}
}
v___jp_1952_:
{
lean_object* v___x_1964_; 
v___x_1964_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_a_1949_, v___y_1954_, v___y_1962_);
if (lean_ptr_tag(v___x_1964_) == 0)
{
lean_object* v_a_1965_; 
v_a_1965_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_a_1965_);
lean_dec_ref_known(v___x_1964_, 1);
if (lean_obj_tag(v_a_1965_) == 1)
{
lean_object* v_val_1966_; lean_object* v_fst_1967_; lean_object* v_snd_1968_; lean_object* v___x_1969_; 
v_val_1966_ = lean_ctor_get(v_a_1965_, 0);
lean_inc(v_val_1966_);
lean_dec_ref_known(v_a_1965_, 1);
v_fst_1967_ = lean_ctor_get(v_val_1966_, 0);
lean_inc(v_fst_1967_);
v_snd_1968_ = lean_ctor_get(v_val_1966_, 1);
lean_inc(v_snd_1968_);
lean_dec(v_val_1966_);
v___x_1969_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_a_1951_, v___y_1954_, v___y_1962_);
if (lean_ptr_tag(v___x_1969_) == 0)
{
lean_object* v_a_1970_; 
v_a_1970_ = lean_ctor_get(v___x_1969_, 0);
lean_inc(v_a_1970_);
lean_dec_ref_known(v___x_1969_, 1);
if (lean_obj_tag(v_a_1970_) == 1)
{
lean_object* v_val_1971_; lean_object* v_fst_1972_; lean_object* v_snd_1973_; lean_object* v___x_1974_; 
v_val_1971_ = lean_ctor_get(v_a_1970_, 0);
lean_inc(v_val_1971_);
lean_dec_ref_known(v_a_1970_, 1);
v_fst_1972_ = lean_ctor_get(v_val_1971_, 0);
lean_inc(v_fst_1972_);
v_snd_1973_ = lean_ctor_get(v_val_1971_, 1);
lean_inc(v_snd_1973_);
lean_dec(v_val_1971_);
v___x_1974_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1967_, v___y_1954_);
if (lean_ptr_tag(v___x_1974_) == 0)
{
lean_object* v_a_1975_; uint8_t v___x_1976_; 
v_a_1975_ = lean_ctor_get(v___x_1974_, 0);
lean_inc(v_a_1975_);
lean_dec_ref_known(v___x_1974_, 1);
v___x_1976_ = lean_unbox(v_a_1975_);
lean_dec(v_a_1975_);
if (v___x_1976_ == 0)
{
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
else
{
lean_object* v___x_1978_; 
v___x_1978_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1972_, v___y_1954_);
if (lean_ptr_tag(v___x_1978_) == 0)
{
lean_object* v_a_1979_; uint8_t v___x_1980_; 
v_a_1979_ = lean_ctor_get(v___x_1978_, 0);
lean_inc(v_a_1979_);
lean_dec_ref_known(v___x_1978_, 1);
v___x_1980_ = lean_unbox(v_a_1979_);
lean_dec(v_a_1979_);
if (v___x_1980_ == 0)
{
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
else
{
lean_object* v___x_1982_; 
v___x_1982_ = l_Lean_Meta_Grind_isEqv___redArg(v_fst_1967_, v_fst_1972_, v___y_1954_);
if (lean_ptr_tag(v___x_1982_) == 0)
{
lean_object* v_a_1983_; uint8_t v___x_1984_; 
v_a_1983_ = lean_ctor_get(v___x_1982_, 0);
lean_inc(v_a_1983_);
lean_dec_ref_known(v___x_1982_, 1);
v___x_1984_ = lean_unbox(v_a_1983_);
if (v___x_1984_ == 0)
{
lean_object* v___x_1985_; 
v___x_1985_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1946_, v_v_1947_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
if (lean_ptr_tag(v___x_1985_) == 0)
{
lean_object* v_a_1986_; lean_object* v___x_1987_; 
v_a_1986_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_a_1986_);
lean_dec_ref_known(v___x_1985_, 1);
v___x_1987_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1947_, v_u_1946_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
if (lean_ptr_tag(v___x_1987_) == 0)
{
lean_object* v_a_1988_; lean_object* v___x_1989_; 
v_a_1988_ = lean_ctor_get(v___x_1987_, 0);
lean_inc(v_a_1988_);
lean_dec_ref_known(v___x_1987_, 1);
lean_inc(v_a_1951_);
lean_inc(v_a_1949_);
v___x_1989_ = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v_a_1949_, v_a_1951_, v_a_1986_, v_a_1988_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
if (lean_ptr_tag(v___x_1989_) == 0)
{
lean_object* v_a_1990_; lean_object* v___x_1991_; 
v_a_1990_ = lean_ctor_get(v___x_1989_, 0);
lean_inc(v_a_1990_);
lean_dec_ref_known(v___x_1989_, 1);
lean_inc(v_a_1949_);
v___x_1991_ = lean_infer_type(v_a_1949_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
if (lean_ptr_tag(v___x_1991_) == 0)
{
lean_object* v_a_1992_; lean_object* v___x_1993_; uint8_t v___x_1994_; 
v_a_1992_ = lean_ctor_get(v___x_1991_, 0);
lean_inc(v_a_1992_);
lean_dec_ref_known(v___x_1991_, 1);
v___x_1993_ = l_Lean_Int_mkType;
v___x_1994_ = lean_expr_eqv(v_a_1992_, v___x_1993_);
lean_dec(v_a_1992_);
if (v___x_1994_ == 0)
{
lean_dec(v_a_1990_);
lean_dec(v_a_1983_);
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
else
{
lean_object* v___x_1996_; lean_object* v___x_1997_; uint8_t v___x_1998_; lean_object* v___x_1999_; 
v___x_1996_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2);
lean_inc(v_fst_1972_);
lean_inc(v_fst_1967_);
v___x_1997_ = l_Lean_mkApp7(v___x_1996_, v_fst_1967_, v_fst_1972_, v_a_1949_, v_a_1951_, v_snd_1968_, v_snd_1973_, v_a_1990_);
v___x_1998_ = lean_unbox(v_a_1983_);
lean_dec(v_a_1983_);
v___x_1999_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_fst_1967_, v_fst_1972_, v___x_1997_, v___x_1998_, v___y_1954_, v___y_1956_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
if (lean_ptr_tag(v___x_1999_) == 0)
{
lean_dec_ref_known(v___x_1999_, 1);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
else
{
return v___x_1999_;
}
}
}
else
{
lean_object* v_a_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2008_; 
lean_dec(v_a_1990_);
lean_dec(v_a_1983_);
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2001_ = lean_ctor_get(v___x_1991_, 0);
v_isSharedCheck_2008_ = !lean_is_exclusive(v___x_1991_);
if (v_isSharedCheck_2008_ == 0)
{
v___x_2003_ = v___x_1991_;
v_isShared_2004_ = v_isSharedCheck_2008_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_a_2001_);
lean_dec(v___x_1991_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2008_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2006_; 
if (v_isShared_2004_ == 0)
{
v___x_2006_ = v___x_2003_;
goto v_reusejp_2005_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v_a_2001_);
v___x_2006_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2005_;
}
v_reusejp_2005_:
{
return v___x_2006_;
}
}
}
}
else
{
lean_object* v_a_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2016_; 
lean_dec(v_a_1983_);
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2009_ = lean_ctor_get(v___x_1989_, 0);
v_isSharedCheck_2016_ = !lean_is_exclusive(v___x_1989_);
if (v_isSharedCheck_2016_ == 0)
{
v___x_2011_ = v___x_1989_;
v_isShared_2012_ = v_isSharedCheck_2016_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_a_2009_);
lean_dec(v___x_1989_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2016_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2014_; 
if (v_isShared_2012_ == 0)
{
v___x_2014_ = v___x_2011_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v_a_2009_);
v___x_2014_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
return v___x_2014_;
}
}
}
}
else
{
lean_object* v_a_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2024_; 
lean_dec(v_a_1986_);
lean_dec(v_a_1983_);
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2017_ = lean_ctor_get(v___x_1987_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_1987_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2019_ = v___x_1987_;
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_a_2017_);
lean_dec(v___x_1987_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v___x_2022_; 
if (v_isShared_2020_ == 0)
{
v___x_2022_ = v___x_2019_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_a_2017_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
}
else
{
lean_object* v_a_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2032_; 
lean_dec(v_a_1983_);
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2025_ = lean_ctor_get(v___x_1985_, 0);
v_isSharedCheck_2032_ = !lean_is_exclusive(v___x_1985_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_2027_ = v___x_1985_;
v_isShared_2028_ = v_isSharedCheck_2032_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_a_2025_);
lean_dec(v___x_1985_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2032_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v___x_2030_; 
if (v_isShared_2028_ == 0)
{
v___x_2030_ = v___x_2027_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_a_2025_);
v___x_2030_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
return v___x_2030_;
}
}
}
}
else
{
lean_dec(v_a_1983_);
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
}
else
{
lean_object* v_a_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2041_; 
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2034_ = lean_ctor_get(v___x_1982_, 0);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2036_ = v___x_1982_;
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_a_2034_);
lean_dec(v___x_1982_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2039_; 
if (v_isShared_2037_ == 0)
{
v___x_2039_ = v___x_2036_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_a_2034_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
}
}
else
{
lean_object* v_a_2042_; lean_object* v___x_2044_; uint8_t v_isShared_2045_; uint8_t v_isSharedCheck_2049_; 
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2042_ = lean_ctor_get(v___x_1978_, 0);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_1978_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2044_ = v___x_1978_;
v_isShared_2045_ = v_isSharedCheck_2049_;
goto v_resetjp_2043_;
}
else
{
lean_inc(v_a_2042_);
lean_dec(v___x_1978_);
v___x_2044_ = lean_box(0);
v_isShared_2045_ = v_isSharedCheck_2049_;
goto v_resetjp_2043_;
}
v_resetjp_2043_:
{
lean_object* v___x_2047_; 
if (v_isShared_2045_ == 0)
{
v___x_2047_ = v___x_2044_;
goto v_reusejp_2046_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v_a_2042_);
v___x_2047_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2046_;
}
v_reusejp_2046_:
{
return v___x_2047_;
}
}
}
}
}
else
{
lean_object* v_a_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2057_; 
lean_dec(v_snd_1973_);
lean_dec(v_fst_1972_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2050_ = lean_ctor_get(v___x_1974_, 0);
v_isSharedCheck_2057_ = !lean_is_exclusive(v___x_1974_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2052_ = v___x_1974_;
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_a_2050_);
lean_dec(v___x_1974_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2055_; 
if (v_isShared_2053_ == 0)
{
v___x_2055_ = v___x_2052_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_a_2050_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
}
}
else
{
lean_dec(v_a_1970_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
}
else
{
lean_object* v_a_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2066_; 
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2059_ = lean_ctor_get(v___x_1969_, 0);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_1969_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2061_ = v___x_1969_;
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_a_2059_);
lean_dec(v___x_1969_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2064_; 
if (v_isShared_2062_ == 0)
{
v___x_2064_ = v___x_2061_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_a_2059_);
v___x_2064_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
return v___x_2064_;
}
}
}
}
else
{
lean_dec(v_a_1965_);
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_as_x27_1914_ = v_tail_1930_;
v_b_1915_ = v___x_1931_;
goto _start;
}
}
else
{
lean_object* v_a_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2075_; 
lean_dec(v_a_1951_);
lean_dec(v_a_1949_);
v_a_2068_ = lean_ctor_get(v___x_1964_, 0);
v_isSharedCheck_2075_ = !lean_is_exclusive(v___x_1964_);
if (v_isSharedCheck_2075_ == 0)
{
v___x_2070_ = v___x_1964_;
v_isShared_2071_ = v_isSharedCheck_2075_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_a_2068_);
lean_dec(v___x_1964_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2075_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2073_; 
if (v_isShared_2071_ == 0)
{
v___x_2073_ = v___x_2070_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v_a_2068_);
v___x_2073_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
return v___x_2073_;
}
}
}
}
}
else
{
lean_object* v_a_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2148_; 
lean_dec(v_a_1949_);
v_a_2141_ = lean_ctor_get(v___x_1950_, 0);
v_isSharedCheck_2148_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_2148_ == 0)
{
v___x_2143_ = v___x_1950_;
v_isShared_2144_ = v_isSharedCheck_2148_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_a_2141_);
lean_dec(v___x_1950_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2148_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2146_; 
if (v_isShared_2144_ == 0)
{
v___x_2146_ = v___x_2143_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v_a_2141_);
v___x_2146_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
return v___x_2146_;
}
}
}
}
else
{
lean_object* v_a_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2156_; 
v_a_2149_ = lean_ctor_get(v___x_1948_, 0);
v_isSharedCheck_2156_ = !lean_is_exclusive(v___x_1948_);
if (v_isSharedCheck_2156_ == 0)
{
v___x_2151_ = v___x_1948_;
v_isShared_2152_ = v_isSharedCheck_2156_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_a_2149_);
lean_dec(v___x_1948_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2156_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___x_2154_; 
if (v_isShared_2152_ == 0)
{
v___x_2154_ = v___x_2151_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v_a_2149_);
v___x_2154_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
return v___x_2154_;
}
}
}
}
}
}
else
{
lean_object* v___x_1928_; 
v___x_1928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1928_, 0, v_b_1915_);
return v___x_1928_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___boxed(lean_object* v_as_x27_2157_, lean_object* v_b_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_){
_start:
{
lean_object* v_res_2171_; 
v_res_2171_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_2157_, v_b_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_);
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec(v___y_2160_);
lean_dec(v___y_2159_);
lean_dec(v_as_x27_2157_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
lean_object* v___f_2185_; lean_object* v___x_2186_; 
v___f_2185_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0));
v___x_2186_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2173_, v_a_2174_, v_a_2182_);
if (lean_ptr_tag(v___x_2186_) == 0)
{
lean_object* v_a_2187_; lean_object* v_propagate_2188_; lean_object* v___x_2189_; 
v_a_2187_ = lean_ctor_get(v___x_2186_, 0);
lean_inc(v_a_2187_);
lean_dec_ref_known(v___x_2186_, 1);
v_propagate_2188_ = lean_ctor_get(v_a_2187_, 11);
lean_inc(v_propagate_2188_);
lean_dec(v_a_2187_);
v___x_2189_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_2185_, v_a_2173_, v_a_2174_);
if (lean_ptr_tag(v___x_2189_) == 0)
{
lean_object* v___x_2190_; lean_object* v___x_2191_; 
lean_dec_ref_known(v___x_2189_, 1);
v___x_2190_ = lean_box(0);
v___x_2191_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_propagate_2188_, v___x_2190_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v_a_2178_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
lean_dec(v_propagate_2188_);
if (lean_ptr_tag(v___x_2191_) == 0)
{
lean_object* v___x_2193_; uint8_t v_isShared_2194_; uint8_t v_isSharedCheck_2198_; 
v_isSharedCheck_2198_ = !lean_is_exclusive(v___x_2191_);
if (v_isSharedCheck_2198_ == 0)
{
lean_object* v_unused_2199_; 
v_unused_2199_ = lean_ctor_get(v___x_2191_, 0);
lean_dec(v_unused_2199_);
v___x_2193_ = v___x_2191_;
v_isShared_2194_ = v_isSharedCheck_2198_;
goto v_resetjp_2192_;
}
else
{
lean_dec(v___x_2191_);
v___x_2193_ = lean_box(0);
v_isShared_2194_ = v_isSharedCheck_2198_;
goto v_resetjp_2192_;
}
v_resetjp_2192_:
{
lean_object* v___x_2196_; 
if (v_isShared_2194_ == 0)
{
lean_ctor_set(v___x_2193_, 0, v___x_2190_);
v___x_2196_ = v___x_2193_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v___x_2190_);
v___x_2196_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
return v___x_2196_;
}
}
}
else
{
return v___x_2191_;
}
}
else
{
lean_dec(v_propagate_2188_);
return v___x_2189_;
}
}
else
{
lean_object* v_a_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2207_; 
v_a_2200_ = lean_ctor_get(v___x_2186_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_2186_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2202_ = v___x_2186_;
v_isShared_2203_ = v_isSharedCheck_2207_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_a_2200_);
lean_dec(v___x_2186_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2207_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v___x_2205_; 
if (v_isShared_2203_ == 0)
{
v___x_2205_ = v___x_2202_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v_a_2200_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
return v___x_2205_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___boxed(lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_, v_a_2212_, v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_);
lean_dec(v_a_2218_);
lean_dec_ref(v_a_2217_);
lean_dec(v_a_2216_);
lean_dec_ref(v_a_2215_);
lean_dec(v_a_2214_);
lean_dec_ref(v_a_2213_);
lean_dec(v_a_2212_);
lean_dec_ref(v_a_2211_);
lean_dec(v_a_2210_);
lean_dec(v_a_2209_);
lean_dec(v_a_2208_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(lean_object* v_as_2221_, lean_object* v_as_x27_2222_, lean_object* v_b_2223_, lean_object* v_a_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
lean_object* v___x_2237_; 
v___x_2237_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_2222_, v_b_2223_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
return v___x_2237_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___boxed(lean_object* v_as_2238_, lean_object* v_as_x27_2239_, lean_object* v_b_2240_, lean_object* v_a_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_){
_start:
{
lean_object* v_res_2254_; 
v_res_2254_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(v_as_2238_, v_as_x27_2239_, v_b_2240_, v_a_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_);
lean_dec(v___y_2252_);
lean_dec_ref(v___y_2251_);
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
lean_dec(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec(v___y_2242_);
lean_dec(v_as_x27_2239_);
lean_dec(v_as_2238_);
return v_res_2254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(lean_object* v_e_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
lean_object* v___x_2263_; 
v___x_2263_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2256_, v_a_2260_);
if (lean_ptr_tag(v___x_2263_) == 0)
{
lean_object* v_a_2264_; lean_object* v_termMapInv_2265_; lean_object* v___x_2266_; 
v_a_2264_ = lean_ctor_get(v___x_2263_, 0);
lean_inc(v_a_2264_);
lean_dec_ref_known(v___x_2263_, 1);
v_termMapInv_2265_ = lean_ctor_get(v_a_2264_, 4);
lean_inc_ref(v_termMapInv_2265_);
lean_dec(v_a_2264_);
v___x_2266_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2265_, v_e_2255_);
lean_dec_ref(v_termMapInv_2265_);
if (lean_obj_tag(v___x_2266_) == 1)
{
lean_object* v_val_2267_; lean_object* v_fst_2268_; lean_object* v___x_2269_; 
lean_dec_ref(v_e_2255_);
v_val_2267_ = lean_ctor_get(v___x_2266_, 0);
lean_inc(v_val_2267_);
lean_dec_ref_known(v___x_2266_, 1);
v_fst_2268_ = lean_ctor_get(v_val_2267_, 0);
lean_inc(v_fst_2268_);
lean_dec(v_val_2267_);
v___x_2269_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_2268_, v_a_2256_);
if (lean_ptr_tag(v___x_2269_) == 0)
{
lean_object* v_a_2270_; uint8_t v___x_2271_; 
v_a_2270_ = lean_ctor_get(v___x_2269_, 0);
v___x_2271_ = lean_unbox(v_a_2270_);
if (v___x_2271_ == 0)
{
lean_dec(v_fst_2268_);
return v___x_2269_;
}
else
{
lean_object* v___x_2272_; 
lean_dec_ref_known(v___x_2269_, 1);
v___x_2272_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_fst_2268_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_);
return v___x_2272_;
}
}
else
{
lean_dec(v_fst_2268_);
return v___x_2269_;
}
}
else
{
lean_object* v___x_2273_; 
lean_dec(v___x_2266_);
v___x_2273_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2255_, v_a_2256_);
if (lean_ptr_tag(v___x_2273_) == 0)
{
lean_object* v_a_2274_; uint8_t v___x_2275_; 
v_a_2274_ = lean_ctor_get(v___x_2273_, 0);
v___x_2275_ = lean_unbox(v_a_2274_);
if (v___x_2275_ == 0)
{
lean_dec_ref(v_e_2255_);
return v___x_2273_;
}
else
{
lean_object* v___x_2276_; 
lean_dec_ref_known(v___x_2273_, 1);
v___x_2276_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_);
return v___x_2276_;
}
}
else
{
lean_dec_ref(v_e_2255_);
return v___x_2273_;
}
}
}
else
{
lean_object* v_a_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2284_; 
lean_dec_ref(v_e_2255_);
v_a_2277_ = lean_ctor_get(v___x_2263_, 0);
v_isSharedCheck_2284_ = !lean_is_exclusive(v___x_2263_);
if (v_isSharedCheck_2284_ == 0)
{
v___x_2279_ = v___x_2263_;
v_isShared_2280_ = v_isSharedCheck_2284_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_a_2277_);
lean_dec(v___x_2263_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2284_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2282_; 
if (v_isShared_2280_ == 0)
{
v___x_2282_ = v___x_2279_;
goto v_reusejp_2281_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v_a_2277_);
v___x_2282_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2281_;
}
v_reusejp_2281_:
{
return v___x_2282_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg___boxed(lean_object* v_e_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_){
_start:
{
lean_object* v_res_2293_; 
v_res_2293_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_);
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec_ref(v_a_2287_);
lean_dec(v_a_2286_);
return v_res_2293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(lean_object* v_e_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v___x_2307_; 
v___x_2307_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2294_, v_a_2296_, v_a_2300_, v_a_2302_, v_a_2303_, v_a_2304_, v_a_2305_);
return v___x_2307_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___boxed(lean_object* v_e_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v_res_2321_; 
v_res_2321_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(v_e_2308_, v_a_2309_, v_a_2310_, v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_);
lean_dec(v_a_2319_);
lean_dec_ref(v_a_2318_);
lean_dec(v_a_2317_);
lean_dec_ref(v_a_2316_);
lean_dec(v_a_2315_);
lean_dec_ref(v_a_2314_);
lean_dec(v_a_2313_);
lean_dec_ref(v_a_2312_);
lean_dec(v_a_2311_);
lean_dec(v_a_2310_);
lean_dec(v_a_2309_);
return v_res_2321_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2(void){
_start:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
v___x_2328_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_2329_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_2330_ = l_Lean_Name_append(v___x_2329_, v___x_2328_);
return v___x_2330_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4(void){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
v___x_2332_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__3));
v___x_2333_ = l_Lean_stringToMessageData(v___x_2332_);
return v___x_2333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(lean_object* v_u_2335_, lean_object* v_v_2336_, lean_object* v_k_2337_, lean_object* v_c_2338_, lean_object* v_e_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v___x_2352_; 
lean_inc_ref(v_e_2339_);
v___x_2352_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2339_, v_a_2341_, v_a_2345_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_);
if (lean_ptr_tag(v___x_2352_) == 0)
{
lean_object* v_a_2353_; lean_object* v___x_2355_; uint8_t v_isShared_2356_; uint8_t v_isSharedCheck_2452_; 
v_a_2353_ = lean_ctor_get(v___x_2352_, 0);
v_isSharedCheck_2452_ = !lean_is_exclusive(v___x_2352_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2355_ = v___x_2352_;
v_isShared_2356_ = v_isSharedCheck_2452_;
goto v_resetjp_2354_;
}
else
{
lean_inc(v_a_2353_);
lean_dec(v___x_2352_);
v___x_2355_ = lean_box(0);
v_isShared_2356_ = v_isSharedCheck_2452_;
goto v_resetjp_2354_;
}
v_resetjp_2354_:
{
uint8_t v___x_2357_; 
v___x_2357_ = lean_unbox(v_a_2353_);
lean_dec(v_a_2353_);
if (v___x_2357_ == 0)
{
lean_object* v_toCold_2358_; lean_object* v_options_2359_; lean_object* v_inheritedTraceOptions_2360_; uint8_t v_hasTrace_2361_; lean_object* v___x_2362_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v___y_2369_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2374_; 
v_toCold_2358_ = lean_ctor_get(v_a_2349_, 0);
v_options_2359_ = lean_ctor_get(v_toCold_2358_, 2);
v_inheritedTraceOptions_2360_ = lean_ctor_get(v_toCold_2358_, 11);
v_hasTrace_2361_ = lean_ctor_get_uint8(v_options_2359_, sizeof(void*)*1);
v___x_2362_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_2338_);
if (v_hasTrace_2361_ == 0)
{
v___y_2364_ = v_a_2340_;
v___y_2365_ = v_a_2341_;
v___y_2366_ = v_a_2342_;
v___y_2367_ = v_a_2343_;
v___y_2368_ = v_a_2344_;
v___y_2369_ = v_a_2345_;
v___y_2370_ = v_a_2346_;
v___y_2371_ = v_a_2347_;
v___y_2372_ = v_a_2348_;
v___y_2373_ = v_a_2349_;
v___y_2374_ = v_a_2350_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2382_; lean_object* v___x_2383_; uint8_t v___x_2384_; 
v___x_2382_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_2383_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2);
v___x_2384_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2360_, v_options_2359_, v___x_2383_);
if (v___x_2384_ == 0)
{
v___y_2364_ = v_a_2340_;
v___y_2365_ = v_a_2341_;
v___y_2366_ = v_a_2342_;
v___y_2367_ = v_a_2343_;
v___y_2368_ = v_a_2344_;
v___y_2369_ = v_a_2345_;
v___y_2370_ = v_a_2346_;
v___y_2371_ = v_a_2347_;
v___y_2372_ = v_a_2348_;
v___y_2373_ = v_a_2349_;
v___y_2374_ = v_a_2350_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2385_; 
v___x_2385_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2335_, v_a_2340_, v_a_2341_, v_a_2349_);
if (lean_ptr_tag(v___x_2385_) == 0)
{
lean_object* v_a_2386_; lean_object* v___x_2387_; 
v_a_2386_ = lean_ctor_get(v___x_2385_, 0);
lean_inc(v_a_2386_);
lean_dec_ref_known(v___x_2385_, 1);
v___x_2387_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2336_, v_a_2340_, v_a_2341_, v_a_2349_);
if (lean_ptr_tag(v___x_2387_) == 0)
{
lean_object* v_a_2388_; lean_object* v___x_2389_; 
v_a_2388_ = lean_ctor_get(v___x_2387_, 0);
lean_inc(v_a_2388_);
lean_dec_ref_known(v___x_2387_, 1);
v___x_2389_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_2338_, v_a_2340_, v_a_2341_, v_a_2349_);
if (lean_ptr_tag(v___x_2389_) == 0)
{
lean_object* v_a_2390_; lean_object* v_k_2391_; uint8_t v_strict_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___y_2409_; 
v_a_2390_ = lean_ctor_get(v___x_2389_, 0);
lean_inc(v_a_2390_);
lean_dec_ref_known(v___x_2389_, 1);
v_k_2391_ = lean_ctor_get(v_k_2337_, 0);
v_strict_2392_ = lean_ctor_get_uint8(v_k_2337_, sizeof(void*)*1);
v___x_2393_ = l_Lean_MessageData_ofExpr(v_a_2386_);
v___x_2394_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2404_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2404_, 0, v___x_2393_);
lean_ctor_set(v___x_2404_, 1, v___x_2394_);
v___x_2405_ = l_Lean_MessageData_ofExpr(v_a_2388_);
v___x_2406_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2406_, 0, v___x_2404_);
lean_ctor_set(v___x_2406_, 1, v___x_2405_);
v___x_2407_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2406_);
lean_ctor_set(v___x_2407_, 1, v___x_2394_);
if (v_strict_2392_ == 0)
{
lean_object* v___x_2420_; 
v___x_2420_ = l_Int_repr(v_k_2391_);
v___y_2409_ = v___x_2420_;
goto v___jp_2408_;
}
else
{
lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2421_ = l_Int_repr(v_k_2391_);
v___x_2422_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2423_ = lean_string_append(v___x_2421_, v___x_2422_);
v___y_2409_ = v___x_2423_;
goto v___jp_2408_;
}
v___jp_2395_:
{
lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___x_2398_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2398_, 0, v___y_2397_);
v___x_2399_ = l_Lean_MessageData_ofFormat(v___x_2398_);
v___x_2400_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2400_, 0, v___y_2396_);
lean_ctor_set(v___x_2400_, 1, v___x_2399_);
v___x_2401_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2400_);
lean_ctor_set(v___x_2401_, 1, v___x_2394_);
v___x_2402_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2401_);
lean_ctor_set(v___x_2402_, 1, v_a_2390_);
v___x_2403_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_2382_, v___x_2402_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_);
if (lean_ptr_tag(v___x_2403_) == 0)
{
lean_dec_ref_known(v___x_2403_, 1);
v___y_2364_ = v_a_2340_;
v___y_2365_ = v_a_2341_;
v___y_2366_ = v_a_2342_;
v___y_2367_ = v_a_2343_;
v___y_2368_ = v_a_2344_;
v___y_2369_ = v_a_2345_;
v___y_2370_ = v_a_2346_;
v___y_2371_ = v_a_2347_;
v___y_2372_ = v_a_2348_;
v___y_2373_ = v_a_2349_;
v___y_2374_ = v_a_2350_;
goto v___jp_2363_;
}
else
{
lean_dec_ref(v___x_2362_);
lean_del_object(v___x_2355_);
lean_dec_ref(v_e_2339_);
lean_dec_ref(v_c_2338_);
lean_dec(v_v_2336_);
lean_dec(v_u_2335_);
return v___x_2403_;
}
}
v___jp_2408_:
{
lean_object* v_k_2410_; uint8_t v_strict_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; 
v_k_2410_ = lean_ctor_get(v___x_2362_, 0);
v_strict_2411_ = lean_ctor_get_uint8(v___x_2362_, sizeof(void*)*1);
v___x_2412_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___y_2409_);
v___x_2413_ = l_Lean_MessageData_ofFormat(v___x_2412_);
v___x_2414_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2407_);
lean_ctor_set(v___x_2414_, 1, v___x_2413_);
v___x_2415_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2414_);
lean_ctor_set(v___x_2415_, 1, v___x_2394_);
if (v_strict_2411_ == 0)
{
lean_object* v___x_2416_; 
v___x_2416_ = l_Int_repr(v_k_2410_);
v___y_2396_ = v___x_2415_;
v___y_2397_ = v___x_2416_;
goto v___jp_2395_;
}
else
{
lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
v___x_2417_ = l_Int_repr(v_k_2410_);
v___x_2418_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2419_ = lean_string_append(v___x_2417_, v___x_2418_);
v___y_2396_ = v___x_2415_;
v___y_2397_ = v___x_2419_;
goto v___jp_2395_;
}
}
}
else
{
lean_object* v_a_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2431_; 
lean_dec(v_a_2388_);
lean_dec(v_a_2386_);
lean_dec_ref(v___x_2362_);
lean_del_object(v___x_2355_);
lean_dec_ref(v_e_2339_);
lean_dec_ref(v_c_2338_);
lean_dec(v_v_2336_);
lean_dec(v_u_2335_);
v_a_2424_ = lean_ctor_get(v___x_2389_, 0);
v_isSharedCheck_2431_ = !lean_is_exclusive(v___x_2389_);
if (v_isSharedCheck_2431_ == 0)
{
v___x_2426_ = v___x_2389_;
v_isShared_2427_ = v_isSharedCheck_2431_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_a_2424_);
lean_dec(v___x_2389_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2431_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v___x_2429_; 
if (v_isShared_2427_ == 0)
{
v___x_2429_ = v___x_2426_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2430_; 
v_reuseFailAlloc_2430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2430_, 0, v_a_2424_);
v___x_2429_ = v_reuseFailAlloc_2430_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
return v___x_2429_;
}
}
}
}
else
{
lean_object* v_a_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2439_; 
lean_dec(v_a_2386_);
lean_dec_ref(v___x_2362_);
lean_del_object(v___x_2355_);
lean_dec_ref(v_e_2339_);
lean_dec_ref(v_c_2338_);
lean_dec(v_v_2336_);
lean_dec(v_u_2335_);
v_a_2432_ = lean_ctor_get(v___x_2387_, 0);
v_isSharedCheck_2439_ = !lean_is_exclusive(v___x_2387_);
if (v_isSharedCheck_2439_ == 0)
{
v___x_2434_ = v___x_2387_;
v_isShared_2435_ = v_isSharedCheck_2439_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_a_2432_);
lean_dec(v___x_2387_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2439_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2437_; 
if (v_isShared_2435_ == 0)
{
v___x_2437_ = v___x_2434_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2438_; 
v_reuseFailAlloc_2438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2438_, 0, v_a_2432_);
v___x_2437_ = v_reuseFailAlloc_2438_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
return v___x_2437_;
}
}
}
}
else
{
lean_object* v_a_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2447_; 
lean_dec_ref(v___x_2362_);
lean_del_object(v___x_2355_);
lean_dec_ref(v_e_2339_);
lean_dec_ref(v_c_2338_);
lean_dec(v_v_2336_);
lean_dec(v_u_2335_);
v_a_2440_ = lean_ctor_get(v___x_2385_, 0);
v_isSharedCheck_2447_ = !lean_is_exclusive(v___x_2385_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2442_ = v___x_2385_;
v_isShared_2443_ = v_isSharedCheck_2447_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_a_2440_);
lean_dec(v___x_2385_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2447_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v___x_2445_; 
if (v_isShared_2443_ == 0)
{
v___x_2445_ = v___x_2442_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2446_; 
v_reuseFailAlloc_2446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2446_, 0, v_a_2440_);
v___x_2445_ = v_reuseFailAlloc_2446_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
return v___x_2445_;
}
}
}
}
}
v___jp_2363_:
{
uint8_t v___x_2375_; 
v___x_2375_ = l_Lean_Meta_Grind_Order_instDecidableLEWeight(v_k_2337_, v___x_2362_);
if (v___x_2375_ == 0)
{
lean_object* v___x_2376_; lean_object* v___x_2378_; 
lean_dec_ref(v___x_2362_);
lean_dec_ref(v_e_2339_);
lean_dec_ref(v_c_2338_);
lean_dec(v_v_2336_);
lean_dec(v_u_2335_);
v___x_2376_ = lean_box(0);
if (v_isShared_2356_ == 0)
{
lean_ctor_set(v___x_2355_, 0, v___x_2376_);
v___x_2378_ = v___x_2355_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v___x_2376_);
v___x_2378_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
return v___x_2378_;
}
}
else
{
lean_object* v___x_2380_; lean_object* v___x_2381_; 
lean_del_object(v___x_2355_);
v___x_2380_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2380_, 0, v_c_2338_);
lean_ctor_set(v___x_2380_, 1, v_e_2339_);
lean_ctor_set(v___x_2380_, 2, v_u_2335_);
lean_ctor_set(v___x_2380_, 3, v_v_2336_);
lean_ctor_set(v___x_2380_, 4, v___x_2362_);
v___x_2381_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2380_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_);
return v___x_2381_;
}
}
}
else
{
lean_object* v___x_2448_; lean_object* v___x_2450_; 
lean_dec_ref(v_e_2339_);
lean_dec_ref(v_c_2338_);
lean_dec(v_v_2336_);
lean_dec(v_u_2335_);
v___x_2448_ = lean_box(0);
if (v_isShared_2356_ == 0)
{
lean_ctor_set(v___x_2355_, 0, v___x_2448_);
v___x_2450_ = v___x_2355_;
goto v_reusejp_2449_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v___x_2448_);
v___x_2450_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2449_;
}
v_reusejp_2449_:
{
return v___x_2450_;
}
}
}
}
else
{
lean_object* v_a_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2460_; 
lean_dec_ref(v_e_2339_);
lean_dec_ref(v_c_2338_);
lean_dec(v_v_2336_);
lean_dec(v_u_2335_);
v_a_2453_ = lean_ctor_get(v___x_2352_, 0);
v_isSharedCheck_2460_ = !lean_is_exclusive(v___x_2352_);
if (v_isSharedCheck_2460_ == 0)
{
v___x_2455_ = v___x_2352_;
v_isShared_2456_ = v_isSharedCheck_2460_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_a_2453_);
lean_dec(v___x_2352_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2460_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2458_; 
if (v_isShared_2456_ == 0)
{
v___x_2458_ = v___x_2455_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v_a_2453_);
v___x_2458_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
return v___x_2458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___boxed(lean_object** _args){
lean_object* v_u_2461_ = _args[0];
lean_object* v_v_2462_ = _args[1];
lean_object* v_k_2463_ = _args[2];
lean_object* v_c_2464_ = _args[3];
lean_object* v_e_2465_ = _args[4];
lean_object* v_a_2466_ = _args[5];
lean_object* v_a_2467_ = _args[6];
lean_object* v_a_2468_ = _args[7];
lean_object* v_a_2469_ = _args[8];
lean_object* v_a_2470_ = _args[9];
lean_object* v_a_2471_ = _args[10];
lean_object* v_a_2472_ = _args[11];
lean_object* v_a_2473_ = _args[12];
lean_object* v_a_2474_ = _args[13];
lean_object* v_a_2475_ = _args[14];
lean_object* v_a_2476_ = _args[15];
lean_object* v_a_2477_ = _args[16];
_start:
{
lean_object* v_res_2478_; 
v_res_2478_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_2461_, v_v_2462_, v_k_2463_, v_c_2464_, v_e_2465_, v_a_2466_, v_a_2467_, v_a_2468_, v_a_2469_, v_a_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_);
lean_dec(v_a_2476_);
lean_dec_ref(v_a_2475_);
lean_dec(v_a_2474_);
lean_dec_ref(v_a_2473_);
lean_dec(v_a_2472_);
lean_dec_ref(v_a_2471_);
lean_dec(v_a_2470_);
lean_dec_ref(v_a_2469_);
lean_dec(v_a_2468_);
lean_dec(v_a_2467_);
lean_dec(v_a_2466_);
lean_dec_ref(v_k_2463_);
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(lean_object* v_e_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_){
_start:
{
lean_object* v___x_2487_; 
v___x_2487_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2480_, v_a_2484_);
if (lean_ptr_tag(v___x_2487_) == 0)
{
lean_object* v_a_2488_; lean_object* v_termMapInv_2489_; lean_object* v___x_2490_; 
v_a_2488_ = lean_ctor_get(v___x_2487_, 0);
lean_inc(v_a_2488_);
lean_dec_ref_known(v___x_2487_, 1);
v_termMapInv_2489_ = lean_ctor_get(v_a_2488_, 4);
lean_inc_ref(v_termMapInv_2489_);
lean_dec(v_a_2488_);
v___x_2490_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2489_, v_e_2479_);
lean_dec_ref(v_termMapInv_2489_);
if (lean_obj_tag(v___x_2490_) == 1)
{
lean_object* v_val_2491_; lean_object* v_fst_2492_; lean_object* v___x_2493_; 
lean_dec_ref(v_e_2479_);
v_val_2491_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_val_2491_);
lean_dec_ref_known(v___x_2490_, 1);
v_fst_2492_ = lean_ctor_get(v_val_2491_, 0);
lean_inc(v_fst_2492_);
lean_dec(v_val_2491_);
v___x_2493_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_2492_, v_a_2480_);
if (lean_ptr_tag(v___x_2493_) == 0)
{
lean_object* v_a_2494_; uint8_t v___x_2495_; 
v_a_2494_ = lean_ctor_get(v___x_2493_, 0);
v___x_2495_ = lean_unbox(v_a_2494_);
if (v___x_2495_ == 0)
{
lean_dec(v_fst_2492_);
return v___x_2493_;
}
else
{
lean_object* v___x_2496_; 
lean_dec_ref_known(v___x_2493_, 1);
v___x_2496_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_fst_2492_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_);
return v___x_2496_;
}
}
else
{
lean_dec(v_fst_2492_);
return v___x_2493_;
}
}
else
{
lean_object* v___x_2497_; 
lean_dec(v___x_2490_);
v___x_2497_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2479_, v_a_2480_);
if (lean_ptr_tag(v___x_2497_) == 0)
{
lean_object* v_a_2498_; uint8_t v___x_2499_; 
v_a_2498_ = lean_ctor_get(v___x_2497_, 0);
v___x_2499_ = lean_unbox(v_a_2498_);
if (v___x_2499_ == 0)
{
lean_dec_ref(v_e_2479_);
return v___x_2497_;
}
else
{
lean_object* v___x_2500_; 
lean_dec_ref_known(v___x_2497_, 1);
v___x_2500_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_);
return v___x_2500_;
}
}
else
{
lean_dec_ref(v_e_2479_);
return v___x_2497_;
}
}
}
else
{
lean_object* v_a_2501_; lean_object* v___x_2503_; uint8_t v_isShared_2504_; uint8_t v_isSharedCheck_2508_; 
lean_dec_ref(v_e_2479_);
v_a_2501_ = lean_ctor_get(v___x_2487_, 0);
v_isSharedCheck_2508_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2508_ == 0)
{
v___x_2503_ = v___x_2487_;
v_isShared_2504_ = v_isSharedCheck_2508_;
goto v_resetjp_2502_;
}
else
{
lean_inc(v_a_2501_);
lean_dec(v___x_2487_);
v___x_2503_ = lean_box(0);
v_isShared_2504_ = v_isSharedCheck_2508_;
goto v_resetjp_2502_;
}
v_resetjp_2502_:
{
lean_object* v___x_2506_; 
if (v_isShared_2504_ == 0)
{
v___x_2506_ = v___x_2503_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v_a_2501_);
v___x_2506_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
return v___x_2506_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg___boxed(lean_object* v_e_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2509_, v_a_2510_, v_a_2511_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
lean_dec(v_a_2515_);
lean_dec_ref(v_a_2514_);
lean_dec(v_a_2513_);
lean_dec_ref(v_a_2512_);
lean_dec_ref(v_a_2511_);
lean_dec(v_a_2510_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(lean_object* v_e_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_){
_start:
{
lean_object* v___x_2531_; 
v___x_2531_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2518_, v_a_2520_, v_a_2524_, v_a_2526_, v_a_2527_, v_a_2528_, v_a_2529_);
return v___x_2531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___boxed(lean_object* v_e_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_){
_start:
{
lean_object* v_res_2545_; 
v_res_2545_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(v_e_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_);
lean_dec(v_a_2543_);
lean_dec_ref(v_a_2542_);
lean_dec(v_a_2541_);
lean_dec_ref(v_a_2540_);
lean_dec(v_a_2539_);
lean_dec_ref(v_a_2538_);
lean_dec(v_a_2537_);
lean_dec_ref(v_a_2536_);
lean_dec(v_a_2535_);
lean_dec(v_a_2534_);
lean_dec(v_a_2533_);
return v_res_2545_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2(void){
_start:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
v___x_2552_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2553_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_2554_ = l_Lean_Name_append(v___x_2553_, v___x_2552_);
return v___x_2554_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4(void){
_start:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2556_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__3));
v___x_2557_ = l_Lean_stringToMessageData(v___x_2556_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(lean_object* v_u_2558_, lean_object* v_v_2559_, lean_object* v_k_2560_, lean_object* v_c_2561_, lean_object* v_e_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_){
_start:
{
lean_object* v___x_2575_; 
lean_inc_ref(v_e_2562_);
v___x_2575_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2562_, v_a_2564_, v_a_2568_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_);
if (lean_ptr_tag(v___x_2575_) == 0)
{
lean_object* v_a_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2677_; 
v_a_2576_ = lean_ctor_get(v___x_2575_, 0);
v_isSharedCheck_2677_ = !lean_is_exclusive(v___x_2575_);
if (v_isSharedCheck_2677_ == 0)
{
v___x_2578_ = v___x_2575_;
v_isShared_2579_ = v_isSharedCheck_2677_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_a_2576_);
lean_dec(v___x_2575_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2677_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
uint8_t v___x_2580_; 
v___x_2580_ = lean_unbox(v_a_2576_);
lean_dec(v_a_2576_);
if (v___x_2580_ == 0)
{
lean_object* v_toCold_2581_; lean_object* v_options_2582_; lean_object* v_inheritedTraceOptions_2583_; uint8_t v_hasTrace_2584_; lean_object* v___x_2585_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; 
v_toCold_2581_ = lean_ctor_get(v_a_2572_, 0);
v_options_2582_ = lean_ctor_get(v_toCold_2581_, 2);
v_inheritedTraceOptions_2583_ = lean_ctor_get(v_toCold_2581_, 11);
v_hasTrace_2584_ = lean_ctor_get_uint8(v_options_2582_, sizeof(void*)*1);
v___x_2585_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_2561_);
if (v_hasTrace_2584_ == 0)
{
v___y_2587_ = v_a_2563_;
v___y_2588_ = v_a_2564_;
v___y_2589_ = v_a_2565_;
v___y_2590_ = v_a_2566_;
v___y_2591_ = v_a_2567_;
v___y_2592_ = v_a_2568_;
v___y_2593_ = v_a_2569_;
v___y_2594_ = v_a_2570_;
v___y_2595_ = v_a_2571_;
v___y_2596_ = v_a_2572_;
v___y_2597_ = v_a_2573_;
goto v___jp_2586_;
}
else
{
lean_object* v___x_2606_; lean_object* v___x_2607_; uint8_t v___x_2608_; 
v___x_2606_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2607_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2);
v___x_2608_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2583_, v_options_2582_, v___x_2607_);
if (v___x_2608_ == 0)
{
v___y_2587_ = v_a_2563_;
v___y_2588_ = v_a_2564_;
v___y_2589_ = v_a_2565_;
v___y_2590_ = v_a_2566_;
v___y_2591_ = v_a_2567_;
v___y_2592_ = v_a_2568_;
v___y_2593_ = v_a_2569_;
v___y_2594_ = v_a_2570_;
v___y_2595_ = v_a_2571_;
v___y_2596_ = v_a_2572_;
v___y_2597_ = v_a_2573_;
goto v___jp_2586_;
}
else
{
lean_object* v___x_2609_; 
v___x_2609_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2558_, v_a_2563_, v_a_2564_, v_a_2572_);
if (lean_ptr_tag(v___x_2609_) == 0)
{
lean_object* v_a_2610_; lean_object* v___x_2611_; 
v_a_2610_ = lean_ctor_get(v___x_2609_, 0);
lean_inc(v_a_2610_);
lean_dec_ref_known(v___x_2609_, 1);
v___x_2611_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2559_, v_a_2563_, v_a_2564_, v_a_2572_);
if (lean_ptr_tag(v___x_2611_) == 0)
{
lean_object* v_a_2612_; lean_object* v___x_2613_; 
v_a_2612_ = lean_ctor_get(v___x_2611_, 0);
lean_inc(v_a_2612_);
lean_dec_ref_known(v___x_2611_, 1);
v___x_2613_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_2561_, v_a_2563_, v_a_2564_, v_a_2572_);
if (lean_ptr_tag(v___x_2613_) == 0)
{
lean_object* v_a_2614_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v_k_2625_; uint8_t v_strict_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___y_2634_; 
v_a_2614_ = lean_ctor_get(v___x_2613_, 0);
lean_inc(v_a_2614_);
lean_dec_ref_known(v___x_2613_, 1);
v_k_2625_ = lean_ctor_get(v_k_2560_, 0);
v_strict_2626_ = lean_ctor_get_uint8(v_k_2560_, sizeof(void*)*1);
v___x_2627_ = l_Lean_MessageData_ofExpr(v_a_2610_);
v___x_2628_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2629_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2627_);
lean_ctor_set(v___x_2629_, 1, v___x_2628_);
v___x_2630_ = l_Lean_MessageData_ofExpr(v_a_2612_);
v___x_2631_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2629_);
lean_ctor_set(v___x_2631_, 1, v___x_2630_);
v___x_2632_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2631_);
lean_ctor_set(v___x_2632_, 1, v___x_2628_);
if (v_strict_2626_ == 0)
{
lean_object* v___x_2645_; 
v___x_2645_ = l_Int_repr(v_k_2625_);
v___y_2634_ = v___x_2645_;
goto v___jp_2633_;
}
else
{
lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; 
v___x_2646_ = l_Int_repr(v_k_2625_);
v___x_2647_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2648_ = lean_string_append(v___x_2646_, v___x_2647_);
v___y_2634_ = v___x_2648_;
goto v___jp_2633_;
}
v___jp_2615_:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v___x_2618_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2618_, 0, v___y_2617_);
v___x_2619_ = l_Lean_MessageData_ofFormat(v___x_2618_);
v___x_2620_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2620_, 0, v___y_2616_);
lean_ctor_set(v___x_2620_, 1, v___x_2619_);
v___x_2621_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4);
v___x_2622_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2620_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
v___x_2623_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2623_, 0, v___x_2622_);
lean_ctor_set(v___x_2623_, 1, v_a_2614_);
v___x_2624_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_2606_, v___x_2623_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_);
if (lean_ptr_tag(v___x_2624_) == 0)
{
lean_dec_ref_known(v___x_2624_, 1);
v___y_2587_ = v_a_2563_;
v___y_2588_ = v_a_2564_;
v___y_2589_ = v_a_2565_;
v___y_2590_ = v_a_2566_;
v___y_2591_ = v_a_2567_;
v___y_2592_ = v_a_2568_;
v___y_2593_ = v_a_2569_;
v___y_2594_ = v_a_2570_;
v___y_2595_ = v_a_2571_;
v___y_2596_ = v_a_2572_;
v___y_2597_ = v_a_2573_;
goto v___jp_2586_;
}
else
{
lean_dec_ref(v___x_2585_);
lean_del_object(v___x_2578_);
lean_dec_ref(v_e_2562_);
lean_dec_ref(v_c_2561_);
lean_dec(v_v_2559_);
lean_dec(v_u_2558_);
return v___x_2624_;
}
}
v___jp_2633_:
{
lean_object* v_k_2635_; uint8_t v_strict_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; 
v_k_2635_ = lean_ctor_get(v___x_2585_, 0);
v_strict_2636_ = lean_ctor_get_uint8(v___x_2585_, sizeof(void*)*1);
v___x_2637_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2637_, 0, v___y_2634_);
v___x_2638_ = l_Lean_MessageData_ofFormat(v___x_2637_);
v___x_2639_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2632_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
v___x_2640_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2639_);
lean_ctor_set(v___x_2640_, 1, v___x_2628_);
if (v_strict_2636_ == 0)
{
lean_object* v___x_2641_; 
v___x_2641_ = l_Int_repr(v_k_2635_);
v___y_2616_ = v___x_2640_;
v___y_2617_ = v___x_2641_;
goto v___jp_2615_;
}
else
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2642_ = l_Int_repr(v_k_2635_);
v___x_2643_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2644_ = lean_string_append(v___x_2642_, v___x_2643_);
v___y_2616_ = v___x_2640_;
v___y_2617_ = v___x_2644_;
goto v___jp_2615_;
}
}
}
else
{
lean_object* v_a_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2656_; 
lean_dec(v_a_2612_);
lean_dec(v_a_2610_);
lean_dec_ref(v___x_2585_);
lean_del_object(v___x_2578_);
lean_dec_ref(v_e_2562_);
lean_dec_ref(v_c_2561_);
lean_dec(v_v_2559_);
lean_dec(v_u_2558_);
v_a_2649_ = lean_ctor_get(v___x_2613_, 0);
v_isSharedCheck_2656_ = !lean_is_exclusive(v___x_2613_);
if (v_isSharedCheck_2656_ == 0)
{
v___x_2651_ = v___x_2613_;
v_isShared_2652_ = v_isSharedCheck_2656_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_a_2649_);
lean_dec(v___x_2613_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2656_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v___x_2654_; 
if (v_isShared_2652_ == 0)
{
v___x_2654_ = v___x_2651_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v_a_2649_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
return v___x_2654_;
}
}
}
}
else
{
lean_object* v_a_2657_; lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2664_; 
lean_dec(v_a_2610_);
lean_dec_ref(v___x_2585_);
lean_del_object(v___x_2578_);
lean_dec_ref(v_e_2562_);
lean_dec_ref(v_c_2561_);
lean_dec(v_v_2559_);
lean_dec(v_u_2558_);
v_a_2657_ = lean_ctor_get(v___x_2611_, 0);
v_isSharedCheck_2664_ = !lean_is_exclusive(v___x_2611_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2659_ = v___x_2611_;
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
else
{
lean_inc(v_a_2657_);
lean_dec(v___x_2611_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v___x_2662_; 
if (v_isShared_2660_ == 0)
{
v___x_2662_ = v___x_2659_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_a_2657_);
v___x_2662_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
return v___x_2662_;
}
}
}
}
else
{
lean_object* v_a_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2672_; 
lean_dec_ref(v___x_2585_);
lean_del_object(v___x_2578_);
lean_dec_ref(v_e_2562_);
lean_dec_ref(v_c_2561_);
lean_dec(v_v_2559_);
lean_dec(v_u_2558_);
v_a_2665_ = lean_ctor_get(v___x_2609_, 0);
v_isSharedCheck_2672_ = !lean_is_exclusive(v___x_2609_);
if (v_isSharedCheck_2672_ == 0)
{
v___x_2667_ = v___x_2609_;
v_isShared_2668_ = v_isSharedCheck_2672_;
goto v_resetjp_2666_;
}
else
{
lean_inc(v_a_2665_);
lean_dec(v___x_2609_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2672_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v___x_2670_; 
if (v_isShared_2668_ == 0)
{
v___x_2670_ = v___x_2667_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v_a_2665_);
v___x_2670_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2669_;
}
v_reusejp_2669_:
{
return v___x_2670_;
}
}
}
}
}
v___jp_2586_:
{
lean_object* v___x_2598_; uint8_t v___x_2599_; 
lean_inc_ref(v___x_2585_);
v___x_2598_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_2560_, v___x_2585_);
v___x_2599_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_2598_);
lean_dec_ref(v___x_2598_);
if (v___x_2599_ == 0)
{
lean_object* v___x_2600_; lean_object* v___x_2602_; 
lean_dec_ref(v___x_2585_);
lean_dec_ref(v_e_2562_);
lean_dec_ref(v_c_2561_);
lean_dec(v_v_2559_);
lean_dec(v_u_2558_);
v___x_2600_ = lean_box(0);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 0, v___x_2600_);
v___x_2602_ = v___x_2578_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___x_2600_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
else
{
lean_object* v___x_2604_; lean_object* v___x_2605_; 
lean_del_object(v___x_2578_);
v___x_2604_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_2604_, 0, v_c_2561_);
lean_ctor_set(v___x_2604_, 1, v_e_2562_);
lean_ctor_set(v___x_2604_, 2, v_u_2558_);
lean_ctor_set(v___x_2604_, 3, v_v_2559_);
lean_ctor_set(v___x_2604_, 4, v___x_2585_);
v___x_2605_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2604_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_);
return v___x_2605_;
}
}
}
else
{
lean_object* v___x_2673_; lean_object* v___x_2675_; 
lean_dec_ref(v_e_2562_);
lean_dec_ref(v_c_2561_);
lean_dec(v_v_2559_);
lean_dec(v_u_2558_);
v___x_2673_ = lean_box(0);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 0, v___x_2673_);
v___x_2675_ = v___x_2578_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v___x_2673_);
v___x_2675_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
return v___x_2675_;
}
}
}
}
else
{
lean_object* v_a_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2685_; 
lean_dec_ref(v_e_2562_);
lean_dec_ref(v_c_2561_);
lean_dec(v_v_2559_);
lean_dec(v_u_2558_);
v_a_2678_ = lean_ctor_get(v___x_2575_, 0);
v_isSharedCheck_2685_ = !lean_is_exclusive(v___x_2575_);
if (v_isSharedCheck_2685_ == 0)
{
v___x_2680_ = v___x_2575_;
v_isShared_2681_ = v_isSharedCheck_2685_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_a_2678_);
lean_dec(v___x_2575_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2685_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v___x_2683_; 
if (v_isShared_2681_ == 0)
{
v___x_2683_ = v___x_2680_;
goto v_reusejp_2682_;
}
else
{
lean_object* v_reuseFailAlloc_2684_; 
v_reuseFailAlloc_2684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2684_, 0, v_a_2678_);
v___x_2683_ = v_reuseFailAlloc_2684_;
goto v_reusejp_2682_;
}
v_reusejp_2682_:
{
return v___x_2683_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___boxed(lean_object** _args){
lean_object* v_u_2686_ = _args[0];
lean_object* v_v_2687_ = _args[1];
lean_object* v_k_2688_ = _args[2];
lean_object* v_c_2689_ = _args[3];
lean_object* v_e_2690_ = _args[4];
lean_object* v_a_2691_ = _args[5];
lean_object* v_a_2692_ = _args[6];
lean_object* v_a_2693_ = _args[7];
lean_object* v_a_2694_ = _args[8];
lean_object* v_a_2695_ = _args[9];
lean_object* v_a_2696_ = _args[10];
lean_object* v_a_2697_ = _args[11];
lean_object* v_a_2698_ = _args[12];
lean_object* v_a_2699_ = _args[13];
lean_object* v_a_2700_ = _args[14];
lean_object* v_a_2701_ = _args[15];
lean_object* v_a_2702_ = _args[16];
_start:
{
lean_object* v_res_2703_; 
v_res_2703_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_2686_, v_v_2687_, v_k_2688_, v_c_2689_, v_e_2690_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_, v_a_2695_, v_a_2696_, v_a_2697_, v_a_2698_, v_a_2699_, v_a_2700_, v_a_2701_);
lean_dec(v_a_2701_);
lean_dec_ref(v_a_2700_);
lean_dec(v_a_2699_);
lean_dec_ref(v_a_2698_);
lean_dec(v_a_2697_);
lean_dec_ref(v_a_2696_);
lean_dec(v_a_2695_);
lean_dec_ref(v_a_2694_);
lean_dec(v_a_2693_);
lean_dec(v_a_2692_);
lean_dec(v_a_2691_);
lean_dec_ref(v_k_2688_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(lean_object* v_f_2704_, lean_object* v_x_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
lean_object* v_fst_2718_; lean_object* v_snd_2719_; lean_object* v___x_2720_; 
v_fst_2718_ = lean_ctor_get(v_x_2705_, 0);
lean_inc(v_fst_2718_);
v_snd_2719_ = lean_ctor_get(v_x_2705_, 1);
lean_inc(v_snd_2719_);
lean_dec_ref(v_x_2705_);
lean_inc(v___y_2716_);
lean_inc_ref(v___y_2715_);
lean_inc(v___y_2714_);
lean_inc_ref(v___y_2713_);
lean_inc(v___y_2712_);
lean_inc_ref(v___y_2711_);
lean_inc(v___y_2710_);
lean_inc_ref(v___y_2709_);
lean_inc(v___y_2708_);
lean_inc(v___y_2707_);
lean_inc(v___y_2706_);
v___x_2720_ = lean_apply_14(v_f_2704_, v_fst_2718_, v_snd_2719_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, lean_box(0));
return v___x_2720_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed(lean_object* v_f_2721_, lean_object* v_x_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_){
_start:
{
lean_object* v_res_2735_; 
v_res_2735_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(v_f_2721_, v_x_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_);
lean_dec(v___y_2733_);
lean_dec_ref(v___y_2732_);
lean_dec(v___y_2731_);
lean_dec_ref(v___y_2730_);
lean_dec(v___y_2729_);
lean_dec_ref(v___y_2728_);
lean_dec(v___y_2727_);
lean_dec_ref(v___y_2726_);
lean_dec(v___y_2725_);
lean_dec(v___y_2724_);
lean_dec(v___y_2723_);
return v_res_2735_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0(void){
_start:
{
lean_object* v___x_2736_; 
v___x_2736_ = l_instMonadEIO___redArg();
return v___x_2736_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1(void){
_start:
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2737_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0);
v___x_2738_ = l_StateRefT_x27_instMonad___redArg(v___x_2737_);
return v___x_2738_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8(void){
_start:
{
lean_object* v___x_2746_; lean_object* v___f_2747_; 
v___x_2746_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_2747_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2747_, 0, v___x_2746_);
return v___f_2747_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9(void){
_start:
{
lean_object* v___f_2748_; lean_object* v___f_2749_; 
v___f_2748_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8);
v___f_2749_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2749_, 0, v___f_2748_);
lean_closure_set(v___f_2749_, 1, v___f_2748_);
return v___f_2749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(lean_object* v_u_2750_, lean_object* v_v_2751_, lean_object* v_f_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_){
_start:
{
lean_object* v___x_2765_; lean_object* v_toApplicative_2766_; lean_object* v_toFunctor_2767_; lean_object* v_toSeq_2768_; lean_object* v_toSeqLeft_2769_; lean_object* v_toSeqRight_2770_; lean_object* v___f_2771_; lean_object* v___f_2772_; lean_object* v___f_2773_; lean_object* v___f_2774_; lean_object* v___x_2775_; lean_object* v___f_2776_; lean_object* v___f_2777_; lean_object* v___f_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v_toApplicative_2782_; lean_object* v___x_2784_; uint8_t v_isShared_2785_; uint8_t v_isSharedCheck_2843_; 
v___x_2765_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1);
v_toApplicative_2766_ = lean_ctor_get(v___x_2765_, 0);
v_toFunctor_2767_ = lean_ctor_get(v_toApplicative_2766_, 0);
v_toSeq_2768_ = lean_ctor_get(v_toApplicative_2766_, 2);
v_toSeqLeft_2769_ = lean_ctor_get(v_toApplicative_2766_, 3);
v_toSeqRight_2770_ = lean_ctor_get(v_toApplicative_2766_, 4);
v___f_2771_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__2));
v___f_2772_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__3));
lean_inc_ref_n(v_toFunctor_2767_, 2);
v___f_2773_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2773_, 0, v_toFunctor_2767_);
v___f_2774_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2774_, 0, v_toFunctor_2767_);
v___x_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2775_, 0, v___f_2773_);
lean_ctor_set(v___x_2775_, 1, v___f_2774_);
lean_inc(v_toSeqRight_2770_);
v___f_2776_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2776_, 0, v_toSeqRight_2770_);
lean_inc(v_toSeqLeft_2769_);
v___f_2777_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2777_, 0, v_toSeqLeft_2769_);
lean_inc(v_toSeq_2768_);
v___f_2778_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2778_, 0, v_toSeq_2768_);
v___x_2779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2779_, 0, v___x_2775_);
lean_ctor_set(v___x_2779_, 1, v___f_2771_);
lean_ctor_set(v___x_2779_, 2, v___f_2778_);
lean_ctor_set(v___x_2779_, 3, v___f_2777_);
lean_ctor_set(v___x_2779_, 4, v___f_2776_);
v___x_2780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
lean_ctor_set(v___x_2780_, 1, v___f_2772_);
v___x_2781_ = l_StateRefT_x27_instMonad___redArg(v___x_2780_);
v_toApplicative_2782_ = lean_ctor_get(v___x_2781_, 0);
v_isSharedCheck_2843_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2843_ == 0)
{
lean_object* v_unused_2844_; 
v_unused_2844_ = lean_ctor_get(v___x_2781_, 1);
lean_dec(v_unused_2844_);
v___x_2784_ = v___x_2781_;
v_isShared_2785_ = v_isSharedCheck_2843_;
goto v_resetjp_2783_;
}
else
{
lean_inc(v_toApplicative_2782_);
lean_dec(v___x_2781_);
v___x_2784_ = lean_box(0);
v_isShared_2785_ = v_isSharedCheck_2843_;
goto v_resetjp_2783_;
}
v_resetjp_2783_:
{
lean_object* v_toFunctor_2786_; lean_object* v_toSeq_2787_; lean_object* v_toSeqLeft_2788_; lean_object* v_toSeqRight_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2841_; 
v_toFunctor_2786_ = lean_ctor_get(v_toApplicative_2782_, 0);
v_toSeq_2787_ = lean_ctor_get(v_toApplicative_2782_, 2);
v_toSeqLeft_2788_ = lean_ctor_get(v_toApplicative_2782_, 3);
v_toSeqRight_2789_ = lean_ctor_get(v_toApplicative_2782_, 4);
v_isSharedCheck_2841_ = !lean_is_exclusive(v_toApplicative_2782_);
if (v_isSharedCheck_2841_ == 0)
{
lean_object* v_unused_2842_; 
v_unused_2842_ = lean_ctor_get(v_toApplicative_2782_, 1);
lean_dec(v_unused_2842_);
v___x_2791_ = v_toApplicative_2782_;
v_isShared_2792_ = v_isSharedCheck_2841_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_toSeqRight_2789_);
lean_inc(v_toSeqLeft_2788_);
lean_inc(v_toSeq_2787_);
lean_inc(v_toFunctor_2786_);
lean_dec(v_toApplicative_2782_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2841_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v___f_2793_; lean_object* v___f_2794_; lean_object* v___f_2795_; lean_object* v___f_2796_; lean_object* v___f_2797_; lean_object* v___x_2798_; lean_object* v___f_2799_; lean_object* v___f_2800_; lean_object* v___f_2801_; lean_object* v___x_2803_; 
v___f_2793_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2793_, 0, v_f_2752_);
v___f_2794_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__4));
v___f_2795_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__5));
lean_inc_ref(v_toFunctor_2786_);
v___f_2796_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2796_, 0, v_toFunctor_2786_);
v___f_2797_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2797_, 0, v_toFunctor_2786_);
v___x_2798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2798_, 0, v___f_2796_);
lean_ctor_set(v___x_2798_, 1, v___f_2797_);
v___f_2799_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2799_, 0, v_toSeqRight_2789_);
v___f_2800_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2800_, 0, v_toSeqLeft_2788_);
v___f_2801_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2801_, 0, v_toSeq_2787_);
if (v_isShared_2792_ == 0)
{
lean_ctor_set(v___x_2791_, 4, v___f_2799_);
lean_ctor_set(v___x_2791_, 3, v___f_2800_);
lean_ctor_set(v___x_2791_, 2, v___f_2801_);
lean_ctor_set(v___x_2791_, 1, v___f_2794_);
lean_ctor_set(v___x_2791_, 0, v___x_2798_);
v___x_2803_ = v___x_2791_;
goto v_reusejp_2802_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v___x_2798_);
lean_ctor_set(v_reuseFailAlloc_2840_, 1, v___f_2794_);
lean_ctor_set(v_reuseFailAlloc_2840_, 2, v___f_2801_);
lean_ctor_set(v_reuseFailAlloc_2840_, 3, v___f_2800_);
lean_ctor_set(v_reuseFailAlloc_2840_, 4, v___f_2799_);
v___x_2803_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2802_;
}
v_reusejp_2802_:
{
lean_object* v___x_2805_; 
if (v_isShared_2785_ == 0)
{
lean_ctor_set(v___x_2784_, 1, v___f_2795_);
lean_ctor_set(v___x_2784_, 0, v___x_2803_);
v___x_2805_ = v___x_2784_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v___x_2803_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v___f_2795_);
v___x_2805_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2804_;
}
v_reusejp_2804_:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___f_2813_; lean_object* v___x_2814_; 
v___x_2806_ = l_StateRefT_x27_instMonad___redArg(v___x_2805_);
v___x_2807_ = l_ReaderT_instMonad___redArg(v___x_2806_);
v___x_2808_ = l_StateRefT_x27_instMonad___redArg(v___x_2807_);
v___x_2809_ = l_ReaderT_instMonad___redArg(v___x_2808_);
v___x_2810_ = l_ReaderT_instMonad___redArg(v___x_2809_);
v___x_2811_ = l_StateRefT_x27_instMonad___redArg(v___x_2810_);
v___x_2812_ = l_ReaderT_instMonad___redArg(v___x_2811_);
v___f_2813_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__7));
v___x_2814_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2753_, v_a_2754_, v_a_2762_);
if (lean_ptr_tag(v___x_2814_) == 0)
{
lean_object* v_a_2815_; lean_object* v___x_2817_; uint8_t v_isShared_2818_; uint8_t v_isSharedCheck_2830_; 
v_a_2815_ = lean_ctor_get(v___x_2814_, 0);
v_isSharedCheck_2830_ = !lean_is_exclusive(v___x_2814_);
if (v_isSharedCheck_2830_ == 0)
{
v___x_2817_ = v___x_2814_;
v_isShared_2818_ = v_isSharedCheck_2830_;
goto v_resetjp_2816_;
}
else
{
lean_inc(v_a_2815_);
lean_dec(v___x_2814_);
v___x_2817_ = lean_box(0);
v_isShared_2818_ = v_isSharedCheck_2830_;
goto v_resetjp_2816_;
}
v_resetjp_2816_:
{
lean_object* v___f_2819_; lean_object* v_cnstrsOf_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; 
v___f_2819_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9);
v_cnstrsOf_2820_ = lean_ctor_get(v_a_2815_, 4);
lean_inc_ref(v_cnstrsOf_2820_);
lean_dec(v_a_2815_);
v___x_2821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2821_, 0, v_u_2750_);
lean_ctor_set(v___x_2821_, 1, v_v_2751_);
v___x_2822_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2819_, v___f_2813_, v_cnstrsOf_2820_, v___x_2821_);
lean_dec_ref(v_cnstrsOf_2820_);
if (lean_obj_tag(v___x_2822_) == 1)
{
lean_object* v_val_2823_; lean_object* v___x_1226__overap_2824_; lean_object* v___x_2825_; 
lean_del_object(v___x_2817_);
v_val_2823_ = lean_ctor_get(v___x_2822_, 0);
lean_inc(v_val_2823_);
lean_dec_ref_known(v___x_2822_, 1);
v___x_1226__overap_2824_ = l_List_forM___redArg(v___x_2812_, v_val_2823_, v___f_2793_);
lean_inc(v_a_2763_);
lean_inc_ref(v_a_2762_);
lean_inc(v_a_2761_);
lean_inc_ref(v_a_2760_);
lean_inc(v_a_2759_);
lean_inc_ref(v_a_2758_);
lean_inc(v_a_2757_);
lean_inc_ref(v_a_2756_);
lean_inc(v_a_2755_);
lean_inc(v_a_2754_);
lean_inc(v_a_2753_);
v___x_2825_ = lean_apply_12(v___x_1226__overap_2824_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_, v_a_2757_, v_a_2758_, v_a_2759_, v_a_2760_, v_a_2761_, v_a_2762_, v_a_2763_, lean_box(0));
return v___x_2825_;
}
else
{
lean_object* v___x_2826_; lean_object* v___x_2828_; 
lean_dec(v___x_2822_);
lean_dec_ref(v___x_2812_);
lean_dec_ref(v___f_2793_);
v___x_2826_ = lean_box(0);
if (v_isShared_2818_ == 0)
{
lean_ctor_set(v___x_2817_, 0, v___x_2826_);
v___x_2828_ = v___x_2817_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2826_);
v___x_2828_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
return v___x_2828_;
}
}
}
}
else
{
lean_object* v_a_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2838_; 
lean_dec_ref(v___x_2812_);
lean_dec_ref(v___f_2793_);
lean_dec(v_v_2751_);
lean_dec(v_u_2750_);
v_a_2831_ = lean_ctor_get(v___x_2814_, 0);
v_isSharedCheck_2838_ = !lean_is_exclusive(v___x_2814_);
if (v_isSharedCheck_2838_ == 0)
{
v___x_2833_ = v___x_2814_;
v_isShared_2834_ = v_isSharedCheck_2838_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_a_2831_);
lean_dec(v___x_2814_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2838_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v___x_2836_; 
if (v_isShared_2834_ == 0)
{
v___x_2836_ = v___x_2833_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v_a_2831_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___boxed(lean_object* v_u_2845_, lean_object* v_v_2846_, lean_object* v_f_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_, lean_object* v_a_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_){
_start:
{
lean_object* v_res_2860_; 
v_res_2860_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(v_u_2845_, v_v_2846_, v_f_2847_, v_a_2848_, v_a_2849_, v_a_2850_, v_a_2851_, v_a_2852_, v_a_2853_, v_a_2854_, v_a_2855_, v_a_2856_, v_a_2857_, v_a_2858_);
lean_dec(v_a_2858_);
lean_dec_ref(v_a_2857_);
lean_dec(v_a_2856_);
lean_dec_ref(v_a_2855_);
lean_dec(v_a_2854_);
lean_dec_ref(v_a_2853_);
lean_dec(v_a_2852_);
lean_dec_ref(v_a_2851_);
lean_dec(v_a_2850_);
lean_dec(v_a_2849_);
lean_dec(v_a_2848_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(lean_object* v_e_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_){
_start:
{
lean_object* v___x_2865_; 
v___x_2865_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2862_, v_a_2863_);
if (lean_ptr_tag(v___x_2865_) == 0)
{
lean_object* v_a_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2888_; 
v_a_2866_ = lean_ctor_get(v___x_2865_, 0);
v_isSharedCheck_2888_ = !lean_is_exclusive(v___x_2865_);
if (v_isSharedCheck_2888_ == 0)
{
v___x_2868_ = v___x_2865_;
v_isShared_2869_ = v_isSharedCheck_2888_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_a_2866_);
lean_dec(v___x_2865_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2888_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v_termMapInv_2870_; lean_object* v___x_2871_; 
v_termMapInv_2870_ = lean_ctor_get(v_a_2866_, 4);
lean_inc_ref(v_termMapInv_2870_);
lean_dec(v_a_2866_);
v___x_2871_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2870_, v_e_2861_);
lean_dec_ref(v_termMapInv_2870_);
if (lean_obj_tag(v___x_2871_) == 1)
{
lean_object* v_val_2872_; lean_object* v___x_2874_; uint8_t v_isShared_2875_; uint8_t v_isSharedCheck_2883_; 
v_val_2872_ = lean_ctor_get(v___x_2871_, 0);
v_isSharedCheck_2883_ = !lean_is_exclusive(v___x_2871_);
if (v_isSharedCheck_2883_ == 0)
{
v___x_2874_ = v___x_2871_;
v_isShared_2875_ = v_isSharedCheck_2883_;
goto v_resetjp_2873_;
}
else
{
lean_inc(v_val_2872_);
lean_dec(v___x_2871_);
v___x_2874_ = lean_box(0);
v_isShared_2875_ = v_isSharedCheck_2883_;
goto v_resetjp_2873_;
}
v_resetjp_2873_:
{
lean_object* v_fst_2876_; lean_object* v___x_2878_; 
v_fst_2876_ = lean_ctor_get(v_val_2872_, 0);
lean_inc(v_fst_2876_);
lean_dec(v_val_2872_);
if (v_isShared_2875_ == 0)
{
lean_ctor_set(v___x_2874_, 0, v_fst_2876_);
v___x_2878_ = v___x_2874_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_fst_2876_);
v___x_2878_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v___x_2880_; 
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___x_2878_);
v___x_2880_ = v___x_2868_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2878_);
v___x_2880_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
return v___x_2880_;
}
}
}
}
else
{
lean_object* v___x_2884_; lean_object* v___x_2886_; 
lean_dec(v___x_2871_);
v___x_2884_ = lean_box(0);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___x_2884_);
v___x_2886_ = v___x_2868_;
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
lean_object* v_a_2889_; lean_object* v___x_2891_; uint8_t v_isShared_2892_; uint8_t v_isSharedCheck_2896_; 
v_a_2889_ = lean_ctor_get(v___x_2865_, 0);
v_isSharedCheck_2896_ = !lean_is_exclusive(v___x_2865_);
if (v_isSharedCheck_2896_ == 0)
{
v___x_2891_ = v___x_2865_;
v_isShared_2892_ = v_isSharedCheck_2896_;
goto v_resetjp_2890_;
}
else
{
lean_inc(v_a_2889_);
lean_dec(v___x_2865_);
v___x_2891_ = lean_box(0);
v_isShared_2892_ = v_isSharedCheck_2896_;
goto v_resetjp_2890_;
}
v_resetjp_2890_:
{
lean_object* v___x_2894_; 
if (v_isShared_2892_ == 0)
{
v___x_2894_ = v___x_2891_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v_a_2889_);
v___x_2894_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
return v___x_2894_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg___boxed(lean_object* v_e_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2897_, v_a_2898_, v_a_2899_);
lean_dec_ref(v_a_2899_);
lean_dec(v_a_2898_);
lean_dec_ref(v_e_2897_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(lean_object* v_e_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_){
_start:
{
lean_object* v___x_2914_; 
v___x_2914_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2902_, v_a_2903_, v_a_2911_);
return v___x_2914_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___boxed(lean_object* v_e_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_){
_start:
{
lean_object* v_res_2927_; 
v_res_2927_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(v_e_2915_, v_a_2916_, v_a_2917_, v_a_2918_, v_a_2919_, v_a_2920_, v_a_2921_, v_a_2922_, v_a_2923_, v_a_2924_, v_a_2925_);
lean_dec(v_a_2925_);
lean_dec_ref(v_a_2924_);
lean_dec(v_a_2923_);
lean_dec_ref(v_a_2922_);
lean_dec(v_a_2921_);
lean_dec_ref(v_a_2920_);
lean_dec(v_a_2919_);
lean_dec_ref(v_a_2918_);
lean_dec(v_a_2917_);
lean_dec(v_a_2916_);
lean_dec_ref(v_e_2915_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(lean_object* v_u_2928_, lean_object* v_v_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_, lean_object* v_a_2937_, lean_object* v_a_2938_, lean_object* v_a_2939_, lean_object* v_a_2940_){
_start:
{
lean_object* v___x_2945_; 
v___x_2945_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2928_, v_a_2930_, v_a_2931_, v_a_2939_);
if (lean_ptr_tag(v___x_2945_) == 0)
{
lean_object* v_a_2946_; lean_object* v___x_2947_; 
v_a_2946_ = lean_ctor_get(v___x_2945_, 0);
lean_inc(v_a_2946_);
lean_dec_ref_known(v___x_2945_, 1);
v___x_2947_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2929_, v_a_2930_, v_a_2931_, v_a_2939_);
if (lean_ptr_tag(v___x_2947_) == 0)
{
lean_object* v_a_2948_; lean_object* v___x_3031_; 
v_a_2948_ = lean_ctor_get(v___x_2947_, 0);
lean_inc(v_a_2948_);
lean_dec_ref_known(v___x_2947_, 1);
v___x_3031_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_2946_, v_a_2931_);
if (lean_ptr_tag(v___x_3031_) == 0)
{
lean_object* v_a_3032_; uint8_t v___x_3033_; 
v_a_3032_ = lean_ctor_get(v___x_3031_, 0);
lean_inc(v_a_3032_);
lean_dec_ref_known(v___x_3031_, 1);
v___x_3033_ = lean_unbox(v_a_3032_);
lean_dec(v_a_3032_);
if (v___x_3033_ == 0)
{
goto v___jp_2949_;
}
else
{
lean_object* v___x_3034_; 
v___x_3034_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_2948_, v_a_2931_);
if (lean_ptr_tag(v___x_3034_) == 0)
{
lean_object* v_a_3035_; uint8_t v___x_3036_; 
v_a_3035_ = lean_ctor_get(v___x_3034_, 0);
lean_inc(v_a_3035_);
lean_dec_ref_known(v___x_3034_, 1);
v___x_3036_ = lean_unbox(v_a_3035_);
lean_dec(v_a_3035_);
if (v___x_3036_ == 0)
{
goto v___jp_2949_;
}
else
{
lean_object* v___x_3037_; 
v___x_3037_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_2946_, v_a_2948_, v_a_2931_);
lean_dec(v_a_2948_);
lean_dec(v_a_2946_);
if (lean_ptr_tag(v___x_3037_) == 0)
{
lean_object* v_a_3038_; lean_object* v___x_3040_; uint8_t v_isShared_3041_; uint8_t v_isSharedCheck_3049_; 
v_a_3038_ = lean_ctor_get(v___x_3037_, 0);
v_isSharedCheck_3049_ = !lean_is_exclusive(v___x_3037_);
if (v_isSharedCheck_3049_ == 0)
{
v___x_3040_ = v___x_3037_;
v_isShared_3041_ = v_isSharedCheck_3049_;
goto v_resetjp_3039_;
}
else
{
lean_inc(v_a_3038_);
lean_dec(v___x_3037_);
v___x_3040_ = lean_box(0);
v_isShared_3041_ = v_isSharedCheck_3049_;
goto v_resetjp_3039_;
}
v_resetjp_3039_:
{
uint8_t v___x_3042_; 
v___x_3042_ = lean_unbox(v_a_3038_);
lean_dec(v_a_3038_);
if (v___x_3042_ == 0)
{
lean_object* v___x_3043_; lean_object* v___x_3044_; 
lean_del_object(v___x_3040_);
v___x_3043_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3043_, 0, v_u_2928_);
lean_ctor_set(v___x_3043_, 1, v_v_2929_);
v___x_3044_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_3043_, v_a_2930_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_);
return v___x_3044_;
}
else
{
lean_object* v___x_3045_; lean_object* v___x_3047_; 
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v___x_3045_ = lean_box(0);
if (v_isShared_3041_ == 0)
{
lean_ctor_set(v___x_3040_, 0, v___x_3045_);
v___x_3047_ = v___x_3040_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v___x_3045_);
v___x_3047_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
return v___x_3047_;
}
}
}
}
else
{
lean_object* v_a_3050_; lean_object* v___x_3052_; uint8_t v_isShared_3053_; uint8_t v_isSharedCheck_3057_; 
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_3050_ = lean_ctor_get(v___x_3037_, 0);
v_isSharedCheck_3057_ = !lean_is_exclusive(v___x_3037_);
if (v_isSharedCheck_3057_ == 0)
{
v___x_3052_ = v___x_3037_;
v_isShared_3053_ = v_isSharedCheck_3057_;
goto v_resetjp_3051_;
}
else
{
lean_inc(v_a_3050_);
lean_dec(v___x_3037_);
v___x_3052_ = lean_box(0);
v_isShared_3053_ = v_isSharedCheck_3057_;
goto v_resetjp_3051_;
}
v_resetjp_3051_:
{
lean_object* v___x_3055_; 
if (v_isShared_3053_ == 0)
{
v___x_3055_ = v___x_3052_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3056_; 
v_reuseFailAlloc_3056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3056_, 0, v_a_3050_);
v___x_3055_ = v_reuseFailAlloc_3056_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
return v___x_3055_;
}
}
}
}
}
else
{
lean_object* v_a_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3065_; 
lean_dec(v_a_2948_);
lean_dec(v_a_2946_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_3058_ = lean_ctor_get(v___x_3034_, 0);
v_isSharedCheck_3065_ = !lean_is_exclusive(v___x_3034_);
if (v_isSharedCheck_3065_ == 0)
{
v___x_3060_ = v___x_3034_;
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_a_3058_);
lean_dec(v___x_3034_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v___x_3063_; 
if (v_isShared_3061_ == 0)
{
v___x_3063_ = v___x_3060_;
goto v_reusejp_3062_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v_a_3058_);
v___x_3063_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3062_;
}
v_reusejp_3062_:
{
return v___x_3063_;
}
}
}
}
}
else
{
lean_object* v_a_3066_; lean_object* v___x_3068_; uint8_t v_isShared_3069_; uint8_t v_isSharedCheck_3073_; 
lean_dec(v_a_2948_);
lean_dec(v_a_2946_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_3066_ = lean_ctor_get(v___x_3031_, 0);
v_isSharedCheck_3073_ = !lean_is_exclusive(v___x_3031_);
if (v_isSharedCheck_3073_ == 0)
{
v___x_3068_ = v___x_3031_;
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
else
{
lean_inc(v_a_3066_);
lean_dec(v___x_3031_);
v___x_3068_ = lean_box(0);
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
v_resetjp_3067_:
{
lean_object* v___x_3071_; 
if (v_isShared_3069_ == 0)
{
v___x_3071_ = v___x_3068_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_a_3066_);
v___x_3071_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
return v___x_3071_;
}
}
}
v___jp_2949_:
{
lean_object* v___x_2950_; 
v___x_2950_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_a_2946_, v_a_2931_, v_a_2939_);
lean_dec(v_a_2946_);
if (lean_ptr_tag(v___x_2950_) == 0)
{
lean_object* v_a_2951_; lean_object* v___x_2953_; uint8_t v_isShared_2954_; uint8_t v_isSharedCheck_3022_; 
v_a_2951_ = lean_ctor_get(v___x_2950_, 0);
v_isSharedCheck_3022_ = !lean_is_exclusive(v___x_2950_);
if (v_isSharedCheck_3022_ == 0)
{
v___x_2953_ = v___x_2950_;
v_isShared_2954_ = v_isSharedCheck_3022_;
goto v_resetjp_2952_;
}
else
{
lean_inc(v_a_2951_);
lean_dec(v___x_2950_);
v___x_2953_ = lean_box(0);
v_isShared_2954_ = v_isSharedCheck_3022_;
goto v_resetjp_2952_;
}
v_resetjp_2952_:
{
if (lean_obj_tag(v_a_2951_) == 1)
{
lean_object* v_val_2955_; lean_object* v___x_2956_; 
lean_del_object(v___x_2953_);
v_val_2955_ = lean_ctor_get(v_a_2951_, 0);
lean_inc(v_val_2955_);
lean_dec_ref_known(v_a_2951_, 1);
v___x_2956_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_a_2948_, v_a_2931_, v_a_2939_);
lean_dec(v_a_2948_);
if (lean_ptr_tag(v___x_2956_) == 0)
{
lean_object* v_a_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_3009_; 
v_a_2957_ = lean_ctor_get(v___x_2956_, 0);
v_isSharedCheck_3009_ = !lean_is_exclusive(v___x_2956_);
if (v_isSharedCheck_3009_ == 0)
{
v___x_2959_ = v___x_2956_;
v_isShared_2960_ = v_isSharedCheck_3009_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_a_2957_);
lean_dec(v___x_2956_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_3009_;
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
v___x_2962_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2955_, v_a_2931_);
if (lean_ptr_tag(v___x_2962_) == 0)
{
lean_object* v_a_2963_; uint8_t v___x_2964_; 
v_a_2963_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_a_2963_);
lean_dec_ref_known(v___x_2962_, 1);
v___x_2964_ = lean_unbox(v_a_2963_);
lean_dec(v_a_2963_);
if (v___x_2964_ == 0)
{
lean_dec(v_val_2961_);
lean_dec(v_val_2955_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
goto v___jp_2942_;
}
else
{
lean_object* v___x_2965_; 
v___x_2965_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2961_, v_a_2931_);
if (lean_ptr_tag(v___x_2965_) == 0)
{
lean_object* v_a_2966_; uint8_t v___x_2967_; 
v_a_2966_ = lean_ctor_get(v___x_2965_, 0);
lean_inc(v_a_2966_);
lean_dec_ref_known(v___x_2965_, 1);
v___x_2967_ = lean_unbox(v_a_2966_);
lean_dec(v_a_2966_);
if (v___x_2967_ == 0)
{
lean_dec(v_val_2961_);
lean_dec(v_val_2955_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
goto v___jp_2942_;
}
else
{
lean_object* v___x_2968_; 
v___x_2968_ = l_Lean_Meta_Grind_isEqv___redArg(v_val_2955_, v_val_2961_, v_a_2931_);
lean_dec(v_val_2961_);
lean_dec(v_val_2955_);
if (lean_ptr_tag(v___x_2968_) == 0)
{
lean_object* v_a_2969_; lean_object* v___x_2971_; uint8_t v_isShared_2972_; uint8_t v_isSharedCheck_2980_; 
v_a_2969_ = lean_ctor_get(v___x_2968_, 0);
v_isSharedCheck_2980_ = !lean_is_exclusive(v___x_2968_);
if (v_isSharedCheck_2980_ == 0)
{
v___x_2971_ = v___x_2968_;
v_isShared_2972_ = v_isSharedCheck_2980_;
goto v_resetjp_2970_;
}
else
{
lean_inc(v_a_2969_);
lean_dec(v___x_2968_);
v___x_2971_ = lean_box(0);
v_isShared_2972_ = v_isSharedCheck_2980_;
goto v_resetjp_2970_;
}
v_resetjp_2970_:
{
uint8_t v___x_2973_; 
v___x_2973_ = lean_unbox(v_a_2969_);
lean_dec(v_a_2969_);
if (v___x_2973_ == 0)
{
lean_object* v___x_2974_; lean_object* v___x_2975_; 
lean_del_object(v___x_2971_);
v___x_2974_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2974_, 0, v_u_2928_);
lean_ctor_set(v___x_2974_, 1, v_v_2929_);
v___x_2975_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2974_, v_a_2930_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_, v_a_2939_, v_a_2940_);
return v___x_2975_;
}
else
{
lean_object* v___x_2976_; lean_object* v___x_2978_; 
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v___x_2976_ = lean_box(0);
if (v_isShared_2972_ == 0)
{
lean_ctor_set(v___x_2971_, 0, v___x_2976_);
v___x_2978_ = v___x_2971_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v___x_2976_);
v___x_2978_ = v_reuseFailAlloc_2979_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
return v___x_2978_;
}
}
}
}
else
{
lean_object* v_a_2981_; lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_2988_; 
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_2981_ = lean_ctor_get(v___x_2968_, 0);
v_isSharedCheck_2988_ = !lean_is_exclusive(v___x_2968_);
if (v_isSharedCheck_2988_ == 0)
{
v___x_2983_ = v___x_2968_;
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
else
{
lean_inc(v_a_2981_);
lean_dec(v___x_2968_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
lean_object* v___x_2986_; 
if (v_isShared_2984_ == 0)
{
v___x_2986_ = v___x_2983_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v_a_2981_);
v___x_2986_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
return v___x_2986_;
}
}
}
}
}
else
{
lean_object* v_a_2989_; lean_object* v___x_2991_; uint8_t v_isShared_2992_; uint8_t v_isSharedCheck_2996_; 
lean_dec(v_val_2961_);
lean_dec(v_val_2955_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_2989_ = lean_ctor_get(v___x_2965_, 0);
v_isSharedCheck_2996_ = !lean_is_exclusive(v___x_2965_);
if (v_isSharedCheck_2996_ == 0)
{
v___x_2991_ = v___x_2965_;
v_isShared_2992_ = v_isSharedCheck_2996_;
goto v_resetjp_2990_;
}
else
{
lean_inc(v_a_2989_);
lean_dec(v___x_2965_);
v___x_2991_ = lean_box(0);
v_isShared_2992_ = v_isSharedCheck_2996_;
goto v_resetjp_2990_;
}
v_resetjp_2990_:
{
lean_object* v___x_2994_; 
if (v_isShared_2992_ == 0)
{
v___x_2994_ = v___x_2991_;
goto v_reusejp_2993_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v_a_2989_);
v___x_2994_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2993_;
}
v_reusejp_2993_:
{
return v___x_2994_;
}
}
}
}
}
else
{
lean_object* v_a_2997_; lean_object* v___x_2999_; uint8_t v_isShared_3000_; uint8_t v_isSharedCheck_3004_; 
lean_dec(v_val_2961_);
lean_dec(v_val_2955_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_2997_ = lean_ctor_get(v___x_2962_, 0);
v_isSharedCheck_3004_ = !lean_is_exclusive(v___x_2962_);
if (v_isSharedCheck_3004_ == 0)
{
v___x_2999_ = v___x_2962_;
v_isShared_3000_ = v_isSharedCheck_3004_;
goto v_resetjp_2998_;
}
else
{
lean_inc(v_a_2997_);
lean_dec(v___x_2962_);
v___x_2999_ = lean_box(0);
v_isShared_3000_ = v_isSharedCheck_3004_;
goto v_resetjp_2998_;
}
v_resetjp_2998_:
{
lean_object* v___x_3002_; 
if (v_isShared_3000_ == 0)
{
v___x_3002_ = v___x_2999_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v_a_2997_);
v___x_3002_ = v_reuseFailAlloc_3003_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
return v___x_3002_;
}
}
}
}
else
{
lean_object* v___x_3005_; lean_object* v___x_3007_; 
lean_dec(v_a_2957_);
lean_dec(v_val_2955_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v___x_3005_ = lean_box(0);
if (v_isShared_2960_ == 0)
{
lean_ctor_set(v___x_2959_, 0, v___x_3005_);
v___x_3007_ = v___x_2959_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v___x_3005_);
v___x_3007_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
return v___x_3007_;
}
}
}
}
else
{
lean_object* v_a_3010_; lean_object* v___x_3012_; uint8_t v_isShared_3013_; uint8_t v_isSharedCheck_3017_; 
lean_dec(v_val_2955_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_3010_ = lean_ctor_get(v___x_2956_, 0);
v_isSharedCheck_3017_ = !lean_is_exclusive(v___x_2956_);
if (v_isSharedCheck_3017_ == 0)
{
v___x_3012_ = v___x_2956_;
v_isShared_3013_ = v_isSharedCheck_3017_;
goto v_resetjp_3011_;
}
else
{
lean_inc(v_a_3010_);
lean_dec(v___x_2956_);
v___x_3012_ = lean_box(0);
v_isShared_3013_ = v_isSharedCheck_3017_;
goto v_resetjp_3011_;
}
v_resetjp_3011_:
{
lean_object* v___x_3015_; 
if (v_isShared_3013_ == 0)
{
v___x_3015_ = v___x_3012_;
goto v_reusejp_3014_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v_a_3010_);
v___x_3015_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3014_;
}
v_reusejp_3014_:
{
return v___x_3015_;
}
}
}
}
else
{
lean_object* v___x_3018_; lean_object* v___x_3020_; 
lean_dec(v_a_2951_);
lean_dec(v_a_2948_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v___x_3018_ = lean_box(0);
if (v_isShared_2954_ == 0)
{
lean_ctor_set(v___x_2953_, 0, v___x_3018_);
v___x_3020_ = v___x_2953_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v___x_3018_);
v___x_3020_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
return v___x_3020_;
}
}
}
}
else
{
lean_object* v_a_3023_; lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3030_; 
lean_dec(v_a_2948_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_3023_ = lean_ctor_get(v___x_2950_, 0);
v_isSharedCheck_3030_ = !lean_is_exclusive(v___x_2950_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_3025_ = v___x_2950_;
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
else
{
lean_inc(v_a_3023_);
lean_dec(v___x_2950_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
lean_object* v___x_3028_; 
if (v_isShared_3026_ == 0)
{
v___x_3028_ = v___x_3025_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v_a_3023_);
v___x_3028_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
return v___x_3028_;
}
}
}
}
}
else
{
lean_object* v_a_3074_; lean_object* v___x_3076_; uint8_t v_isShared_3077_; uint8_t v_isSharedCheck_3081_; 
lean_dec(v_a_2946_);
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_3074_ = lean_ctor_get(v___x_2947_, 0);
v_isSharedCheck_3081_ = !lean_is_exclusive(v___x_2947_);
if (v_isSharedCheck_3081_ == 0)
{
v___x_3076_ = v___x_2947_;
v_isShared_3077_ = v_isSharedCheck_3081_;
goto v_resetjp_3075_;
}
else
{
lean_inc(v_a_3074_);
lean_dec(v___x_2947_);
v___x_3076_ = lean_box(0);
v_isShared_3077_ = v_isSharedCheck_3081_;
goto v_resetjp_3075_;
}
v_resetjp_3075_:
{
lean_object* v___x_3079_; 
if (v_isShared_3077_ == 0)
{
v___x_3079_ = v___x_3076_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3080_; 
v_reuseFailAlloc_3080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3080_, 0, v_a_3074_);
v___x_3079_ = v_reuseFailAlloc_3080_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
return v___x_3079_;
}
}
}
}
else
{
lean_object* v_a_3082_; lean_object* v___x_3084_; uint8_t v_isShared_3085_; uint8_t v_isSharedCheck_3089_; 
lean_dec(v_v_2929_);
lean_dec(v_u_2928_);
v_a_3082_ = lean_ctor_get(v___x_2945_, 0);
v_isSharedCheck_3089_ = !lean_is_exclusive(v___x_2945_);
if (v_isSharedCheck_3089_ == 0)
{
v___x_3084_ = v___x_2945_;
v_isShared_3085_ = v_isSharedCheck_3089_;
goto v_resetjp_3083_;
}
else
{
lean_inc(v_a_3082_);
lean_dec(v___x_2945_);
v___x_3084_ = lean_box(0);
v_isShared_3085_ = v_isSharedCheck_3089_;
goto v_resetjp_3083_;
}
v_resetjp_3083_:
{
lean_object* v___x_3087_; 
if (v_isShared_3085_ == 0)
{
v___x_3087_ = v___x_3084_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3088_; 
v_reuseFailAlloc_3088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3088_, 0, v_a_3082_);
v___x_3087_ = v_reuseFailAlloc_3088_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
return v___x_3087_;
}
}
}
v___jp_2942_:
{
lean_object* v___x_2943_; lean_object* v___x_2944_; 
v___x_2943_ = lean_box(0);
v___x_2944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2944_, 0, v___x_2943_);
return v___x_2944_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore___boxed(lean_object* v_u_3090_, lean_object* v_v_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_){
_start:
{
lean_object* v_res_3104_; 
v_res_3104_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3090_, v_v_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_, v_a_3098_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_);
lean_dec(v_a_3102_);
lean_dec_ref(v_a_3101_);
lean_dec(v_a_3100_);
lean_dec_ref(v_a_3099_);
lean_dec(v_a_3098_);
lean_dec_ref(v_a_3097_);
lean_dec(v_a_3096_);
lean_dec_ref(v_a_3095_);
lean_dec(v_a_3094_);
lean_dec(v_a_3093_);
lean_dec(v_a_3092_);
return v_res_3104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(lean_object* v_u_3105_, lean_object* v_v_3106_, lean_object* v_k_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_){
_start:
{
uint8_t v___x_3120_; 
v___x_3120_ = lean_nat_dec_eq(v_u_3105_, v_v_3106_);
if (v___x_3120_ == 0)
{
lean_object* v___x_3121_; 
v___x_3121_ = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_);
if (lean_ptr_tag(v___x_3121_) == 0)
{
lean_object* v_a_3122_; lean_object* v___x_3124_; uint8_t v_isShared_3125_; uint8_t v_isSharedCheck_3161_; 
v_a_3122_ = lean_ctor_get(v___x_3121_, 0);
v_isSharedCheck_3161_ = !lean_is_exclusive(v___x_3121_);
if (v_isSharedCheck_3161_ == 0)
{
v___x_3124_ = v___x_3121_;
v_isShared_3125_ = v_isSharedCheck_3161_;
goto v_resetjp_3123_;
}
else
{
lean_inc(v_a_3122_);
lean_dec(v___x_3121_);
v___x_3124_ = lean_box(0);
v_isShared_3125_ = v_isSharedCheck_3161_;
goto v_resetjp_3123_;
}
v_resetjp_3123_:
{
uint8_t v___x_3126_; 
v___x_3126_ = lean_unbox(v_a_3122_);
lean_dec(v_a_3122_);
if (v___x_3126_ == 0)
{
lean_object* v___x_3127_; lean_object* v___x_3129_; 
lean_dec(v_v_3106_);
lean_dec(v_u_3105_);
v___x_3127_ = lean_box(0);
if (v_isShared_3125_ == 0)
{
lean_ctor_set(v___x_3124_, 0, v___x_3127_);
v___x_3129_ = v___x_3124_;
goto v_reusejp_3128_;
}
else
{
lean_object* v_reuseFailAlloc_3130_; 
v_reuseFailAlloc_3130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3130_, 0, v___x_3127_);
v___x_3129_ = v_reuseFailAlloc_3130_;
goto v_reusejp_3128_;
}
v_reusejp_3128_:
{
return v___x_3129_;
}
}
else
{
uint8_t v___x_3131_; 
v___x_3131_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_k_3107_);
if (v___x_3131_ == 0)
{
lean_object* v___x_3132_; lean_object* v___x_3134_; 
lean_dec(v_v_3106_);
lean_dec(v_u_3105_);
v___x_3132_ = lean_box(0);
if (v_isShared_3125_ == 0)
{
lean_ctor_set(v___x_3124_, 0, v___x_3132_);
v___x_3134_ = v___x_3124_;
goto v_reusejp_3133_;
}
else
{
lean_object* v_reuseFailAlloc_3135_; 
v_reuseFailAlloc_3135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3135_, 0, v___x_3132_);
v___x_3134_ = v_reuseFailAlloc_3135_;
goto v_reusejp_3133_;
}
v_reusejp_3133_:
{
return v___x_3134_;
}
}
else
{
lean_object* v___x_3136_; 
lean_del_object(v___x_3124_);
v___x_3136_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_3106_, v_u_3105_, v_a_3108_, v_a_3109_, v_a_3117_);
if (lean_ptr_tag(v___x_3136_) == 0)
{
lean_object* v_a_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3152_; 
v_a_3137_ = lean_ctor_get(v___x_3136_, 0);
v_isSharedCheck_3152_ = !lean_is_exclusive(v___x_3136_);
if (v_isSharedCheck_3152_ == 0)
{
v___x_3139_ = v___x_3136_;
v_isShared_3140_ = v_isSharedCheck_3152_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_a_3137_);
lean_dec(v___x_3136_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3152_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
if (lean_obj_tag(v_a_3137_) == 1)
{
lean_object* v_val_3141_; uint8_t v___x_3142_; 
v_val_3141_ = lean_ctor_get(v_a_3137_, 0);
lean_inc(v_val_3141_);
lean_dec_ref_known(v_a_3137_, 1);
v___x_3142_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_val_3141_);
lean_dec(v_val_3141_);
if (v___x_3142_ == 0)
{
lean_object* v___x_3143_; lean_object* v___x_3145_; 
lean_dec(v_v_3106_);
lean_dec(v_u_3105_);
v___x_3143_ = lean_box(0);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 0, v___x_3143_);
v___x_3145_ = v___x_3139_;
goto v_reusejp_3144_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v___x_3143_);
v___x_3145_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3144_;
}
v_reusejp_3144_:
{
return v___x_3145_;
}
}
else
{
lean_object* v___x_3147_; 
lean_del_object(v___x_3139_);
v___x_3147_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3105_, v_v_3106_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_);
return v___x_3147_;
}
}
else
{
lean_object* v___x_3148_; lean_object* v___x_3150_; 
lean_dec(v_a_3137_);
lean_dec(v_v_3106_);
lean_dec(v_u_3105_);
v___x_3148_ = lean_box(0);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 0, v___x_3148_);
v___x_3150_ = v___x_3139_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3151_; 
v_reuseFailAlloc_3151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3151_, 0, v___x_3148_);
v___x_3150_ = v_reuseFailAlloc_3151_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
return v___x_3150_;
}
}
}
}
else
{
lean_object* v_a_3153_; lean_object* v___x_3155_; uint8_t v_isShared_3156_; uint8_t v_isSharedCheck_3160_; 
lean_dec(v_v_3106_);
lean_dec(v_u_3105_);
v_a_3153_ = lean_ctor_get(v___x_3136_, 0);
v_isSharedCheck_3160_ = !lean_is_exclusive(v___x_3136_);
if (v_isSharedCheck_3160_ == 0)
{
v___x_3155_ = v___x_3136_;
v_isShared_3156_ = v_isSharedCheck_3160_;
goto v_resetjp_3154_;
}
else
{
lean_inc(v_a_3153_);
lean_dec(v___x_3136_);
v___x_3155_ = lean_box(0);
v_isShared_3156_ = v_isSharedCheck_3160_;
goto v_resetjp_3154_;
}
v_resetjp_3154_:
{
lean_object* v___x_3158_; 
if (v_isShared_3156_ == 0)
{
v___x_3158_ = v___x_3155_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v_a_3153_);
v___x_3158_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
return v___x_3158_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3162_; lean_object* v___x_3164_; uint8_t v_isShared_3165_; uint8_t v_isSharedCheck_3169_; 
lean_dec(v_v_3106_);
lean_dec(v_u_3105_);
v_a_3162_ = lean_ctor_get(v___x_3121_, 0);
v_isSharedCheck_3169_ = !lean_is_exclusive(v___x_3121_);
if (v_isSharedCheck_3169_ == 0)
{
v___x_3164_ = v___x_3121_;
v_isShared_3165_ = v_isSharedCheck_3169_;
goto v_resetjp_3163_;
}
else
{
lean_inc(v_a_3162_);
lean_dec(v___x_3121_);
v___x_3164_ = lean_box(0);
v_isShared_3165_ = v_isSharedCheck_3169_;
goto v_resetjp_3163_;
}
v_resetjp_3163_:
{
lean_object* v___x_3167_; 
if (v_isShared_3165_ == 0)
{
v___x_3167_ = v___x_3164_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3168_; 
v_reuseFailAlloc_3168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3168_, 0, v_a_3162_);
v___x_3167_ = v_reuseFailAlloc_3168_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
return v___x_3167_;
}
}
}
}
else
{
lean_object* v___x_3170_; lean_object* v___x_3171_; 
lean_dec(v_v_3106_);
lean_dec(v_u_3105_);
v___x_3170_ = lean_box(0);
v___x_3171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3171_, 0, v___x_3170_);
return v___x_3171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq___boxed(lean_object* v_u_3172_, lean_object* v_v_3173_, lean_object* v_k_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_){
_start:
{
lean_object* v_res_3187_; 
v_res_3187_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3172_, v_v_3173_, v_k_3174_, v_a_3175_, v_a_3176_, v_a_3177_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_);
lean_dec(v_a_3185_);
lean_dec_ref(v_a_3184_);
lean_dec(v_a_3183_);
lean_dec_ref(v_a_3182_);
lean_dec(v_a_3181_);
lean_dec_ref(v_a_3180_);
lean_dec(v_a_3179_);
lean_dec_ref(v_a_3178_);
lean_dec(v_a_3177_);
lean_dec(v_a_3176_);
lean_dec(v_a_3175_);
lean_dec_ref(v_k_3174_);
return v_res_3187_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3188_, lean_object* v_vals_3189_, lean_object* v_i_3190_, lean_object* v_k_3191_){
_start:
{
lean_object* v___x_3196_; uint8_t v___x_3197_; 
v___x_3196_ = lean_array_get_size(v_keys_3188_);
v___x_3197_ = lean_nat_dec_lt(v_i_3190_, v___x_3196_);
if (v___x_3197_ == 0)
{
lean_object* v___x_3198_; 
lean_dec(v_i_3190_);
v___x_3198_ = lean_box(0);
return v___x_3198_;
}
else
{
lean_object* v_fst_3199_; lean_object* v_snd_3200_; lean_object* v_k_x27_3201_; lean_object* v_fst_3202_; lean_object* v_snd_3203_; uint8_t v___x_3204_; 
v_fst_3199_ = lean_ctor_get(v_k_3191_, 0);
v_snd_3200_ = lean_ctor_get(v_k_3191_, 1);
v_k_x27_3201_ = lean_array_fget_borrowed(v_keys_3188_, v_i_3190_);
v_fst_3202_ = lean_ctor_get(v_k_x27_3201_, 0);
v_snd_3203_ = lean_ctor_get(v_k_x27_3201_, 1);
v___x_3204_ = lean_nat_dec_eq(v_fst_3199_, v_fst_3202_);
if (v___x_3204_ == 0)
{
goto v___jp_3192_;
}
else
{
uint8_t v___x_3205_; 
v___x_3205_ = lean_nat_dec_eq(v_snd_3200_, v_snd_3203_);
if (v___x_3205_ == 0)
{
goto v___jp_3192_;
}
else
{
lean_object* v___x_3206_; lean_object* v___x_3207_; 
v___x_3206_ = lean_array_fget_borrowed(v_vals_3189_, v_i_3190_);
lean_dec(v_i_3190_);
lean_inc(v___x_3206_);
v___x_3207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3207_, 0, v___x_3206_);
return v___x_3207_;
}
}
}
v___jp_3192_:
{
lean_object* v___x_3193_; lean_object* v___x_3194_; 
v___x_3193_ = lean_unsigned_to_nat(1u);
v___x_3194_ = lean_nat_add(v_i_3190_, v___x_3193_);
lean_dec(v_i_3190_);
v_i_3190_ = v___x_3194_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3208_, lean_object* v_vals_3209_, lean_object* v_i_3210_, lean_object* v_k_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_3208_, v_vals_3209_, v_i_3210_, v_k_3211_);
lean_dec_ref(v_k_3211_);
lean_dec_ref(v_vals_3209_);
lean_dec_ref(v_keys_3208_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(lean_object* v_x_3213_, size_t v_x_3214_, lean_object* v_x_3215_){
_start:
{
if (lean_ptr_tag(v_x_3213_) == 0)
{
lean_object* v_es_3216_; lean_object* v___x_3217_; size_t v___x_3218_; size_t v___x_3219_; lean_object* v_j_3220_; lean_object* v___x_3221_; 
v_es_3216_ = lean_ctor_get(v_x_3213_, 0);
v___x_3217_ = lean_box(2);
v___x_3218_ = ((size_t)31ULL);
v___x_3219_ = lean_usize_land(v_x_3214_, v___x_3218_);
v_j_3220_ = lean_usize_to_nat(v___x_3219_);
v___x_3221_ = lean_array_get_borrowed(v___x_3217_, v_es_3216_, v_j_3220_);
lean_dec(v_j_3220_);
switch(lean_obj_tag(v___x_3221_))
{
case 0:
{
lean_object* v_key_3222_; lean_object* v_val_3223_; lean_object* v_fst_3224_; lean_object* v_snd_3225_; lean_object* v_fst_3226_; lean_object* v_snd_3227_; uint8_t v___x_3228_; 
v_key_3222_ = lean_ctor_get(v___x_3221_, 0);
v_val_3223_ = lean_ctor_get(v___x_3221_, 1);
v_fst_3224_ = lean_ctor_get(v_x_3215_, 0);
v_snd_3225_ = lean_ctor_get(v_x_3215_, 1);
v_fst_3226_ = lean_ctor_get(v_key_3222_, 0);
v_snd_3227_ = lean_ctor_get(v_key_3222_, 1);
v___x_3228_ = lean_nat_dec_eq(v_fst_3224_, v_fst_3226_);
if (v___x_3228_ == 0)
{
lean_object* v___x_3229_; 
v___x_3229_ = lean_box(0);
return v___x_3229_;
}
else
{
uint8_t v___x_3230_; 
v___x_3230_ = lean_nat_dec_eq(v_snd_3225_, v_snd_3227_);
if (v___x_3230_ == 0)
{
lean_object* v___x_3231_; 
v___x_3231_ = lean_box(0);
return v___x_3231_;
}
else
{
lean_object* v___x_3232_; 
lean_inc(v_val_3223_);
v___x_3232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3232_, 0, v_val_3223_);
return v___x_3232_;
}
}
}
case 1:
{
lean_object* v_node_3233_; size_t v___x_3234_; size_t v___x_3235_; 
v_node_3233_ = lean_ctor_get(v___x_3221_, 0);
v___x_3234_ = ((size_t)5ULL);
v___x_3235_ = lean_usize_shift_right(v_x_3214_, v___x_3234_);
v_x_3213_ = v_node_3233_;
v_x_3214_ = v___x_3235_;
goto _start;
}
default: 
{
lean_object* v___x_3237_; 
v___x_3237_ = lean_box(0);
return v___x_3237_;
}
}
}
else
{
lean_object* v_ks_3238_; lean_object* v_vs_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; 
v_ks_3238_ = lean_ctor_get(v_x_3213_, 0);
v_vs_3239_ = lean_ctor_get(v_x_3213_, 1);
v___x_3240_ = lean_unsigned_to_nat(0u);
v___x_3241_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_ks_3238_, v_vs_3239_, v___x_3240_, v_x_3215_);
return v___x_3241_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg___boxed(lean_object* v_x_3242_, lean_object* v_x_3243_, lean_object* v_x_3244_){
_start:
{
size_t v_x_3322__boxed_3245_; lean_object* v_res_3246_; 
v_x_3322__boxed_3245_ = lean_unbox_usize(v_x_3243_);
lean_dec(v_x_3243_);
v_res_3246_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3242_, v_x_3322__boxed_3245_, v_x_3244_);
lean_dec_ref(v_x_3244_);
lean_dec_ref(v_x_3242_);
return v_res_3246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(lean_object* v_x_3247_, lean_object* v_x_3248_){
_start:
{
lean_object* v_fst_3249_; lean_object* v_snd_3250_; uint64_t v___x_3251_; uint64_t v___x_3252_; uint64_t v___x_3253_; size_t v___x_3254_; lean_object* v___x_3255_; 
v_fst_3249_ = lean_ctor_get(v_x_3248_, 0);
v_snd_3250_ = lean_ctor_get(v_x_3248_, 1);
v___x_3251_ = lean_uint64_of_nat(v_fst_3249_);
v___x_3252_ = lean_uint64_of_nat(v_snd_3250_);
v___x_3253_ = lean_uint64_mix_hash(v___x_3251_, v___x_3252_);
v___x_3254_ = lean_uint64_to_usize(v___x_3253_);
v___x_3255_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3247_, v___x_3254_, v_x_3248_);
return v___x_3255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg___boxed(lean_object* v_x_3256_, lean_object* v_x_3257_){
_start:
{
lean_object* v_res_3258_; 
v_res_3258_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_3256_, v_x_3257_);
lean_dec_ref(v_x_3257_);
lean_dec_ref(v_x_3256_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(lean_object* v_u_3259_, lean_object* v_v_3260_, lean_object* v_k_3261_, lean_object* v_as_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_){
_start:
{
if (!lean_is_scalar(v_as_3262_))
{
lean_object* v_head_3277_; lean_object* v_tail_3278_; lean_object* v_fst_3279_; lean_object* v_snd_3280_; lean_object* v___x_3281_; 
v_head_3277_ = lean_ctor_get(v_as_3262_, 0);
lean_inc(v_head_3277_);
v_tail_3278_ = lean_ctor_get(v_as_3262_, 1);
lean_inc(v_tail_3278_);
lean_dec_ref_known(v_as_3262_, 2);
v_fst_3279_ = lean_ctor_get(v_head_3277_, 0);
lean_inc(v_fst_3279_);
v_snd_3280_ = lean_ctor_get(v_head_3277_, 1);
lean_inc(v_snd_3280_);
lean_dec(v_head_3277_);
lean_inc(v_v_3260_);
lean_inc(v_u_3259_);
v___x_3281_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_3259_, v_v_3260_, v_k_3261_, v_fst_3279_, v_snd_3280_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_);
if (lean_ptr_tag(v___x_3281_) == 0)
{
lean_dec_ref_known(v___x_3281_, 1);
v_as_3262_ = v_tail_3278_;
goto _start;
}
else
{
lean_dec(v_tail_3278_);
lean_dec(v_v_3260_);
lean_dec(v_u_3259_);
return v___x_3281_;
}
}
else
{
lean_object* v___x_3275_; lean_object* v___x_3276_; 
lean_dec(v_v_3260_);
lean_dec(v_u_3259_);
v___x_3275_ = lean_box(0);
v___x_3276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3276_, 0, v___x_3275_);
return v___x_3276_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1___boxed(lean_object* v_u_3283_, lean_object* v_v_3284_, lean_object* v_k_3285_, lean_object* v_as_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_){
_start:
{
lean_object* v_res_3299_; 
v_res_3299_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_3283_, v_v_3284_, v_k_3285_, v_as_3286_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_);
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec_ref(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec(v___y_3287_);
lean_dec_ref(v_k_3285_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(lean_object* v_u_3300_, lean_object* v_v_3301_, lean_object* v_k_3302_, lean_object* v_as_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_){
_start:
{
if (!lean_is_scalar(v_as_3303_))
{
lean_object* v_head_3318_; lean_object* v_tail_3319_; lean_object* v_fst_3320_; lean_object* v_snd_3321_; lean_object* v___x_3322_; 
v_head_3318_ = lean_ctor_get(v_as_3303_, 0);
lean_inc(v_head_3318_);
v_tail_3319_ = lean_ctor_get(v_as_3303_, 1);
lean_inc(v_tail_3319_);
lean_dec_ref_known(v_as_3303_, 2);
v_fst_3320_ = lean_ctor_get(v_head_3318_, 0);
lean_inc(v_fst_3320_);
v_snd_3321_ = lean_ctor_get(v_head_3318_, 1);
lean_inc(v_snd_3321_);
lean_dec(v_head_3318_);
lean_inc(v_v_3301_);
lean_inc(v_u_3300_);
v___x_3322_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_3300_, v_v_3301_, v_k_3302_, v_fst_3320_, v_snd_3321_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3313_, v___y_3314_);
if (lean_ptr_tag(v___x_3322_) == 0)
{
lean_dec_ref_known(v___x_3322_, 1);
v_as_3303_ = v_tail_3319_;
goto _start;
}
else
{
lean_dec(v_tail_3319_);
lean_dec(v_v_3301_);
lean_dec(v_u_3300_);
return v___x_3322_;
}
}
else
{
lean_object* v___x_3316_; lean_object* v___x_3317_; 
lean_dec(v_v_3301_);
lean_dec(v_u_3300_);
v___x_3316_ = lean_box(0);
v___x_3317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3317_, 0, v___x_3316_);
return v___x_3317_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2___boxed(lean_object* v_u_3324_, lean_object* v_v_3325_, lean_object* v_k_3326_, lean_object* v_as_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_, lean_object* v___y_3338_, lean_object* v___y_3339_){
_start:
{
lean_object* v_res_3340_; 
v_res_3340_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_3324_, v_v_3325_, v_k_3326_, v_as_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_, v___y_3338_);
lean_dec(v___y_3338_);
lean_dec_ref(v___y_3337_);
lean_dec(v___y_3336_);
lean_dec_ref(v___y_3335_);
lean_dec(v___y_3334_);
lean_dec_ref(v___y_3333_);
lean_dec(v___y_3332_);
lean_dec_ref(v___y_3331_);
lean_dec(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec(v___y_3328_);
lean_dec_ref(v_k_3326_);
return v_res_3340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(lean_object* v_u_3341_, lean_object* v_v_3342_, lean_object* v_k_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_, lean_object* v_a_3352_, lean_object* v_a_3353_, lean_object* v_a_3354_){
_start:
{
lean_object* v___x_3374_; 
v___x_3374_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3344_, v_a_3345_, v_a_3353_);
if (lean_ptr_tag(v___x_3374_) == 0)
{
lean_object* v_a_3375_; lean_object* v_cnstrsOf_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; 
v_a_3375_ = lean_ctor_get(v___x_3374_, 0);
lean_inc(v_a_3375_);
lean_dec_ref_known(v___x_3374_, 1);
v_cnstrsOf_3376_ = lean_ctor_get(v_a_3375_, 4);
lean_inc_ref(v_cnstrsOf_3376_);
lean_dec(v_a_3375_);
lean_inc(v_v_3342_);
lean_inc(v_u_3341_);
v___x_3377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3377_, 0, v_u_3341_);
lean_ctor_set(v___x_3377_, 1, v_v_3342_);
v___x_3378_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_3376_, v___x_3377_);
lean_dec_ref_known(v___x_3377_, 2);
lean_dec_ref(v_cnstrsOf_3376_);
if (lean_obj_tag(v___x_3378_) == 1)
{
lean_object* v_val_3379_; lean_object* v___x_3380_; 
v_val_3379_ = lean_ctor_get(v___x_3378_, 0);
lean_inc(v_val_3379_);
lean_dec_ref_known(v___x_3378_, 1);
lean_inc(v_v_3342_);
lean_inc(v_u_3341_);
v___x_3380_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_3341_, v_v_3342_, v_k_3343_, v_val_3379_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_);
if (lean_ptr_tag(v___x_3380_) == 0)
{
lean_dec_ref_known(v___x_3380_, 1);
goto v___jp_3356_;
}
else
{
lean_dec(v_v_3342_);
lean_dec(v_u_3341_);
return v___x_3380_;
}
}
else
{
lean_dec(v___x_3378_);
goto v___jp_3356_;
}
}
else
{
lean_object* v_a_3381_; lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3388_; 
lean_dec(v_v_3342_);
lean_dec(v_u_3341_);
v_a_3381_ = lean_ctor_get(v___x_3374_, 0);
v_isSharedCheck_3388_ = !lean_is_exclusive(v___x_3374_);
if (v_isSharedCheck_3388_ == 0)
{
v___x_3383_ = v___x_3374_;
v_isShared_3384_ = v_isSharedCheck_3388_;
goto v_resetjp_3382_;
}
else
{
lean_inc(v_a_3381_);
lean_dec(v___x_3374_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3388_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___x_3386_; 
if (v_isShared_3384_ == 0)
{
v___x_3386_ = v___x_3383_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3387_, 0, v_a_3381_);
v___x_3386_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
return v___x_3386_;
}
}
}
v___jp_3356_:
{
lean_object* v___x_3357_; 
v___x_3357_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3344_, v_a_3345_, v_a_3353_);
if (lean_ptr_tag(v___x_3357_) == 0)
{
lean_object* v_a_3358_; lean_object* v_cnstrsOf_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; 
v_a_3358_ = lean_ctor_get(v___x_3357_, 0);
lean_inc(v_a_3358_);
lean_dec_ref_known(v___x_3357_, 1);
v_cnstrsOf_3359_ = lean_ctor_get(v_a_3358_, 4);
lean_inc_ref(v_cnstrsOf_3359_);
lean_dec(v_a_3358_);
lean_inc(v_u_3341_);
lean_inc(v_v_3342_);
v___x_3360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3360_, 0, v_v_3342_);
lean_ctor_set(v___x_3360_, 1, v_u_3341_);
v___x_3361_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_3359_, v___x_3360_);
lean_dec_ref_known(v___x_3360_, 2);
lean_dec_ref(v_cnstrsOf_3359_);
if (lean_obj_tag(v___x_3361_) == 1)
{
lean_object* v_val_3362_; lean_object* v___x_3363_; 
v_val_3362_ = lean_ctor_get(v___x_3361_, 0);
lean_inc(v_val_3362_);
lean_dec_ref_known(v___x_3361_, 1);
lean_inc(v_v_3342_);
lean_inc(v_u_3341_);
v___x_3363_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_3341_, v_v_3342_, v_k_3343_, v_val_3362_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_);
if (lean_ptr_tag(v___x_3363_) == 0)
{
lean_object* v___x_3364_; 
lean_dec_ref_known(v___x_3363_, 1);
v___x_3364_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3341_, v_v_3342_, v_k_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_);
return v___x_3364_;
}
else
{
lean_dec(v_v_3342_);
lean_dec(v_u_3341_);
return v___x_3363_;
}
}
else
{
lean_object* v___x_3365_; 
lean_dec(v___x_3361_);
v___x_3365_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3341_, v_v_3342_, v_k_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_);
return v___x_3365_;
}
}
else
{
lean_object* v_a_3366_; lean_object* v___x_3368_; uint8_t v_isShared_3369_; uint8_t v_isSharedCheck_3373_; 
lean_dec(v_v_3342_);
lean_dec(v_u_3341_);
v_a_3366_ = lean_ctor_get(v___x_3357_, 0);
v_isSharedCheck_3373_ = !lean_is_exclusive(v___x_3357_);
if (v_isSharedCheck_3373_ == 0)
{
v___x_3368_ = v___x_3357_;
v_isShared_3369_ = v_isSharedCheck_3373_;
goto v_resetjp_3367_;
}
else
{
lean_inc(v_a_3366_);
lean_dec(v___x_3357_);
v___x_3368_ = lean_box(0);
v_isShared_3369_ = v_isSharedCheck_3373_;
goto v_resetjp_3367_;
}
v_resetjp_3367_:
{
lean_object* v___x_3371_; 
if (v_isShared_3369_ == 0)
{
v___x_3371_ = v___x_3368_;
goto v_reusejp_3370_;
}
else
{
lean_object* v_reuseFailAlloc_3372_; 
v_reuseFailAlloc_3372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3372_, 0, v_a_3366_);
v___x_3371_ = v_reuseFailAlloc_3372_;
goto v_reusejp_3370_;
}
v_reusejp_3370_:
{
return v___x_3371_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate___boxed(lean_object* v_u_3389_, lean_object* v_v_3390_, lean_object* v_k_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_){
_start:
{
lean_object* v_res_3404_; 
v_res_3404_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3389_, v_v_3390_, v_k_3391_, v_a_3392_, v_a_3393_, v_a_3394_, v_a_3395_, v_a_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_);
lean_dec(v_a_3402_);
lean_dec_ref(v_a_3401_);
lean_dec(v_a_3400_);
lean_dec_ref(v_a_3399_);
lean_dec(v_a_3398_);
lean_dec_ref(v_a_3397_);
lean_dec(v_a_3396_);
lean_dec_ref(v_a_3395_);
lean_dec(v_a_3394_);
lean_dec(v_a_3393_);
lean_dec(v_a_3392_);
lean_dec_ref(v_k_3391_);
return v_res_3404_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(lean_object* v_00_u03b2_3405_, lean_object* v_x_3406_, lean_object* v_x_3407_){
_start:
{
lean_object* v___x_3408_; 
v___x_3408_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_3406_, v_x_3407_);
return v___x_3408_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___boxed(lean_object* v_00_u03b2_3409_, lean_object* v_x_3410_, lean_object* v_x_3411_){
_start:
{
lean_object* v_res_3412_; 
v_res_3412_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(v_00_u03b2_3409_, v_x_3410_, v_x_3411_);
lean_dec_ref(v_x_3411_);
lean_dec_ref(v_x_3410_);
return v_res_3412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(lean_object* v_00_u03b2_3413_, lean_object* v_x_3414_, size_t v_x_3415_, lean_object* v_x_3416_){
_start:
{
lean_object* v___x_3417_; 
v___x_3417_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3414_, v_x_3415_, v_x_3416_);
return v___x_3417_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3418_, lean_object* v_x_3419_, lean_object* v_x_3420_, lean_object* v_x_3421_){
_start:
{
size_t v_x_3586__boxed_3422_; lean_object* v_res_3423_; 
v_x_3586__boxed_3422_ = lean_unbox_usize(v_x_3420_);
lean_dec(v_x_3420_);
v_res_3423_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(v_00_u03b2_3418_, v_x_3419_, v_x_3586__boxed_3422_, v_x_3421_);
lean_dec_ref(v_x_3421_);
lean_dec_ref(v_x_3419_);
return v_res_3423_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3424_, lean_object* v_keys_3425_, lean_object* v_vals_3426_, lean_object* v_heq_3427_, lean_object* v_i_3428_, lean_object* v_k_3429_){
_start:
{
lean_object* v___x_3430_; 
v___x_3430_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_3425_, v_vals_3426_, v_i_3428_, v_k_3429_);
return v___x_3430_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3431_, lean_object* v_keys_3432_, lean_object* v_vals_3433_, lean_object* v_heq_3434_, lean_object* v_i_3435_, lean_object* v_k_3436_){
_start:
{
lean_object* v_res_3437_; 
v_res_3437_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(v_00_u03b2_3431_, v_keys_3432_, v_vals_3433_, v_heq_3434_, v_i_3435_, v_k_3436_);
lean_dec_ref(v_k_3436_);
lean_dec_ref(v_vals_3433_);
lean_dec_ref(v_keys_3432_);
return v_res_3437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_x_3438_, lean_object* v_x_3439_, lean_object* v_x_3440_, lean_object* v_x_3441_){
_start:
{
lean_object* v_ks_3442_; lean_object* v_vs_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3467_; 
v_ks_3442_ = lean_ctor_get(v_x_3438_, 0);
v_vs_3443_ = lean_ctor_get(v_x_3438_, 1);
v_isSharedCheck_3467_ = !lean_is_exclusive(v_x_3438_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3445_ = v_x_3438_;
v_isShared_3446_ = v_isSharedCheck_3467_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_vs_3443_);
lean_inc(v_ks_3442_);
lean_dec(v_x_3438_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3467_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
lean_object* v___x_3447_; uint8_t v___x_3448_; 
v___x_3447_ = lean_array_get_size(v_ks_3442_);
v___x_3448_ = lean_nat_dec_lt(v_x_3439_, v___x_3447_);
if (v___x_3448_ == 0)
{
lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3452_; 
lean_dec(v_x_3439_);
v___x_3449_ = lean_array_push(v_ks_3442_, v_x_3440_);
v___x_3450_ = lean_array_push(v_vs_3443_, v_x_3441_);
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 1, v___x_3450_);
lean_ctor_set(v___x_3445_, 0, v___x_3449_);
v___x_3452_ = v___x_3445_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3453_; 
v_reuseFailAlloc_3453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3453_, 0, v___x_3449_);
lean_ctor_set(v_reuseFailAlloc_3453_, 1, v___x_3450_);
v___x_3452_ = v_reuseFailAlloc_3453_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
return v___x_3452_;
}
}
else
{
lean_object* v_k_x27_3454_; uint8_t v___x_3455_; 
v_k_x27_3454_ = lean_array_fget_borrowed(v_ks_3442_, v_x_3439_);
v___x_3455_ = lean_int_dec_eq(v_x_3440_, v_k_x27_3454_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3457_; 
if (v_isShared_3446_ == 0)
{
v___x_3457_ = v___x_3445_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3461_; 
v_reuseFailAlloc_3461_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3461_, 0, v_ks_3442_);
lean_ctor_set(v_reuseFailAlloc_3461_, 1, v_vs_3443_);
v___x_3457_ = v_reuseFailAlloc_3461_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3458_ = lean_unsigned_to_nat(1u);
v___x_3459_ = lean_nat_add(v_x_3439_, v___x_3458_);
lean_dec(v_x_3439_);
v_x_3438_ = v___x_3457_;
v_x_3439_ = v___x_3459_;
goto _start;
}
}
else
{
lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3465_; 
v___x_3462_ = lean_array_fset(v_ks_3442_, v_x_3439_, v_x_3440_);
v___x_3463_ = lean_array_fset(v_vs_3443_, v_x_3439_, v_x_3441_);
lean_dec(v_x_3439_);
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 1, v___x_3463_);
lean_ctor_set(v___x_3445_, 0, v___x_3462_);
v___x_3465_ = v___x_3445_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v___x_3462_);
lean_ctor_set(v_reuseFailAlloc_3466_, 1, v___x_3463_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(lean_object* v_n_3468_, lean_object* v_k_3469_, lean_object* v_v_3470_){
_start:
{
lean_object* v___x_3471_; lean_object* v___x_3472_; 
v___x_3471_ = lean_unsigned_to_nat(0u);
v___x_3472_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_n_3468_, v___x_3471_, v_k_3469_, v_v_3470_);
return v___x_3472_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_3473_; lean_object* v_intZero_3474_; 
v_natZero_3473_ = lean_unsigned_to_nat(0u);
v_intZero_3474_ = lean_nat_to_int(v_natZero_3473_);
return v_intZero_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(lean_object* v_x_3475_, size_t v_x_3476_, size_t v_x_3477_, lean_object* v_x_3478_, lean_object* v_x_3479_){
_start:
{
if (lean_ptr_tag(v_x_3475_) == 0)
{
lean_object* v_es_3480_; size_t v___x_3481_; size_t v___x_3482_; lean_object* v_j_3483_; lean_object* v___x_3484_; uint8_t v___x_3485_; 
v_es_3480_ = lean_ctor_get(v_x_3475_, 0);
v___x_3481_ = ((size_t)31ULL);
v___x_3482_ = lean_usize_land(v_x_3476_, v___x_3481_);
v_j_3483_ = lean_usize_to_nat(v___x_3482_);
v___x_3484_ = lean_array_get_size(v_es_3480_);
v___x_3485_ = lean_nat_dec_lt(v_j_3483_, v___x_3484_);
if (v___x_3485_ == 0)
{
lean_dec(v_j_3483_);
lean_dec(v_x_3479_);
lean_dec(v_x_3478_);
return v_x_3475_;
}
else
{
lean_object* v___x_3487_; uint8_t v_isShared_3488_; uint8_t v_isSharedCheck_3525_; 
lean_inc_ref(v_es_3480_);
v_isSharedCheck_3525_ = !lean_is_exclusive(v_x_3475_);
if (v_isSharedCheck_3525_ == 0)
{
lean_object* v_unused_3526_; 
v_unused_3526_ = lean_ctor_get(v_x_3475_, 0);
lean_dec(v_unused_3526_);
v___x_3487_ = v_x_3475_;
v_isShared_3488_ = v_isSharedCheck_3525_;
goto v_resetjp_3486_;
}
else
{
lean_dec(v_x_3475_);
v___x_3487_ = lean_box(0);
v_isShared_3488_ = v_isSharedCheck_3525_;
goto v_resetjp_3486_;
}
v_resetjp_3486_:
{
lean_object* v_xs_3489_; lean_object* v_v_3490_; lean_object* v___x_3491_; lean_object* v_xs_x27_3492_; lean_object* v___y_3494_; 
v_xs_3489_ = lean_ensure_exclusive_array(v_es_3480_);
v_v_3490_ = lean_array_fget_borrowed(v_xs_3489_, v_j_3483_);
v___x_3491_ = lean_box(0);
v_xs_x27_3492_ = lean_array_fset_exclusive_no_dec(v_xs_3489_, v_j_3483_, v___x_3491_);
switch(lean_obj_tag(v_v_3490_))
{
case 0:
{
lean_object* v_key_3499_; lean_object* v_val_3500_; lean_object* v___x_3502_; uint8_t v_isShared_3503_; uint8_t v_isSharedCheck_3510_; 
v_key_3499_ = lean_ctor_get(v_v_3490_, 0);
v_val_3500_ = lean_ctor_get(v_v_3490_, 1);
v_isSharedCheck_3510_ = !lean_is_exclusive(v_v_3490_);
if (v_isSharedCheck_3510_ == 0)
{
v___x_3502_ = v_v_3490_;
v_isShared_3503_ = v_isSharedCheck_3510_;
goto v_resetjp_3501_;
}
else
{
lean_inc(v_val_3500_);
lean_inc(v_key_3499_);
lean_dec(v_v_3490_);
v___x_3502_ = lean_box(0);
v_isShared_3503_ = v_isSharedCheck_3510_;
goto v_resetjp_3501_;
}
v_resetjp_3501_:
{
uint8_t v___x_3504_; 
v___x_3504_ = lean_int_dec_eq(v_x_3478_, v_key_3499_);
if (v___x_3504_ == 0)
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
lean_del_object(v___x_3502_);
v___x_3505_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3499_, v_val_3500_, v_x_3478_, v_x_3479_);
v___x_3506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3505_);
v___y_3494_ = v___x_3506_;
goto v___jp_3493_;
}
else
{
lean_object* v___x_3508_; 
lean_dec(v_val_3500_);
lean_dec(v_key_3499_);
if (v_isShared_3503_ == 0)
{
lean_ctor_set(v___x_3502_, 1, v_x_3479_);
lean_ctor_set(v___x_3502_, 0, v_x_3478_);
v___x_3508_ = v___x_3502_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3509_; 
v_reuseFailAlloc_3509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3509_, 0, v_x_3478_);
lean_ctor_set(v_reuseFailAlloc_3509_, 1, v_x_3479_);
v___x_3508_ = v_reuseFailAlloc_3509_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
v___y_3494_ = v___x_3508_;
goto v___jp_3493_;
}
}
}
}
case 1:
{
lean_object* v_node_3511_; lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3523_; 
v_node_3511_ = lean_ctor_get(v_v_3490_, 0);
v_isSharedCheck_3523_ = !lean_is_exclusive(v_v_3490_);
if (v_isSharedCheck_3523_ == 0)
{
v___x_3513_ = v_v_3490_;
v_isShared_3514_ = v_isSharedCheck_3523_;
goto v_resetjp_3512_;
}
else
{
lean_inc(v_node_3511_);
lean_dec(v_v_3490_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3523_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
size_t v___x_3515_; size_t v___x_3516_; size_t v___x_3517_; size_t v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3521_; 
v___x_3515_ = ((size_t)5ULL);
v___x_3516_ = lean_usize_shift_right(v_x_3476_, v___x_3515_);
v___x_3517_ = ((size_t)1ULL);
v___x_3518_ = lean_usize_add(v_x_3477_, v___x_3517_);
v___x_3519_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_node_3511_, v___x_3516_, v___x_3518_, v_x_3478_, v_x_3479_);
if (v_isShared_3514_ == 0)
{
lean_ctor_set(v___x_3513_, 0, v___x_3519_);
v___x_3521_ = v___x_3513_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v___x_3519_);
v___x_3521_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
v___y_3494_ = v___x_3521_;
goto v___jp_3493_;
}
}
}
default: 
{
lean_object* v___x_3524_; 
v___x_3524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3524_, 0, v_x_3478_);
lean_ctor_set(v___x_3524_, 1, v_x_3479_);
v___y_3494_ = v___x_3524_;
goto v___jp_3493_;
}
}
v___jp_3493_:
{
lean_object* v___x_3495_; lean_object* v___x_3497_; 
v___x_3495_ = lean_array_fset(v_xs_x27_3492_, v_j_3483_, v___y_3494_);
lean_dec(v_j_3483_);
if (v_isShared_3488_ == 0)
{
lean_ctor_set(v___x_3487_, 0, v___x_3495_);
v___x_3497_ = v___x_3487_;
goto v_reusejp_3496_;
}
else
{
lean_object* v_reuseFailAlloc_3498_; 
v_reuseFailAlloc_3498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3498_, 0, v___x_3495_);
v___x_3497_ = v_reuseFailAlloc_3498_;
goto v_reusejp_3496_;
}
v_reusejp_3496_:
{
return v___x_3497_;
}
}
}
}
}
else
{
lean_object* v_ks_3527_; lean_object* v_vs_3528_; lean_object* v___x_3530_; uint8_t v_isShared_3531_; uint8_t v_isSharedCheck_3546_; 
v_ks_3527_ = lean_ctor_get(v_x_3475_, 0);
v_vs_3528_ = lean_ctor_get(v_x_3475_, 1);
v_isSharedCheck_3546_ = !lean_is_exclusive(v_x_3475_);
if (v_isSharedCheck_3546_ == 0)
{
v___x_3530_ = v_x_3475_;
v_isShared_3531_ = v_isSharedCheck_3546_;
goto v_resetjp_3529_;
}
else
{
lean_inc(v_vs_3528_);
lean_inc(v_ks_3527_);
lean_dec(v_x_3475_);
v___x_3530_ = lean_box(0);
v_isShared_3531_ = v_isSharedCheck_3546_;
goto v_resetjp_3529_;
}
v_resetjp_3529_:
{
lean_object* v___x_3533_; 
if (v_isShared_3531_ == 0)
{
v___x_3533_ = v___x_3530_;
goto v_reusejp_3532_;
}
else
{
lean_object* v_reuseFailAlloc_3545_; 
v_reuseFailAlloc_3545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3545_, 0, v_ks_3527_);
lean_ctor_set(v_reuseFailAlloc_3545_, 1, v_vs_3528_);
v___x_3533_ = v_reuseFailAlloc_3545_;
goto v_reusejp_3532_;
}
v_reusejp_3532_:
{
lean_object* v_newNode_3534_; size_t v___x_3535_; uint8_t v___x_3536_; 
v_newNode_3534_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v___x_3533_, v_x_3478_, v_x_3479_);
v___x_3535_ = ((size_t)7ULL);
v___x_3536_ = lean_usize_dec_le(v___x_3535_, v_x_3477_);
if (v___x_3536_ == 0)
{
lean_object* v___x_3537_; lean_object* v___x_3538_; uint8_t v___x_3539_; 
v___x_3537_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3534_);
v___x_3538_ = lean_unsigned_to_nat(4u);
v___x_3539_ = lean_nat_dec_lt(v___x_3537_, v___x_3538_);
lean_dec(v___x_3537_);
if (v___x_3539_ == 0)
{
lean_object* v_ks_3540_; lean_object* v_vs_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; 
v_ks_3540_ = lean_ctor_get(v_newNode_3534_, 0);
lean_inc_ref(v_ks_3540_);
v_vs_3541_ = lean_ctor_get(v_newNode_3534_, 1);
lean_inc_ref(v_vs_3541_);
lean_dec_ref(v_newNode_3534_);
v___x_3542_ = lean_unsigned_to_nat(0u);
v___x_3543_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0);
v___x_3544_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_x_3477_, v_ks_3540_, v_vs_3541_, v___x_3542_, v___x_3543_);
lean_dec_ref(v_vs_3541_);
lean_dec_ref(v_ks_3540_);
return v___x_3544_;
}
else
{
return v_newNode_3534_;
}
}
else
{
return v_newNode_3534_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(size_t v_depth_3547_, lean_object* v_keys_3548_, lean_object* v_vals_3549_, lean_object* v_i_3550_, lean_object* v_entries_3551_){
_start:
{
lean_object* v___x_3552_; uint8_t v___x_3553_; 
v___x_3552_ = lean_array_get_size(v_keys_3548_);
v___x_3553_ = lean_nat_dec_lt(v_i_3550_, v___x_3552_);
if (v___x_3553_ == 0)
{
lean_dec(v_i_3550_);
return v_entries_3551_;
}
else
{
lean_object* v_k_3554_; lean_object* v_v_3555_; uint64_t v___y_3557_; lean_object* v_intZero_3568_; uint8_t v_isNeg_3569_; 
v_k_3554_ = lean_array_fget_borrowed(v_keys_3548_, v_i_3550_);
v_v_3555_ = lean_array_fget_borrowed(v_vals_3549_, v_i_3550_);
v_intZero_3568_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3569_ = lean_int_dec_lt(v_k_3554_, v_intZero_3568_);
if (v_isNeg_3569_ == 0)
{
lean_object* v_a_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; uint64_t v___x_3573_; 
v_a_3570_ = lean_nat_abs(v_k_3554_);
v___x_3571_ = lean_unsigned_to_nat(2u);
v___x_3572_ = lean_nat_mul(v___x_3571_, v_a_3570_);
lean_dec(v_a_3570_);
v___x_3573_ = lean_uint64_of_nat(v___x_3572_);
lean_dec(v___x_3572_);
v___y_3557_ = v___x_3573_;
goto v___jp_3556_;
}
else
{
lean_object* v_abs_3574_; lean_object* v_one_3575_; lean_object* v_a_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; uint64_t v___x_3580_; 
v_abs_3574_ = lean_nat_abs(v_k_3554_);
v_one_3575_ = lean_unsigned_to_nat(1u);
v_a_3576_ = lean_nat_sub(v_abs_3574_, v_one_3575_);
lean_dec(v_abs_3574_);
v___x_3577_ = lean_unsigned_to_nat(2u);
v___x_3578_ = lean_nat_mul(v___x_3577_, v_a_3576_);
lean_dec(v_a_3576_);
v___x_3579_ = lean_nat_add(v___x_3578_, v_one_3575_);
lean_dec(v___x_3578_);
v___x_3580_ = lean_uint64_of_nat(v___x_3579_);
lean_dec(v___x_3579_);
v___y_3557_ = v___x_3580_;
goto v___jp_3556_;
}
v___jp_3556_:
{
size_t v_h_3558_; size_t v___x_3559_; lean_object* v___x_3560_; size_t v___x_3561_; size_t v___x_3562_; size_t v___x_3563_; size_t v_h_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; 
v_h_3558_ = lean_uint64_to_usize(v___y_3557_);
v___x_3559_ = ((size_t)5ULL);
v___x_3560_ = lean_unsigned_to_nat(1u);
v___x_3561_ = ((size_t)1ULL);
v___x_3562_ = lean_usize_sub(v_depth_3547_, v___x_3561_);
v___x_3563_ = lean_usize_mul(v___x_3559_, v___x_3562_);
v_h_3564_ = lean_usize_shift_right(v_h_3558_, v___x_3563_);
v___x_3565_ = lean_nat_add(v_i_3550_, v___x_3560_);
lean_dec(v_i_3550_);
lean_inc(v_v_3555_);
lean_inc(v_k_3554_);
v___x_3566_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_entries_3551_, v_h_3564_, v_depth_3547_, v_k_3554_, v_v_3555_);
v_i_3550_ = v___x_3565_;
v_entries_3551_ = v___x_3566_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_3581_, lean_object* v_keys_3582_, lean_object* v_vals_3583_, lean_object* v_i_3584_, lean_object* v_entries_3585_){
_start:
{
size_t v_depth_boxed_3586_; lean_object* v_res_3587_; 
v_depth_boxed_3586_ = lean_unbox_usize(v_depth_3581_);
lean_dec(v_depth_3581_);
v_res_3587_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_boxed_3586_, v_keys_3582_, v_vals_3583_, v_i_3584_, v_entries_3585_);
lean_dec_ref(v_vals_3583_);
lean_dec_ref(v_keys_3582_);
return v_res_3587_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg___boxed(lean_object* v_x_3588_, lean_object* v_x_3589_, lean_object* v_x_3590_, lean_object* v_x_3591_, lean_object* v_x_3592_){
_start:
{
size_t v_x_11956__boxed_3593_; size_t v_x_11957__boxed_3594_; lean_object* v_res_3595_; 
v_x_11956__boxed_3593_ = lean_unbox_usize(v_x_3589_);
lean_dec(v_x_3589_);
v_x_11957__boxed_3594_ = lean_unbox_usize(v_x_3590_);
lean_dec(v_x_3590_);
v_res_3595_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3588_, v_x_11956__boxed_3593_, v_x_11957__boxed_3594_, v_x_3591_, v_x_3592_);
return v_res_3595_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(lean_object* v_x_3596_, lean_object* v_x_3597_, lean_object* v_x_3598_){
_start:
{
uint64_t v___y_3600_; lean_object* v_intZero_3604_; uint8_t v_isNeg_3605_; 
v_intZero_3604_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3605_ = lean_int_dec_lt(v_x_3597_, v_intZero_3604_);
if (v_isNeg_3605_ == 0)
{
lean_object* v_a_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; uint64_t v___x_3609_; 
v_a_3606_ = lean_nat_abs(v_x_3597_);
v___x_3607_ = lean_unsigned_to_nat(2u);
v___x_3608_ = lean_nat_mul(v___x_3607_, v_a_3606_);
lean_dec(v_a_3606_);
v___x_3609_ = lean_uint64_of_nat(v___x_3608_);
lean_dec(v___x_3608_);
v___y_3600_ = v___x_3609_;
goto v___jp_3599_;
}
else
{
lean_object* v_abs_3610_; lean_object* v_one_3611_; lean_object* v_a_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; uint64_t v___x_3616_; 
v_abs_3610_ = lean_nat_abs(v_x_3597_);
v_one_3611_ = lean_unsigned_to_nat(1u);
v_a_3612_ = lean_nat_sub(v_abs_3610_, v_one_3611_);
lean_dec(v_abs_3610_);
v___x_3613_ = lean_unsigned_to_nat(2u);
v___x_3614_ = lean_nat_mul(v___x_3613_, v_a_3612_);
lean_dec(v_a_3612_);
v___x_3615_ = lean_nat_add(v___x_3614_, v_one_3611_);
lean_dec(v___x_3614_);
v___x_3616_ = lean_uint64_of_nat(v___x_3615_);
lean_dec(v___x_3615_);
v___y_3600_ = v___x_3616_;
goto v___jp_3599_;
}
v___jp_3599_:
{
size_t v___x_3601_; size_t v___x_3602_; lean_object* v___x_3603_; 
v___x_3601_ = lean_uint64_to_usize(v___y_3600_);
v___x_3602_ = ((size_t)1ULL);
v___x_3603_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3596_, v___x_3601_, v___x_3602_, v_x_3597_, v_x_3598_);
return v___x_3603_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0(lean_object* v_u_3617_, lean_object* v___y_3618_, lean_object* v_k_3619_, lean_object* v_s_3620_){
_start:
{
lean_object* v_id_3621_; lean_object* v_nodes_3622_; lean_object* v_nodeMap_3623_; lean_object* v_cnstrs_3624_; lean_object* v_cnstrsOf_3625_; lean_object* v_cnstrPeers_3626_; lean_object* v_zero_x3f_3627_; lean_object* v_fixed_3628_; lean_object* v_sources_3629_; lean_object* v_targets_3630_; lean_object* v_proofs_3631_; lean_object* v_propagate_3632_; lean_object* v___x_3634_; uint8_t v_isShared_3635_; uint8_t v_isSharedCheck_3641_; 
v_id_3621_ = lean_ctor_get(v_s_3620_, 0);
v_nodes_3622_ = lean_ctor_get(v_s_3620_, 1);
v_nodeMap_3623_ = lean_ctor_get(v_s_3620_, 2);
v_cnstrs_3624_ = lean_ctor_get(v_s_3620_, 3);
v_cnstrsOf_3625_ = lean_ctor_get(v_s_3620_, 4);
v_cnstrPeers_3626_ = lean_ctor_get(v_s_3620_, 5);
v_zero_x3f_3627_ = lean_ctor_get(v_s_3620_, 6);
v_fixed_3628_ = lean_ctor_get(v_s_3620_, 7);
v_sources_3629_ = lean_ctor_get(v_s_3620_, 8);
v_targets_3630_ = lean_ctor_get(v_s_3620_, 9);
v_proofs_3631_ = lean_ctor_get(v_s_3620_, 10);
v_propagate_3632_ = lean_ctor_get(v_s_3620_, 11);
v_isSharedCheck_3641_ = !lean_is_exclusive(v_s_3620_);
if (v_isSharedCheck_3641_ == 0)
{
v___x_3634_ = v_s_3620_;
v_isShared_3635_ = v_isSharedCheck_3641_;
goto v_resetjp_3633_;
}
else
{
lean_inc(v_propagate_3632_);
lean_inc(v_proofs_3631_);
lean_inc(v_targets_3630_);
lean_inc(v_sources_3629_);
lean_inc(v_fixed_3628_);
lean_inc(v_zero_x3f_3627_);
lean_inc(v_cnstrPeers_3626_);
lean_inc(v_cnstrsOf_3625_);
lean_inc(v_cnstrs_3624_);
lean_inc(v_nodeMap_3623_);
lean_inc(v_nodes_3622_);
lean_inc(v_id_3621_);
lean_dec(v_s_3620_);
v___x_3634_ = lean_box(0);
v_isShared_3635_ = v_isSharedCheck_3641_;
goto v_resetjp_3633_;
}
v_resetjp_3633_:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3639_; 
v___x_3636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3636_, 0, v_u_3617_);
lean_ctor_set(v___x_3636_, 1, v___y_3618_);
v___x_3637_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_fixed_3628_, v_k_3619_, v___x_3636_);
if (v_isShared_3635_ == 0)
{
lean_ctor_set(v___x_3634_, 7, v___x_3637_);
v___x_3639_ = v___x_3634_;
goto v_reusejp_3638_;
}
else
{
lean_object* v_reuseFailAlloc_3640_; 
v_reuseFailAlloc_3640_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_3640_, 0, v_id_3621_);
lean_ctor_set(v_reuseFailAlloc_3640_, 1, v_nodes_3622_);
lean_ctor_set(v_reuseFailAlloc_3640_, 2, v_nodeMap_3623_);
lean_ctor_set(v_reuseFailAlloc_3640_, 3, v_cnstrs_3624_);
lean_ctor_set(v_reuseFailAlloc_3640_, 4, v_cnstrsOf_3625_);
lean_ctor_set(v_reuseFailAlloc_3640_, 5, v_cnstrPeers_3626_);
lean_ctor_set(v_reuseFailAlloc_3640_, 6, v_zero_x3f_3627_);
lean_ctor_set(v_reuseFailAlloc_3640_, 7, v___x_3637_);
lean_ctor_set(v_reuseFailAlloc_3640_, 8, v_sources_3629_);
lean_ctor_set(v_reuseFailAlloc_3640_, 9, v_targets_3630_);
lean_ctor_set(v_reuseFailAlloc_3640_, 10, v_proofs_3631_);
lean_ctor_set(v_reuseFailAlloc_3640_, 11, v_propagate_3632_);
v___x_3639_ = v_reuseFailAlloc_3640_;
goto v_reusejp_3638_;
}
v_reusejp_3638_:
{
return v___x_3639_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(lean_object* v_keys_3642_, lean_object* v_vals_3643_, lean_object* v_i_3644_, lean_object* v_k_3645_){
_start:
{
lean_object* v___x_3646_; uint8_t v___x_3647_; 
v___x_3646_ = lean_array_get_size(v_keys_3642_);
v___x_3647_ = lean_nat_dec_lt(v_i_3644_, v___x_3646_);
if (v___x_3647_ == 0)
{
lean_object* v___x_3648_; 
lean_dec(v_i_3644_);
v___x_3648_ = lean_box(0);
return v___x_3648_;
}
else
{
lean_object* v_k_x27_3649_; uint8_t v___x_3650_; 
v_k_x27_3649_ = lean_array_fget_borrowed(v_keys_3642_, v_i_3644_);
v___x_3650_ = lean_int_dec_eq(v_k_3645_, v_k_x27_3649_);
if (v___x_3650_ == 0)
{
lean_object* v___x_3651_; lean_object* v___x_3652_; 
v___x_3651_ = lean_unsigned_to_nat(1u);
v___x_3652_ = lean_nat_add(v_i_3644_, v___x_3651_);
lean_dec(v_i_3644_);
v_i_3644_ = v___x_3652_;
goto _start;
}
else
{
lean_object* v___x_3654_; lean_object* v___x_3655_; 
v___x_3654_ = lean_array_fget_borrowed(v_vals_3643_, v_i_3644_);
lean_dec(v_i_3644_);
lean_inc(v___x_3654_);
v___x_3655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3654_);
return v___x_3655_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_keys_3656_, lean_object* v_vals_3657_, lean_object* v_i_3658_, lean_object* v_k_3659_){
_start:
{
lean_object* v_res_3660_; 
v_res_3660_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3656_, v_vals_3657_, v_i_3658_, v_k_3659_);
lean_dec(v_k_3659_);
lean_dec_ref(v_vals_3657_);
lean_dec_ref(v_keys_3656_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(lean_object* v_x_3661_, size_t v_x_3662_, lean_object* v_x_3663_){
_start:
{
if (lean_ptr_tag(v_x_3661_) == 0)
{
lean_object* v_es_3664_; lean_object* v___x_3665_; size_t v___x_3666_; size_t v___x_3667_; lean_object* v_j_3668_; lean_object* v___x_3669_; 
v_es_3664_ = lean_ctor_get(v_x_3661_, 0);
v___x_3665_ = lean_box(2);
v___x_3666_ = ((size_t)31ULL);
v___x_3667_ = lean_usize_land(v_x_3662_, v___x_3666_);
v_j_3668_ = lean_usize_to_nat(v___x_3667_);
v___x_3669_ = lean_array_get_borrowed(v___x_3665_, v_es_3664_, v_j_3668_);
lean_dec(v_j_3668_);
switch(lean_obj_tag(v___x_3669_))
{
case 0:
{
lean_object* v_key_3670_; lean_object* v_val_3671_; uint8_t v___x_3672_; 
v_key_3670_ = lean_ctor_get(v___x_3669_, 0);
v_val_3671_ = lean_ctor_get(v___x_3669_, 1);
v___x_3672_ = lean_int_dec_eq(v_x_3663_, v_key_3670_);
if (v___x_3672_ == 0)
{
lean_object* v___x_3673_; 
v___x_3673_ = lean_box(0);
return v___x_3673_;
}
else
{
lean_object* v___x_3674_; 
lean_inc(v_val_3671_);
v___x_3674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3674_, 0, v_val_3671_);
return v___x_3674_;
}
}
case 1:
{
lean_object* v_node_3675_; size_t v___x_3676_; size_t v___x_3677_; 
v_node_3675_ = lean_ctor_get(v___x_3669_, 0);
v___x_3676_ = ((size_t)5ULL);
v___x_3677_ = lean_usize_shift_right(v_x_3662_, v___x_3676_);
v_x_3661_ = v_node_3675_;
v_x_3662_ = v___x_3677_;
goto _start;
}
default: 
{
lean_object* v___x_3679_; 
v___x_3679_ = lean_box(0);
return v___x_3679_;
}
}
}
else
{
lean_object* v_ks_3680_; lean_object* v_vs_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; 
v_ks_3680_ = lean_ctor_get(v_x_3661_, 0);
v_vs_3681_ = lean_ctor_get(v_x_3661_, 1);
v___x_3682_ = lean_unsigned_to_nat(0u);
v___x_3683_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_ks_3680_, v_vs_3681_, v___x_3682_, v_x_3663_);
return v___x_3683_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg___boxed(lean_object* v_x_3684_, lean_object* v_x_3685_, lean_object* v_x_3686_){
_start:
{
size_t v_x_12191__boxed_3687_; lean_object* v_res_3688_; 
v_x_12191__boxed_3687_ = lean_unbox_usize(v_x_3685_);
lean_dec(v_x_3685_);
v_res_3688_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3684_, v_x_12191__boxed_3687_, v_x_3686_);
lean_dec(v_x_3686_);
lean_dec_ref(v_x_3684_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(lean_object* v_x_3689_, lean_object* v_x_3690_){
_start:
{
uint64_t v___y_3692_; lean_object* v_intZero_3695_; uint8_t v_isNeg_3696_; 
v_intZero_3695_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3696_ = lean_int_dec_lt(v_x_3690_, v_intZero_3695_);
if (v_isNeg_3696_ == 0)
{
lean_object* v_a_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; uint64_t v___x_3700_; 
v_a_3697_ = lean_nat_abs(v_x_3690_);
v___x_3698_ = lean_unsigned_to_nat(2u);
v___x_3699_ = lean_nat_mul(v___x_3698_, v_a_3697_);
lean_dec(v_a_3697_);
v___x_3700_ = lean_uint64_of_nat(v___x_3699_);
lean_dec(v___x_3699_);
v___y_3692_ = v___x_3700_;
goto v___jp_3691_;
}
else
{
lean_object* v_abs_3701_; lean_object* v_one_3702_; lean_object* v_a_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; uint64_t v___x_3707_; 
v_abs_3701_ = lean_nat_abs(v_x_3690_);
v_one_3702_ = lean_unsigned_to_nat(1u);
v_a_3703_ = lean_nat_sub(v_abs_3701_, v_one_3702_);
lean_dec(v_abs_3701_);
v___x_3704_ = lean_unsigned_to_nat(2u);
v___x_3705_ = lean_nat_mul(v___x_3704_, v_a_3703_);
lean_dec(v_a_3703_);
v___x_3706_ = lean_nat_add(v___x_3705_, v_one_3702_);
lean_dec(v___x_3705_);
v___x_3707_ = lean_uint64_of_nat(v___x_3706_);
lean_dec(v___x_3706_);
v___y_3692_ = v___x_3707_;
goto v___jp_3691_;
}
v___jp_3691_:
{
size_t v___x_3693_; lean_object* v___x_3694_; 
v___x_3693_ = lean_uint64_to_usize(v___y_3692_);
v___x_3694_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3689_, v___x_3693_, v_x_3690_);
return v___x_3694_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg___boxed(lean_object* v_x_3708_, lean_object* v_x_3709_){
_start:
{
lean_object* v_res_3710_; 
v_res_3710_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3708_, v_x_3709_);
lean_dec(v_x_3709_);
lean_dec_ref(v_x_3708_);
return v_res_3710_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(lean_object* v_u_3711_, lean_object* v_as_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_){
_start:
{
if (!lean_is_scalar(v_as_3712_))
{
lean_object* v_head_3727_; lean_object* v_tail_3728_; lean_object* v___x_3729_; 
v_head_3727_ = lean_ctor_get(v_as_3712_, 0);
lean_inc(v_head_3727_);
v_tail_3728_ = lean_ctor_get(v_as_3712_, 1);
lean_inc(v_tail_3728_);
lean_dec_ref_known(v_as_3712_, 2);
lean_inc(v_u_3711_);
v___x_3729_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3711_, v_head_3727_, v___y_3713_, v___y_3714_, v___y_3715_, v___y_3716_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
if (lean_ptr_tag(v___x_3729_) == 0)
{
lean_dec_ref_known(v___x_3729_, 1);
v_as_3712_ = v_tail_3728_;
goto _start;
}
else
{
lean_dec(v_tail_3728_);
lean_dec(v_u_3711_);
return v___x_3729_;
}
}
else
{
lean_object* v___x_3725_; lean_object* v___x_3726_; 
lean_dec(v_u_3711_);
v___x_3725_ = lean_box(0);
v___x_3726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3726_, 0, v___x_3725_);
return v___x_3726_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1___boxed(lean_object* v_u_3731_, lean_object* v_as_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_){
_start:
{
lean_object* v_res_3745_; 
v_res_3745_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3731_, v_as_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_);
lean_dec(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec(v___y_3741_);
lean_dec_ref(v___y_3740_);
lean_dec(v___y_3739_);
lean_dec_ref(v___y_3738_);
lean_dec(v___y_3737_);
lean_dec_ref(v___y_3736_);
lean_dec(v___y_3735_);
lean_dec(v___y_3734_);
lean_dec(v___y_3733_);
return v_res_3745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(lean_object* v_u_3746_, lean_object* v_z_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_, lean_object* v_a_3750_, lean_object* v_a_3751_, lean_object* v_a_3752_, lean_object* v_a_3753_, lean_object* v_a_3754_, lean_object* v_a_3755_, lean_object* v_a_3756_, lean_object* v_a_3757_, lean_object* v_a_3758_){
_start:
{
lean_object* v___x_3760_; 
v___x_3760_ = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_3748_, v_a_3749_, v_a_3750_, v_a_3751_, v_a_3752_, v_a_3753_, v_a_3754_, v_a_3755_, v_a_3756_, v_a_3757_, v_a_3758_);
if (lean_ptr_tag(v___x_3760_) == 0)
{
lean_object* v_a_3761_; lean_object* v___x_3763_; uint8_t v_isShared_3764_; uint8_t v_isSharedCheck_3834_; 
v_a_3761_ = lean_ctor_get(v___x_3760_, 0);
v_isSharedCheck_3834_ = !lean_is_exclusive(v___x_3760_);
if (v_isSharedCheck_3834_ == 0)
{
v___x_3763_ = v___x_3760_;
v_isShared_3764_ = v_isSharedCheck_3834_;
goto v_resetjp_3762_;
}
else
{
lean_inc(v_a_3761_);
lean_dec(v___x_3760_);
v___x_3763_ = lean_box(0);
v_isShared_3764_ = v_isSharedCheck_3834_;
goto v_resetjp_3762_;
}
v_resetjp_3762_:
{
uint8_t v___x_3765_; 
v___x_3765_ = lean_unbox(v_a_3761_);
lean_dec(v_a_3761_);
if (v___x_3765_ == 0)
{
lean_object* v___x_3766_; lean_object* v___x_3768_; 
lean_dec(v_u_3746_);
v___x_3766_ = lean_box(0);
if (v_isShared_3764_ == 0)
{
lean_ctor_set(v___x_3763_, 0, v___x_3766_);
v___x_3768_ = v___x_3763_;
goto v_reusejp_3767_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v___x_3766_);
v___x_3768_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3767_;
}
v_reusejp_3767_:
{
return v___x_3768_;
}
}
else
{
lean_object* v___x_3770_; 
lean_del_object(v___x_3763_);
v___x_3770_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_3746_, v_z_3747_, v_a_3748_, v_a_3749_, v_a_3757_);
if (lean_ptr_tag(v___x_3770_) == 0)
{
lean_object* v_a_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3825_; 
v_a_3771_ = lean_ctor_get(v___x_3770_, 0);
v_isSharedCheck_3825_ = !lean_is_exclusive(v___x_3770_);
if (v_isSharedCheck_3825_ == 0)
{
v___x_3773_ = v___x_3770_;
v_isShared_3774_ = v_isSharedCheck_3825_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_a_3771_);
lean_dec(v___x_3770_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3825_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
if (lean_obj_tag(v_a_3771_) == 1)
{
lean_object* v_val_3775_; lean_object* v___x_3776_; 
lean_del_object(v___x_3773_);
v_val_3775_ = lean_ctor_get(v_a_3771_, 0);
lean_inc(v_val_3775_);
lean_dec_ref_known(v_a_3771_, 1);
v___x_3776_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_z_3747_, v_u_3746_, v_a_3748_, v_a_3749_, v_a_3757_);
if (lean_ptr_tag(v___x_3776_) == 0)
{
lean_object* v_a_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3812_; 
v_a_3777_ = lean_ctor_get(v___x_3776_, 0);
v_isSharedCheck_3812_ = !lean_is_exclusive(v___x_3776_);
if (v_isSharedCheck_3812_ == 0)
{
v___x_3779_ = v___x_3776_;
v_isShared_3780_ = v_isSharedCheck_3812_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_a_3777_);
lean_dec(v___x_3776_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3812_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
if (lean_obj_tag(v_a_3777_) == 1)
{
lean_object* v_val_3781_; lean_object* v___x_3782_; uint8_t v___x_3783_; 
v_val_3781_ = lean_ctor_get(v_a_3777_, 0);
lean_inc(v_val_3781_);
lean_dec_ref_known(v_a_3777_, 1);
v___x_3782_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_3775_, v_val_3781_);
v___x_3783_ = l_Lean_Meta_Grind_Order_Weight_isZero(v___x_3782_);
lean_dec_ref(v___x_3782_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; lean_object* v___x_3786_; 
lean_dec(v_val_3775_);
lean_dec(v_u_3746_);
v___x_3784_ = lean_box(0);
if (v_isShared_3780_ == 0)
{
lean_ctor_set(v___x_3779_, 0, v___x_3784_);
v___x_3786_ = v___x_3779_;
goto v_reusejp_3785_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v___x_3784_);
v___x_3786_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3785_;
}
v_reusejp_3785_:
{
return v___x_3786_;
}
}
else
{
lean_object* v___x_3788_; 
lean_del_object(v___x_3779_);
v___x_3788_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3748_, v_a_3749_, v_a_3757_);
if (lean_ptr_tag(v___x_3788_) == 0)
{
lean_object* v_a_3789_; lean_object* v_fixed_3790_; lean_object* v_k_3791_; lean_object* v___y_3793_; lean_object* v___x_3797_; 
v_a_3789_ = lean_ctor_get(v___x_3788_, 0);
lean_inc(v_a_3789_);
lean_dec_ref_known(v___x_3788_, 1);
v_fixed_3790_ = lean_ctor_get(v_a_3789_, 7);
lean_inc_ref(v_fixed_3790_);
lean_dec(v_a_3789_);
v_k_3791_ = lean_ctor_get(v_val_3775_, 0);
lean_inc(v_k_3791_);
lean_dec(v_val_3775_);
v___x_3797_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_fixed_3790_, v_k_3791_);
lean_dec_ref(v_fixed_3790_);
if (!lean_is_scalar(v___x_3797_))
{
lean_object* v_val_3799_; 
v_val_3799_ = lean_ctor_get(v___x_3797_, 0);
lean_inc(v_val_3799_);
lean_dec_ref_known(v___x_3797_, 1);
v___y_3793_ = v_val_3799_;
goto v___jp_3792_;
}
else
{
lean_object* v___x_3798_; 
v___x_3798_ = lean_box(0);
v___y_3793_ = v___x_3798_;
goto v___jp_3792_;
}
v___jp_3792_:
{
lean_object* v___f_3794_; lean_object* v___x_3795_; 
lean_inc(v___y_3793_);
lean_inc(v_u_3746_);
v___f_3794_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0), 4, 3);
lean_closure_set(v___f_3794_, 0, v_u_3746_);
lean_closure_set(v___f_3794_, 1, v___y_3793_);
lean_closure_set(v___f_3794_, 2, v_k_3791_);
v___x_3795_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3746_, v___y_3793_, v_a_3748_, v_a_3749_, v_a_3750_, v_a_3751_, v_a_3752_, v_a_3753_, v_a_3754_, v_a_3755_, v_a_3756_, v_a_3757_, v_a_3758_);
if (lean_ptr_tag(v___x_3795_) == 0)
{
lean_object* v___x_3796_; 
lean_dec_ref_known(v___x_3795_, 1);
v___x_3796_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_3794_, v_a_3748_, v_a_3749_);
return v___x_3796_;
}
else
{
lean_dec_ref(v___f_3794_);
return v___x_3795_;
}
}
}
else
{
lean_object* v_a_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3807_; 
lean_dec(v_val_3775_);
lean_dec(v_u_3746_);
v_a_3800_ = lean_ctor_get(v___x_3788_, 0);
v_isSharedCheck_3807_ = !lean_is_exclusive(v___x_3788_);
if (v_isSharedCheck_3807_ == 0)
{
v___x_3802_ = v___x_3788_;
v_isShared_3803_ = v_isSharedCheck_3807_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_a_3800_);
lean_dec(v___x_3788_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3807_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v___x_3805_; 
if (v_isShared_3803_ == 0)
{
v___x_3805_ = v___x_3802_;
goto v_reusejp_3804_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v_a_3800_);
v___x_3805_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3804_;
}
v_reusejp_3804_:
{
return v___x_3805_;
}
}
}
}
}
else
{
lean_object* v___x_3808_; lean_object* v___x_3810_; 
lean_dec(v_a_3777_);
lean_dec(v_val_3775_);
lean_dec(v_u_3746_);
v___x_3808_ = lean_box(0);
if (v_isShared_3780_ == 0)
{
lean_ctor_set(v___x_3779_, 0, v___x_3808_);
v___x_3810_ = v___x_3779_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v___x_3808_);
v___x_3810_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
return v___x_3810_;
}
}
}
}
else
{
lean_object* v_a_3813_; lean_object* v___x_3815_; uint8_t v_isShared_3816_; uint8_t v_isSharedCheck_3820_; 
lean_dec(v_val_3775_);
lean_dec(v_u_3746_);
v_a_3813_ = lean_ctor_get(v___x_3776_, 0);
v_isSharedCheck_3820_ = !lean_is_exclusive(v___x_3776_);
if (v_isSharedCheck_3820_ == 0)
{
v___x_3815_ = v___x_3776_;
v_isShared_3816_ = v_isSharedCheck_3820_;
goto v_resetjp_3814_;
}
else
{
lean_inc(v_a_3813_);
lean_dec(v___x_3776_);
v___x_3815_ = lean_box(0);
v_isShared_3816_ = v_isSharedCheck_3820_;
goto v_resetjp_3814_;
}
v_resetjp_3814_:
{
lean_object* v___x_3818_; 
if (v_isShared_3816_ == 0)
{
v___x_3818_ = v___x_3815_;
goto v_reusejp_3817_;
}
else
{
lean_object* v_reuseFailAlloc_3819_; 
v_reuseFailAlloc_3819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3819_, 0, v_a_3813_);
v___x_3818_ = v_reuseFailAlloc_3819_;
goto v_reusejp_3817_;
}
v_reusejp_3817_:
{
return v___x_3818_;
}
}
}
}
else
{
lean_object* v___x_3821_; lean_object* v___x_3823_; 
lean_dec(v_a_3771_);
lean_dec(v_u_3746_);
v___x_3821_ = lean_box(0);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 0, v___x_3821_);
v___x_3823_ = v___x_3773_;
goto v_reusejp_3822_;
}
else
{
lean_object* v_reuseFailAlloc_3824_; 
v_reuseFailAlloc_3824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3824_, 0, v___x_3821_);
v___x_3823_ = v_reuseFailAlloc_3824_;
goto v_reusejp_3822_;
}
v_reusejp_3822_:
{
return v___x_3823_;
}
}
}
}
else
{
lean_object* v_a_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3833_; 
lean_dec(v_u_3746_);
v_a_3826_ = lean_ctor_get(v___x_3770_, 0);
v_isSharedCheck_3833_ = !lean_is_exclusive(v___x_3770_);
if (v_isSharedCheck_3833_ == 0)
{
v___x_3828_ = v___x_3770_;
v_isShared_3829_ = v_isSharedCheck_3833_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_a_3826_);
lean_dec(v___x_3770_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3833_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v___x_3831_; 
if (v_isShared_3829_ == 0)
{
v___x_3831_ = v___x_3828_;
goto v_reusejp_3830_;
}
else
{
lean_object* v_reuseFailAlloc_3832_; 
v_reuseFailAlloc_3832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3832_, 0, v_a_3826_);
v___x_3831_ = v_reuseFailAlloc_3832_;
goto v_reusejp_3830_;
}
v_reusejp_3830_:
{
return v___x_3831_;
}
}
}
}
}
}
else
{
lean_object* v_a_3835_; lean_object* v___x_3837_; uint8_t v_isShared_3838_; uint8_t v_isSharedCheck_3842_; 
lean_dec(v_u_3746_);
v_a_3835_ = lean_ctor_get(v___x_3760_, 0);
v_isSharedCheck_3842_ = !lean_is_exclusive(v___x_3760_);
if (v_isSharedCheck_3842_ == 0)
{
v___x_3837_ = v___x_3760_;
v_isShared_3838_ = v_isSharedCheck_3842_;
goto v_resetjp_3836_;
}
else
{
lean_inc(v_a_3835_);
lean_dec(v___x_3760_);
v___x_3837_ = lean_box(0);
v_isShared_3838_ = v_isSharedCheck_3842_;
goto v_resetjp_3836_;
}
v_resetjp_3836_:
{
lean_object* v___x_3840_; 
if (v_isShared_3838_ == 0)
{
v___x_3840_ = v___x_3837_;
goto v_reusejp_3839_;
}
else
{
lean_object* v_reuseFailAlloc_3841_; 
v_reuseFailAlloc_3841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3841_, 0, v_a_3835_);
v___x_3840_ = v_reuseFailAlloc_3841_;
goto v_reusejp_3839_;
}
v_reusejp_3839_:
{
return v___x_3840_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___boxed(lean_object* v_u_3843_, lean_object* v_z_3844_, lean_object* v_a_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_){
_start:
{
lean_object* v_res_3857_; 
v_res_3857_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_3843_, v_z_3844_, v_a_3845_, v_a_3846_, v_a_3847_, v_a_3848_, v_a_3849_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_);
lean_dec(v_a_3855_);
lean_dec_ref(v_a_3854_);
lean_dec(v_a_3853_);
lean_dec_ref(v_a_3852_);
lean_dec(v_a_3851_);
lean_dec_ref(v_a_3850_);
lean_dec(v_a_3849_);
lean_dec_ref(v_a_3848_);
lean_dec(v_a_3847_);
lean_dec(v_a_3846_);
lean_dec(v_a_3845_);
lean_dec(v_z_3844_);
return v_res_3857_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0(lean_object* v_00_u03b2_3858_, lean_object* v_x_3859_, lean_object* v_x_3860_, lean_object* v_x_3861_){
_start:
{
lean_object* v___x_3862_; 
v___x_3862_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_x_3859_, v_x_3860_, v_x_3861_);
return v___x_3862_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(lean_object* v_00_u03b2_3863_, lean_object* v_x_3864_, lean_object* v_x_3865_){
_start:
{
lean_object* v___x_3866_; 
v___x_3866_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3864_, v_x_3865_);
return v___x_3866_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___boxed(lean_object* v_00_u03b2_3867_, lean_object* v_x_3868_, lean_object* v_x_3869_){
_start:
{
lean_object* v_res_3870_; 
v_res_3870_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(v_00_u03b2_3867_, v_x_3868_, v_x_3869_);
lean_dec(v_x_3869_);
lean_dec_ref(v_x_3868_);
return v_res_3870_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(lean_object* v_00_u03b2_3871_, lean_object* v_x_3872_, size_t v_x_3873_, size_t v_x_3874_, lean_object* v_x_3875_, lean_object* v_x_3876_){
_start:
{
lean_object* v___x_3877_; 
v___x_3877_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3872_, v_x_3873_, v_x_3874_, v_x_3875_, v_x_3876_);
return v___x_3877_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3878_, lean_object* v_x_3879_, lean_object* v_x_3880_, lean_object* v_x_3881_, lean_object* v_x_3882_, lean_object* v_x_3883_){
_start:
{
size_t v_x_12503__boxed_3884_; size_t v_x_12504__boxed_3885_; lean_object* v_res_3886_; 
v_x_12503__boxed_3884_ = lean_unbox_usize(v_x_3880_);
lean_dec(v_x_3880_);
v_x_12504__boxed_3885_ = lean_unbox_usize(v_x_3881_);
lean_dec(v_x_3881_);
v_res_3886_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(v_00_u03b2_3878_, v_x_3879_, v_x_12503__boxed_3884_, v_x_12504__boxed_3885_, v_x_3882_, v_x_3883_);
return v_res_3886_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(lean_object* v_00_u03b2_3887_, lean_object* v_x_3888_, size_t v_x_3889_, lean_object* v_x_3890_){
_start:
{
lean_object* v___x_3891_; 
v___x_3891_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3888_, v_x_3889_, v_x_3890_);
return v___x_3891_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___boxed(lean_object* v_00_u03b2_3892_, lean_object* v_x_3893_, lean_object* v_x_3894_, lean_object* v_x_3895_){
_start:
{
size_t v_x_12520__boxed_3896_; lean_object* v_res_3897_; 
v_x_12520__boxed_3896_ = lean_unbox_usize(v_x_3894_);
lean_dec(v_x_3894_);
v_res_3897_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(v_00_u03b2_3892_, v_x_3893_, v_x_12520__boxed_3896_, v_x_3895_);
lean_dec(v_x_3895_);
lean_dec_ref(v_x_3893_);
return v_res_3897_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3898_, lean_object* v_n_3899_, lean_object* v_k_3900_, lean_object* v_v_3901_){
_start:
{
lean_object* v___x_3902_; 
v___x_3902_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v_n_3899_, v_k_3900_, v_v_3901_);
return v___x_3902_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3903_, size_t v_depth_3904_, lean_object* v_keys_3905_, lean_object* v_vals_3906_, lean_object* v_heq_3907_, lean_object* v_i_3908_, lean_object* v_entries_3909_){
_start:
{
lean_object* v___x_3910_; 
v___x_3910_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_3904_, v_keys_3905_, v_vals_3906_, v_i_3908_, v_entries_3909_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3911_, lean_object* v_depth_3912_, lean_object* v_keys_3913_, lean_object* v_vals_3914_, lean_object* v_heq_3915_, lean_object* v_i_3916_, lean_object* v_entries_3917_){
_start:
{
size_t v_depth_boxed_3918_; lean_object* v_res_3919_; 
v_depth_boxed_3918_ = lean_unbox_usize(v_depth_3912_);
lean_dec(v_depth_3912_);
v_res_3919_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(v_00_u03b2_3911_, v_depth_boxed_3918_, v_keys_3913_, v_vals_3914_, v_heq_3915_, v_i_3916_, v_entries_3917_);
lean_dec_ref(v_vals_3914_);
lean_dec_ref(v_keys_3913_);
return v_res_3919_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_3920_, lean_object* v_keys_3921_, lean_object* v_vals_3922_, lean_object* v_heq_3923_, lean_object* v_i_3924_, lean_object* v_k_3925_){
_start:
{
lean_object* v___x_3926_; 
v___x_3926_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3921_, v_vals_3922_, v_i_3924_, v_k_3925_);
return v___x_3926_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3927_, lean_object* v_keys_3928_, lean_object* v_vals_3929_, lean_object* v_heq_3930_, lean_object* v_i_3931_, lean_object* v_k_3932_){
_start:
{
lean_object* v_res_3933_; 
v_res_3933_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(v_00_u03b2_3927_, v_keys_3928_, v_vals_3929_, v_heq_3930_, v_i_3931_, v_k_3932_);
lean_dec(v_k_3932_);
lean_dec_ref(v_vals_3929_);
lean_dec_ref(v_keys_3928_);
return v_res_3933_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3934_, lean_object* v_x_3935_, lean_object* v_x_3936_, lean_object* v_x_3937_, lean_object* v_x_3938_){
_start:
{
lean_object* v___x_3939_; 
v___x_3939_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_x_3935_, v_x_3936_, v_x_3937_, v_x_3938_);
return v___x_3939_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(lean_object* v_val_3940_, lean_object* v_k_3941_, lean_object* v_u_3942_, lean_object* v_as_x27_3943_, lean_object* v_b_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_, lean_object* v___y_3955_){
_start:
{
if (!lean_is_scalar(v_as_x27_3943_))
{
lean_object* v_head_3958_; lean_object* v_tail_3959_; lean_object* v___x_3960_; uint8_t v___x_3961_; 
v_head_3958_ = lean_ctor_get(v_as_x27_3943_, 0);
v_tail_3959_ = lean_ctor_get(v_as_x27_3943_, 1);
v___x_3960_ = lean_box(0);
v___x_3961_ = lean_nat_dec_eq(v_head_3958_, v_val_3940_);
if (v___x_3961_ == 0)
{
lean_object* v___x_3962_; 
v___x_3962_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_val_3940_, v_head_3958_, v___y_3945_, v___y_3946_, v___y_3954_);
if (lean_ptr_tag(v___x_3962_) == 0)
{
lean_object* v_a_3963_; 
v_a_3963_ = lean_ctor_get(v___x_3962_, 0);
lean_inc(v_a_3963_);
lean_dec_ref_known(v___x_3962_, 1);
if (lean_obj_tag(v_a_3963_) == 1)
{
lean_object* v_val_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; 
v_val_3964_ = lean_ctor_get(v_a_3963_, 0);
lean_inc(v_val_3964_);
lean_dec_ref_known(v_a_3963_, 1);
v___x_3965_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_3941_, v_val_3964_);
lean_inc(v_head_3958_);
lean_inc(v_u_3942_);
v___x_3966_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3942_, v_head_3958_, v___x_3965_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_);
lean_dec_ref(v___x_3965_);
if (lean_ptr_tag(v___x_3966_) == 0)
{
lean_dec_ref_known(v___x_3966_, 1);
v_as_x27_3943_ = v_tail_3959_;
v_b_3944_ = v___x_3960_;
goto _start;
}
else
{
lean_dec(v_u_3942_);
return v___x_3966_;
}
}
else
{
lean_dec(v_a_3963_);
v_as_x27_3943_ = v_tail_3959_;
v_b_3944_ = v___x_3960_;
goto _start;
}
}
else
{
lean_object* v_a_3969_; lean_object* v___x_3971_; uint8_t v_isShared_3972_; uint8_t v_isSharedCheck_3976_; 
lean_dec(v_u_3942_);
v_a_3969_ = lean_ctor_get(v___x_3962_, 0);
v_isSharedCheck_3976_ = !lean_is_exclusive(v___x_3962_);
if (v_isSharedCheck_3976_ == 0)
{
v___x_3971_ = v___x_3962_;
v_isShared_3972_ = v_isSharedCheck_3976_;
goto v_resetjp_3970_;
}
else
{
lean_inc(v_a_3969_);
lean_dec(v___x_3962_);
v___x_3971_ = lean_box(0);
v_isShared_3972_ = v_isSharedCheck_3976_;
goto v_resetjp_3970_;
}
v_resetjp_3970_:
{
lean_object* v___x_3974_; 
if (v_isShared_3972_ == 0)
{
v___x_3974_ = v___x_3971_;
goto v_reusejp_3973_;
}
else
{
lean_object* v_reuseFailAlloc_3975_; 
v_reuseFailAlloc_3975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3975_, 0, v_a_3969_);
v___x_3974_ = v_reuseFailAlloc_3975_;
goto v_reusejp_3973_;
}
v_reusejp_3973_:
{
return v___x_3974_;
}
}
}
}
else
{
v_as_x27_3943_ = v_tail_3959_;
v_b_3944_ = v___x_3960_;
goto _start;
}
}
else
{
lean_object* v___x_3957_; 
lean_dec(v_u_3942_);
v___x_3957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3957_, 0, v_b_3944_);
return v___x_3957_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_val_3978_ = _args[0];
lean_object* v_k_3979_ = _args[1];
lean_object* v_u_3980_ = _args[2];
lean_object* v_as_x27_3981_ = _args[3];
lean_object* v_b_3982_ = _args[4];
lean_object* v___y_3983_ = _args[5];
lean_object* v___y_3984_ = _args[6];
lean_object* v___y_3985_ = _args[7];
lean_object* v___y_3986_ = _args[8];
lean_object* v___y_3987_ = _args[9];
lean_object* v___y_3988_ = _args[10];
lean_object* v___y_3989_ = _args[11];
lean_object* v___y_3990_ = _args[12];
lean_object* v___y_3991_ = _args[13];
lean_object* v___y_3992_ = _args[14];
lean_object* v___y_3993_ = _args[15];
lean_object* v___y_3994_ = _args[16];
_start:
{
lean_object* v_res_3995_; 
v_res_3995_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_3978_, v_k_3979_, v_u_3980_, v_as_x27_3981_, v_b_3982_, v___y_3983_, v___y_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_, v___y_3991_, v___y_3992_, v___y_3993_);
lean_dec(v___y_3993_);
lean_dec_ref(v___y_3992_);
lean_dec(v___y_3991_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3989_);
lean_dec_ref(v___y_3988_);
lean_dec(v___y_3987_);
lean_dec_ref(v___y_3986_);
lean_dec(v___y_3985_);
lean_dec(v___y_3984_);
lean_dec(v___y_3983_);
lean_dec(v_as_x27_3981_);
lean_dec_ref(v_k_3979_);
lean_dec(v_val_3978_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(lean_object* v_val_3996_, lean_object* v_k_3997_, lean_object* v_v_3998_, lean_object* v_as_x27_3999_, lean_object* v_b_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_){
_start:
{
if (!lean_is_scalar(v_as_x27_3999_))
{
lean_object* v_head_4014_; lean_object* v_tail_4015_; lean_object* v___x_4016_; uint8_t v___x_4017_; 
v_head_4014_ = lean_ctor_get(v_as_x27_3999_, 0);
v_tail_4015_ = lean_ctor_get(v_as_x27_3999_, 1);
v___x_4016_ = lean_box(0);
v___x_4017_ = lean_nat_dec_eq(v_head_4014_, v_val_3996_);
if (v___x_4017_ == 0)
{
lean_object* v___x_4018_; 
v___x_4018_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_head_4014_, v_val_3996_, v___y_4001_, v___y_4002_, v___y_4010_);
if (lean_ptr_tag(v___x_4018_) == 0)
{
lean_object* v_a_4019_; 
v_a_4019_ = lean_ctor_get(v___x_4018_, 0);
lean_inc(v_a_4019_);
lean_dec_ref_known(v___x_4018_, 1);
if (lean_obj_tag(v_a_4019_) == 1)
{
lean_object* v_val_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; 
v_val_4020_ = lean_ctor_get(v_a_4019_, 0);
lean_inc(v_val_4020_);
lean_dec_ref_known(v_a_4019_, 1);
lean_inc_ref(v_k_3997_);
v___x_4021_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_4020_, v_k_3997_);
lean_dec(v_val_4020_);
lean_inc(v_v_3998_);
lean_inc(v_head_4014_);
v___x_4022_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_head_4014_, v_v_3998_, v___x_4021_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_);
lean_dec_ref(v___x_4021_);
if (lean_ptr_tag(v___x_4022_) == 0)
{
lean_dec_ref_known(v___x_4022_, 1);
v_as_x27_3999_ = v_tail_4015_;
v_b_4000_ = v___x_4016_;
goto _start;
}
else
{
lean_dec(v_v_3998_);
lean_dec_ref(v_k_3997_);
return v___x_4022_;
}
}
else
{
lean_dec(v_a_4019_);
v_as_x27_3999_ = v_tail_4015_;
v_b_4000_ = v___x_4016_;
goto _start;
}
}
else
{
lean_object* v_a_4025_; lean_object* v___x_4027_; uint8_t v_isShared_4028_; uint8_t v_isSharedCheck_4032_; 
lean_dec(v_v_3998_);
lean_dec_ref(v_k_3997_);
v_a_4025_ = lean_ctor_get(v___x_4018_, 0);
v_isSharedCheck_4032_ = !lean_is_exclusive(v___x_4018_);
if (v_isSharedCheck_4032_ == 0)
{
v___x_4027_ = v___x_4018_;
v_isShared_4028_ = v_isSharedCheck_4032_;
goto v_resetjp_4026_;
}
else
{
lean_inc(v_a_4025_);
lean_dec(v___x_4018_);
v___x_4027_ = lean_box(0);
v_isShared_4028_ = v_isSharedCheck_4032_;
goto v_resetjp_4026_;
}
v_resetjp_4026_:
{
lean_object* v___x_4030_; 
if (v_isShared_4028_ == 0)
{
v___x_4030_ = v___x_4027_;
goto v_reusejp_4029_;
}
else
{
lean_object* v_reuseFailAlloc_4031_; 
v_reuseFailAlloc_4031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4031_, 0, v_a_4025_);
v___x_4030_ = v_reuseFailAlloc_4031_;
goto v_reusejp_4029_;
}
v_reusejp_4029_:
{
return v___x_4030_;
}
}
}
}
else
{
v_as_x27_3999_ = v_tail_4015_;
v_b_4000_ = v___x_4016_;
goto _start;
}
}
else
{
lean_object* v___x_4013_; 
lean_dec(v_v_3998_);
lean_dec_ref(v_k_3997_);
v___x_4013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4013_, 0, v_b_4000_);
return v___x_4013_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_val_4034_ = _args[0];
lean_object* v_k_4035_ = _args[1];
lean_object* v_v_4036_ = _args[2];
lean_object* v_as_x27_4037_ = _args[3];
lean_object* v_b_4038_ = _args[4];
lean_object* v___y_4039_ = _args[5];
lean_object* v___y_4040_ = _args[6];
lean_object* v___y_4041_ = _args[7];
lean_object* v___y_4042_ = _args[8];
lean_object* v___y_4043_ = _args[9];
lean_object* v___y_4044_ = _args[10];
lean_object* v___y_4045_ = _args[11];
lean_object* v___y_4046_ = _args[12];
lean_object* v___y_4047_ = _args[13];
lean_object* v___y_4048_ = _args[14];
lean_object* v___y_4049_ = _args[15];
lean_object* v___y_4050_ = _args[16];
_start:
{
lean_object* v_res_4051_; 
v_res_4051_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4034_, v_k_4035_, v_v_4036_, v_as_x27_4037_, v_b_4038_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_);
lean_dec(v___y_4049_);
lean_dec_ref(v___y_4048_);
lean_dec(v___y_4047_);
lean_dec_ref(v___y_4046_);
lean_dec(v___y_4045_);
lean_dec_ref(v___y_4044_);
lean_dec(v___y_4043_);
lean_dec_ref(v___y_4042_);
lean_dec(v___y_4041_);
lean_dec(v___y_4040_);
lean_dec(v___y_4039_);
lean_dec(v_as_x27_4037_);
lean_dec(v_val_4034_);
return v_res_4051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(lean_object* v_u_4052_, lean_object* v_v_4053_, lean_object* v_k_4054_, lean_object* v_a_4055_, lean_object* v_a_4056_, lean_object* v_a_4057_, lean_object* v_a_4058_, lean_object* v_a_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_){
_start:
{
lean_object* v___x_4067_; lean_object* v___x_4068_; 
v___x_4067_ = lean_box(0);
v___x_4068_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4055_, v_a_4056_, v_a_4064_);
if (lean_ptr_tag(v___x_4068_) == 0)
{
lean_object* v_a_4069_; lean_object* v___x_4071_; uint8_t v_isShared_4072_; uint8_t v_isSharedCheck_4109_; 
v_a_4069_ = lean_ctor_get(v___x_4068_, 0);
v_isSharedCheck_4109_ = !lean_is_exclusive(v___x_4068_);
if (v_isSharedCheck_4109_ == 0)
{
v___x_4071_ = v___x_4068_;
v_isShared_4072_ = v_isSharedCheck_4109_;
goto v_resetjp_4070_;
}
else
{
lean_inc(v_a_4069_);
lean_dec(v___x_4068_);
v___x_4071_ = lean_box(0);
v_isShared_4072_ = v_isSharedCheck_4109_;
goto v_resetjp_4070_;
}
v_resetjp_4070_:
{
lean_object* v_zero_x3f_4073_; 
v_zero_x3f_4073_ = lean_ctor_get(v_a_4069_, 6);
lean_inc(v_zero_x3f_4073_);
if (lean_obj_tag(v_zero_x3f_4073_) == 1)
{
lean_object* v_cnstrPeers_4074_; lean_object* v_val_4075_; lean_object* v___y_4077_; lean_object* v___y_4082_; uint8_t v___x_4086_; 
v_cnstrPeers_4074_ = lean_ctor_get(v_a_4069_, 5);
lean_inc_ref(v_cnstrPeers_4074_);
lean_dec(v_a_4069_);
v_val_4075_ = lean_ctor_get(v_zero_x3f_4073_, 0);
lean_inc(v_val_4075_);
lean_dec_ref_known(v_zero_x3f_4073_, 1);
v___x_4086_ = lean_nat_dec_eq(v_u_4052_, v_v_4053_);
if (v___x_4086_ == 0)
{
uint8_t v___x_4087_; 
v___x_4087_ = lean_nat_dec_eq(v_v_4053_, v_val_4075_);
if (v___x_4087_ == 0)
{
uint8_t v___x_4088_; 
v___x_4088_ = lean_nat_dec_eq(v_u_4052_, v_val_4075_);
lean_dec(v_u_4052_);
if (v___x_4088_ == 0)
{
lean_object* v___x_4089_; lean_object* v___x_4091_; 
lean_dec(v_val_4075_);
lean_dec_ref(v_cnstrPeers_4074_);
lean_dec_ref(v_k_4054_);
lean_dec(v_v_4053_);
v___x_4089_ = lean_box(0);
if (v_isShared_4072_ == 0)
{
lean_ctor_set(v___x_4071_, 0, v___x_4089_);
v___x_4091_ = v___x_4071_;
goto v_reusejp_4090_;
}
else
{
lean_object* v_reuseFailAlloc_4092_; 
v_reuseFailAlloc_4092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4092_, 0, v___x_4089_);
v___x_4091_ = v_reuseFailAlloc_4092_;
goto v_reusejp_4090_;
}
v_reusejp_4090_:
{
return v___x_4091_;
}
}
else
{
lean_object* v_size_4093_; uint8_t v___x_4094_; 
lean_del_object(v___x_4071_);
v_size_4093_ = lean_ctor_get(v_cnstrPeers_4074_, 2);
v___x_4094_ = lean_nat_dec_lt(v_v_4053_, v_size_4093_);
if (v___x_4094_ == 0)
{
lean_object* v___x_4095_; 
lean_dec_ref(v_cnstrPeers_4074_);
v___x_4095_ = l_outOfBounds___redArg(v___x_4067_);
v___y_4082_ = v___x_4095_;
goto v___jp_4081_;
}
else
{
lean_object* v___x_4096_; 
v___x_4096_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4067_, v_cnstrPeers_4074_, v_v_4053_);
lean_dec_ref(v_cnstrPeers_4074_);
v___y_4082_ = v___x_4096_;
goto v___jp_4081_;
}
}
}
else
{
lean_object* v_size_4097_; uint8_t v___x_4098_; 
lean_del_object(v___x_4071_);
lean_dec(v_v_4053_);
v_size_4097_ = lean_ctor_get(v_cnstrPeers_4074_, 2);
v___x_4098_ = lean_nat_dec_lt(v_u_4052_, v_size_4097_);
if (v___x_4098_ == 0)
{
lean_object* v___x_4099_; 
lean_dec_ref(v_cnstrPeers_4074_);
v___x_4099_ = l_outOfBounds___redArg(v___x_4067_);
v___y_4077_ = v___x_4099_;
goto v___jp_4076_;
}
else
{
lean_object* v___x_4100_; 
v___x_4100_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4067_, v_cnstrPeers_4074_, v_u_4052_);
lean_dec_ref(v_cnstrPeers_4074_);
v___y_4077_ = v___x_4100_;
goto v___jp_4076_;
}
}
}
else
{
lean_object* v___x_4101_; lean_object* v___x_4103_; 
lean_dec(v_val_4075_);
lean_dec_ref(v_cnstrPeers_4074_);
lean_dec_ref(v_k_4054_);
lean_dec(v_v_4053_);
lean_dec(v_u_4052_);
v___x_4101_ = lean_box(0);
if (v_isShared_4072_ == 0)
{
lean_ctor_set(v___x_4071_, 0, v___x_4101_);
v___x_4103_ = v___x_4071_;
goto v_reusejp_4102_;
}
else
{
lean_object* v_reuseFailAlloc_4104_; 
v_reuseFailAlloc_4104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4104_, 0, v___x_4101_);
v___x_4103_ = v_reuseFailAlloc_4104_;
goto v_reusejp_4102_;
}
v_reusejp_4102_:
{
return v___x_4103_;
}
}
v___jp_4076_:
{
lean_object* v___x_4078_; lean_object* v___x_4079_; 
v___x_4078_ = lean_box(0);
lean_inc(v_u_4052_);
v___x_4079_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_4075_, v_k_4054_, v_u_4052_, v___y_4077_, v___x_4078_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_);
lean_dec(v___y_4077_);
lean_dec_ref(v_k_4054_);
if (lean_ptr_tag(v___x_4079_) == 0)
{
lean_object* v___x_4080_; 
lean_dec_ref_known(v___x_4079_, 1);
v___x_4080_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_4052_, v_val_4075_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_);
lean_dec(v_val_4075_);
return v___x_4080_;
}
else
{
lean_dec(v_val_4075_);
lean_dec(v_u_4052_);
return v___x_4079_;
}
}
v___jp_4081_:
{
lean_object* v___x_4083_; lean_object* v___x_4084_; 
v___x_4083_ = lean_box(0);
lean_inc(v_v_4053_);
v___x_4084_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4075_, v_k_4054_, v_v_4053_, v___y_4082_, v___x_4083_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_);
lean_dec(v___y_4082_);
if (lean_ptr_tag(v___x_4084_) == 0)
{
lean_object* v___x_4085_; 
lean_dec_ref_known(v___x_4084_, 1);
v___x_4085_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_v_4053_, v_val_4075_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_);
lean_dec(v_val_4075_);
return v___x_4085_;
}
else
{
lean_dec(v_val_4075_);
lean_dec(v_v_4053_);
return v___x_4084_;
}
}
}
else
{
lean_object* v___x_4105_; lean_object* v___x_4107_; 
lean_dec(v_zero_x3f_4073_);
lean_dec(v_a_4069_);
lean_dec_ref(v_k_4054_);
lean_dec(v_v_4053_);
lean_dec(v_u_4052_);
v___x_4105_ = lean_box(0);
if (v_isShared_4072_ == 0)
{
lean_ctor_set(v___x_4071_, 0, v___x_4105_);
v___x_4107_ = v___x_4071_;
goto v_reusejp_4106_;
}
else
{
lean_object* v_reuseFailAlloc_4108_; 
v_reuseFailAlloc_4108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4108_, 0, v___x_4105_);
v___x_4107_ = v_reuseFailAlloc_4108_;
goto v_reusejp_4106_;
}
v_reusejp_4106_:
{
return v___x_4107_;
}
}
}
}
else
{
lean_object* v_a_4110_; lean_object* v___x_4112_; uint8_t v_isShared_4113_; uint8_t v_isSharedCheck_4117_; 
lean_dec_ref(v_k_4054_);
lean_dec(v_v_4053_);
lean_dec(v_u_4052_);
v_a_4110_ = lean_ctor_get(v___x_4068_, 0);
v_isSharedCheck_4117_ = !lean_is_exclusive(v___x_4068_);
if (v_isSharedCheck_4117_ == 0)
{
v___x_4112_ = v___x_4068_;
v_isShared_4113_ = v_isSharedCheck_4117_;
goto v_resetjp_4111_;
}
else
{
lean_inc(v_a_4110_);
lean_dec(v___x_4068_);
v___x_4112_ = lean_box(0);
v_isShared_4113_ = v_isSharedCheck_4117_;
goto v_resetjp_4111_;
}
v_resetjp_4111_:
{
lean_object* v___x_4115_; 
if (v_isShared_4113_ == 0)
{
v___x_4115_ = v___x_4112_;
goto v_reusejp_4114_;
}
else
{
lean_object* v_reuseFailAlloc_4116_; 
v_reuseFailAlloc_4116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4116_, 0, v_a_4110_);
v___x_4115_ = v_reuseFailAlloc_4116_;
goto v_reusejp_4114_;
}
v_reusejp_4114_:
{
return v___x_4115_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero___boxed(lean_object* v_u_4118_, lean_object* v_v_4119_, lean_object* v_k_4120_, lean_object* v_a_4121_, lean_object* v_a_4122_, lean_object* v_a_4123_, lean_object* v_a_4124_, lean_object* v_a_4125_, lean_object* v_a_4126_, lean_object* v_a_4127_, lean_object* v_a_4128_, lean_object* v_a_4129_, lean_object* v_a_4130_, lean_object* v_a_4131_, lean_object* v_a_4132_){
_start:
{
lean_object* v_res_4133_; 
v_res_4133_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_4118_, v_v_4119_, v_k_4120_, v_a_4121_, v_a_4122_, v_a_4123_, v_a_4124_, v_a_4125_, v_a_4126_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_, v_a_4131_);
lean_dec(v_a_4131_);
lean_dec_ref(v_a_4130_);
lean_dec(v_a_4129_);
lean_dec_ref(v_a_4128_);
lean_dec(v_a_4127_);
lean_dec_ref(v_a_4126_);
lean_dec(v_a_4125_);
lean_dec_ref(v_a_4124_);
lean_dec(v_a_4123_);
lean_dec(v_a_4122_);
lean_dec(v_a_4121_);
return v_res_4133_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(lean_object* v_val_4134_, lean_object* v_k_4135_, lean_object* v_u_4136_, lean_object* v_as_4137_, lean_object* v_as_x27_4138_, lean_object* v_b_4139_, lean_object* v_a_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_){
_start:
{
lean_object* v___x_4153_; 
v___x_4153_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_4134_, v_k_4135_, v_u_4136_, v_as_x27_4138_, v_b_4139_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_);
return v___x_4153_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___boxed(lean_object** _args){
lean_object* v_val_4154_ = _args[0];
lean_object* v_k_4155_ = _args[1];
lean_object* v_u_4156_ = _args[2];
lean_object* v_as_4157_ = _args[3];
lean_object* v_as_x27_4158_ = _args[4];
lean_object* v_b_4159_ = _args[5];
lean_object* v_a_4160_ = _args[6];
lean_object* v___y_4161_ = _args[7];
lean_object* v___y_4162_ = _args[8];
lean_object* v___y_4163_ = _args[9];
lean_object* v___y_4164_ = _args[10];
lean_object* v___y_4165_ = _args[11];
lean_object* v___y_4166_ = _args[12];
lean_object* v___y_4167_ = _args[13];
lean_object* v___y_4168_ = _args[14];
lean_object* v___y_4169_ = _args[15];
lean_object* v___y_4170_ = _args[16];
lean_object* v___y_4171_ = _args[17];
lean_object* v___y_4172_ = _args[18];
_start:
{
lean_object* v_res_4173_; 
v_res_4173_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(v_val_4154_, v_k_4155_, v_u_4156_, v_as_4157_, v_as_x27_4158_, v_b_4159_, v_a_4160_, v___y_4161_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_, v___y_4166_, v___y_4167_, v___y_4168_, v___y_4169_, v___y_4170_, v___y_4171_);
lean_dec(v___y_4171_);
lean_dec_ref(v___y_4170_);
lean_dec(v___y_4169_);
lean_dec_ref(v___y_4168_);
lean_dec(v___y_4167_);
lean_dec_ref(v___y_4166_);
lean_dec(v___y_4165_);
lean_dec_ref(v___y_4164_);
lean_dec(v___y_4163_);
lean_dec(v___y_4162_);
lean_dec(v___y_4161_);
lean_dec(v_as_x27_4158_);
lean_dec(v_as_4157_);
lean_dec_ref(v_k_4155_);
lean_dec(v_val_4154_);
return v_res_4173_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(lean_object* v_val_4174_, lean_object* v_k_4175_, lean_object* v_v_4176_, lean_object* v_as_4177_, lean_object* v_as_x27_4178_, lean_object* v_b_4179_, lean_object* v_a_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_){
_start:
{
lean_object* v___x_4193_; 
v___x_4193_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4174_, v_k_4175_, v_v_4176_, v_as_x27_4178_, v_b_4179_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_);
return v___x_4193_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___boxed(lean_object** _args){
lean_object* v_val_4194_ = _args[0];
lean_object* v_k_4195_ = _args[1];
lean_object* v_v_4196_ = _args[2];
lean_object* v_as_4197_ = _args[3];
lean_object* v_as_x27_4198_ = _args[4];
lean_object* v_b_4199_ = _args[5];
lean_object* v_a_4200_ = _args[6];
lean_object* v___y_4201_ = _args[7];
lean_object* v___y_4202_ = _args[8];
lean_object* v___y_4203_ = _args[9];
lean_object* v___y_4204_ = _args[10];
lean_object* v___y_4205_ = _args[11];
lean_object* v___y_4206_ = _args[12];
lean_object* v___y_4207_ = _args[13];
lean_object* v___y_4208_ = _args[14];
lean_object* v___y_4209_ = _args[15];
lean_object* v___y_4210_ = _args[16];
lean_object* v___y_4211_ = _args[17];
lean_object* v___y_4212_ = _args[18];
_start:
{
lean_object* v_res_4213_; 
v_res_4213_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(v_val_4194_, v_k_4195_, v_v_4196_, v_as_4197_, v_as_x27_4198_, v_b_4199_, v_a_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_, v___y_4211_);
lean_dec(v___y_4211_);
lean_dec_ref(v___y_4210_);
lean_dec(v___y_4209_);
lean_dec_ref(v___y_4208_);
lean_dec(v___y_4207_);
lean_dec_ref(v___y_4206_);
lean_dec(v___y_4205_);
lean_dec_ref(v___y_4204_);
lean_dec(v___y_4203_);
lean_dec(v___y_4202_);
lean_dec(v___y_4201_);
lean_dec(v_as_x27_4198_);
lean_dec(v_as_4197_);
lean_dec(v_val_4194_);
return v_res_4213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(lean_object* v_u_4214_, lean_object* v_v_4215_, lean_object* v_k_4216_, lean_object* v_w_4217_, lean_object* v_a_4218_, lean_object* v_a_4219_, lean_object* v_a_4220_, lean_object* v_a_4221_, lean_object* v_a_4222_, lean_object* v_a_4223_, lean_object* v_a_4224_, lean_object* v_a_4225_, lean_object* v_a_4226_, lean_object* v_a_4227_, lean_object* v_a_4228_){
_start:
{
lean_object* v___x_4230_; 
v___x_4230_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_4214_, v_v_4215_, v_k_4216_, v_a_4218_, v_a_4219_, v_a_4227_);
if (lean_ptr_tag(v___x_4230_) == 0)
{
lean_object* v_a_4231_; lean_object* v___x_4233_; uint8_t v_isShared_4234_; uint8_t v_isSharedCheck_4254_; 
v_a_4231_ = lean_ctor_get(v___x_4230_, 0);
v_isSharedCheck_4254_ = !lean_is_exclusive(v___x_4230_);
if (v_isSharedCheck_4254_ == 0)
{
v___x_4233_ = v___x_4230_;
v_isShared_4234_ = v_isSharedCheck_4254_;
goto v_resetjp_4232_;
}
else
{
lean_inc(v_a_4231_);
lean_dec(v___x_4230_);
v___x_4233_ = lean_box(0);
v_isShared_4234_ = v_isSharedCheck_4254_;
goto v_resetjp_4232_;
}
v_resetjp_4232_:
{
uint8_t v___x_4235_; 
v___x_4235_ = lean_unbox(v_a_4231_);
lean_dec(v_a_4231_);
if (v___x_4235_ == 0)
{
lean_object* v___x_4236_; lean_object* v___x_4238_; 
lean_dec_ref(v_k_4216_);
lean_dec(v_v_4215_);
lean_dec(v_u_4214_);
v___x_4236_ = lean_box(0);
if (v_isShared_4234_ == 0)
{
lean_ctor_set(v___x_4233_, 0, v___x_4236_);
v___x_4238_ = v___x_4233_;
goto v_reusejp_4237_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v___x_4236_);
v___x_4238_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4237_;
}
v_reusejp_4237_:
{
return v___x_4238_;
}
}
else
{
lean_object* v___x_4240_; 
lean_del_object(v___x_4233_);
lean_inc_ref(v_k_4216_);
lean_inc(v_v_4215_);
lean_inc(v_u_4214_);
v___x_4240_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_4214_, v_v_4215_, v_k_4216_, v_a_4218_, v_a_4219_);
if (lean_ptr_tag(v___x_4240_) == 0)
{
lean_object* v___x_4241_; 
lean_dec_ref_known(v___x_4240_, 1);
v___x_4241_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_w_4217_, v_v_4215_, v_a_4218_, v_a_4219_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
if (lean_ptr_tag(v___x_4241_) == 0)
{
lean_object* v_a_4242_; lean_object* v___x_4243_; 
v_a_4242_ = lean_ctor_get(v___x_4241_, 0);
lean_inc(v_a_4242_);
lean_dec_ref_known(v___x_4241_, 1);
lean_inc(v_v_4215_);
lean_inc(v_u_4214_);
v___x_4243_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_4214_, v_v_4215_, v_a_4242_, v_a_4218_, v_a_4219_);
if (lean_ptr_tag(v___x_4243_) == 0)
{
lean_object* v___x_4244_; 
lean_dec_ref_known(v___x_4243_, 1);
lean_inc(v_v_4215_);
lean_inc(v_u_4214_);
v___x_4244_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_4214_, v_v_4215_, v_k_4216_, v_a_4218_, v_a_4219_, v_a_4220_, v_a_4221_, v_a_4222_, v_a_4223_, v_a_4224_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
if (lean_ptr_tag(v___x_4244_) == 0)
{
lean_object* v___x_4245_; 
lean_dec_ref_known(v___x_4244_, 1);
v___x_4245_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_4214_, v_v_4215_, v_k_4216_, v_a_4218_, v_a_4219_, v_a_4220_, v_a_4221_, v_a_4222_, v_a_4223_, v_a_4224_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
return v___x_4245_;
}
else
{
lean_dec_ref(v_k_4216_);
lean_dec(v_v_4215_);
lean_dec(v_u_4214_);
return v___x_4244_;
}
}
else
{
lean_dec_ref(v_k_4216_);
lean_dec(v_v_4215_);
lean_dec(v_u_4214_);
return v___x_4243_;
}
}
else
{
lean_object* v_a_4246_; lean_object* v___x_4248_; uint8_t v_isShared_4249_; uint8_t v_isSharedCheck_4253_; 
lean_dec_ref(v_k_4216_);
lean_dec(v_v_4215_);
lean_dec(v_u_4214_);
v_a_4246_ = lean_ctor_get(v___x_4241_, 0);
v_isSharedCheck_4253_ = !lean_is_exclusive(v___x_4241_);
if (v_isSharedCheck_4253_ == 0)
{
v___x_4248_ = v___x_4241_;
v_isShared_4249_ = v_isSharedCheck_4253_;
goto v_resetjp_4247_;
}
else
{
lean_inc(v_a_4246_);
lean_dec(v___x_4241_);
v___x_4248_ = lean_box(0);
v_isShared_4249_ = v_isSharedCheck_4253_;
goto v_resetjp_4247_;
}
v_resetjp_4247_:
{
lean_object* v___x_4251_; 
if (v_isShared_4249_ == 0)
{
v___x_4251_ = v___x_4248_;
goto v_reusejp_4250_;
}
else
{
lean_object* v_reuseFailAlloc_4252_; 
v_reuseFailAlloc_4252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4252_, 0, v_a_4246_);
v___x_4251_ = v_reuseFailAlloc_4252_;
goto v_reusejp_4250_;
}
v_reusejp_4250_:
{
return v___x_4251_;
}
}
}
}
else
{
lean_dec_ref(v_k_4216_);
lean_dec(v_v_4215_);
lean_dec(v_u_4214_);
return v___x_4240_;
}
}
}
}
else
{
lean_object* v_a_4255_; lean_object* v___x_4257_; uint8_t v_isShared_4258_; uint8_t v_isSharedCheck_4262_; 
lean_dec_ref(v_k_4216_);
lean_dec(v_v_4215_);
lean_dec(v_u_4214_);
v_a_4255_ = lean_ctor_get(v___x_4230_, 0);
v_isSharedCheck_4262_ = !lean_is_exclusive(v___x_4230_);
if (v_isSharedCheck_4262_ == 0)
{
v___x_4257_ = v___x_4230_;
v_isShared_4258_ = v_isSharedCheck_4262_;
goto v_resetjp_4256_;
}
else
{
lean_inc(v_a_4255_);
lean_dec(v___x_4230_);
v___x_4257_ = lean_box(0);
v_isShared_4258_ = v_isSharedCheck_4262_;
goto v_resetjp_4256_;
}
v_resetjp_4256_:
{
lean_object* v___x_4260_; 
if (v_isShared_4258_ == 0)
{
v___x_4260_ = v___x_4257_;
goto v_reusejp_4259_;
}
else
{
lean_object* v_reuseFailAlloc_4261_; 
v_reuseFailAlloc_4261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4261_, 0, v_a_4255_);
v___x_4260_ = v_reuseFailAlloc_4261_;
goto v_reusejp_4259_;
}
v_reusejp_4259_:
{
return v___x_4260_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter___boxed(lean_object* v_u_4263_, lean_object* v_v_4264_, lean_object* v_k_4265_, lean_object* v_w_4266_, lean_object* v_a_4267_, lean_object* v_a_4268_, lean_object* v_a_4269_, lean_object* v_a_4270_, lean_object* v_a_4271_, lean_object* v_a_4272_, lean_object* v_a_4273_, lean_object* v_a_4274_, lean_object* v_a_4275_, lean_object* v_a_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_){
_start:
{
lean_object* v_res_4279_; 
v_res_4279_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_u_4263_, v_v_4264_, v_k_4265_, v_w_4266_, v_a_4267_, v_a_4268_, v_a_4269_, v_a_4270_, v_a_4271_, v_a_4272_, v_a_4273_, v_a_4274_, v_a_4275_, v_a_4276_, v_a_4277_);
lean_dec(v_a_4277_);
lean_dec_ref(v_a_4276_);
lean_dec(v_a_4275_);
lean_dec_ref(v_a_4274_);
lean_dec(v_a_4273_);
lean_dec_ref(v_a_4272_);
lean_dec(v_a_4271_);
lean_dec_ref(v_a_4270_);
lean_dec(v_a_4269_);
lean_dec(v_a_4268_);
lean_dec(v_a_4267_);
lean_dec(v_w_4266_);
return v_res_4279_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(lean_object* v_x_4280_, lean_object* v_x_4281_){
_start:
{
if (!lean_is_scalar(v_x_4280_))
{
if (!lean_is_scalar(v_x_4281_))
{
lean_object* v_val_4285_; lean_object* v_val_4286_; uint8_t v___x_4287_; 
v_val_4285_ = lean_ctor_get(v_x_4280_, 0);
v_val_4286_ = lean_ctor_get(v_x_4281_, 0);
v___x_4287_ = lean_nat_dec_eq(v_val_4285_, v_val_4286_);
return v___x_4287_;
}
else
{
uint8_t v___x_4284_; 
v___x_4284_ = 0;
return v___x_4284_;
}
}
else
{
if (!lean_is_scalar(v_x_4281_))
{
uint8_t v___x_4283_; 
v___x_4283_ = 0;
return v___x_4283_;
}
else
{
uint8_t v___x_4282_; 
v___x_4282_ = 1;
return v___x_4282_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2___boxed(lean_object* v_x_4288_, lean_object* v_x_4289_){
_start:
{
uint8_t v_res_4290_; lean_object* v_r_4291_; 
v_res_4290_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_x_4288_, v_x_4289_);
lean_dec(v_x_4289_);
lean_dec(v_x_4288_);
v_r_4291_ = lean_box(v_res_4290_);
return v_r_4291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(lean_object* v_k_4292_, lean_object* v_v_4293_, lean_object* v_x_4294_, lean_object* v_____s_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_){
_start:
{
lean_object* v_fst_4308_; lean_object* v_snd_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; 
v_fst_4308_ = lean_ctor_get(v_x_4294_, 0);
v_snd_4309_ = lean_ctor_get(v_x_4294_, 1);
v___x_4310_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_4309_, v_k_4292_);
v___x_4311_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_fst_4308_, v_v_4293_, v___x_4310_, v___y_4296_, v___y_4297_, v___y_4305_);
lean_dec_ref(v___x_4310_);
if (lean_ptr_tag(v___x_4311_) == 0)
{
lean_object* v_a_4312_; lean_object* v___x_4314_; uint8_t v_isShared_4315_; uint8_t v_isSharedCheck_4326_; 
v_a_4312_ = lean_ctor_get(v___x_4311_, 0);
v_isSharedCheck_4326_ = !lean_is_exclusive(v___x_4311_);
if (v_isSharedCheck_4326_ == 0)
{
v___x_4314_ = v___x_4311_;
v_isShared_4315_ = v_isSharedCheck_4326_;
goto v_resetjp_4313_;
}
else
{
lean_inc(v_a_4312_);
lean_dec(v___x_4311_);
v___x_4314_ = lean_box(0);
v_isShared_4315_ = v_isSharedCheck_4326_;
goto v_resetjp_4313_;
}
v_resetjp_4313_:
{
uint8_t v___x_4316_; 
v___x_4316_ = lean_unbox(v_a_4312_);
lean_dec(v_a_4312_);
if (v___x_4316_ == 0)
{
lean_object* v___x_4317_; lean_object* v___x_4319_; 
lean_dec_ref(v_x_4294_);
v___x_4317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4317_, 0, v_____s_4295_);
if (v_isShared_4315_ == 0)
{
lean_ctor_set(v___x_4314_, 0, v___x_4317_);
v___x_4319_ = v___x_4314_;
goto v_reusejp_4318_;
}
else
{
lean_object* v_reuseFailAlloc_4320_; 
v_reuseFailAlloc_4320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4320_, 0, v___x_4317_);
v___x_4319_ = v_reuseFailAlloc_4320_;
goto v_reusejp_4318_;
}
v_reusejp_4318_:
{
return v___x_4319_;
}
}
else
{
lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4324_; 
v___x_4321_ = lean_array_push(v_____s_4295_, v_x_4294_);
v___x_4322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4322_, 0, v___x_4321_);
if (v_isShared_4315_ == 0)
{
lean_ctor_set(v___x_4314_, 0, v___x_4322_);
v___x_4324_ = v___x_4314_;
goto v_reusejp_4323_;
}
else
{
lean_object* v_reuseFailAlloc_4325_; 
v_reuseFailAlloc_4325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4325_, 0, v___x_4322_);
v___x_4324_ = v_reuseFailAlloc_4325_;
goto v_reusejp_4323_;
}
v_reusejp_4323_:
{
return v___x_4324_;
}
}
}
}
else
{
lean_object* v_a_4327_; lean_object* v___x_4329_; uint8_t v_isShared_4330_; uint8_t v_isSharedCheck_4334_; 
lean_dec_ref(v_____s_4295_);
lean_dec_ref(v_x_4294_);
v_a_4327_ = lean_ctor_get(v___x_4311_, 0);
v_isSharedCheck_4334_ = !lean_is_exclusive(v___x_4311_);
if (v_isSharedCheck_4334_ == 0)
{
v___x_4329_ = v___x_4311_;
v_isShared_4330_ = v_isSharedCheck_4334_;
goto v_resetjp_4328_;
}
else
{
lean_inc(v_a_4327_);
lean_dec(v___x_4311_);
v___x_4329_ = lean_box(0);
v_isShared_4330_ = v_isSharedCheck_4334_;
goto v_resetjp_4328_;
}
v_resetjp_4328_:
{
lean_object* v___x_4332_; 
if (v_isShared_4330_ == 0)
{
v___x_4332_ = v___x_4329_;
goto v_reusejp_4331_;
}
else
{
lean_object* v_reuseFailAlloc_4333_; 
v_reuseFailAlloc_4333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4333_, 0, v_a_4327_);
v___x_4332_ = v_reuseFailAlloc_4333_;
goto v_reusejp_4331_;
}
v_reusejp_4331_:
{
return v___x_4332_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed(lean_object* v_k_4335_, lean_object* v_v_4336_, lean_object* v_x_4337_, lean_object* v_____s_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_){
_start:
{
lean_object* v_res_4351_; 
v_res_4351_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(v_k_4335_, v_v_4336_, v_x_4337_, v_____s_4338_, v___y_4339_, v___y_4340_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_, v___y_4345_, v___y_4346_, v___y_4347_, v___y_4348_, v___y_4349_);
lean_dec(v___y_4349_);
lean_dec_ref(v___y_4348_);
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4346_);
lean_dec(v___y_4345_);
lean_dec_ref(v___y_4344_);
lean_dec(v___y_4343_);
lean_dec_ref(v___y_4342_);
lean_dec(v___y_4341_);
lean_dec(v___y_4340_);
lean_dec(v___y_4339_);
lean_dec(v_v_4336_);
return v_res_4351_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(lean_object* v_k_4352_, lean_object* v_u_4353_, lean_object* v_x_4354_, lean_object* v_____s_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_){
_start:
{
lean_object* v_fst_4368_; lean_object* v_snd_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; 
v_fst_4368_ = lean_ctor_get(v_x_4354_, 0);
v_snd_4369_ = lean_ctor_get(v_x_4354_, 1);
lean_inc(v_snd_4369_);
v___x_4370_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_4352_, v_snd_4369_);
v___x_4371_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_4353_, v_fst_4368_, v___x_4370_, v___y_4356_, v___y_4357_, v___y_4365_);
lean_dec_ref(v___x_4370_);
if (lean_ptr_tag(v___x_4371_) == 0)
{
lean_object* v_a_4372_; lean_object* v___x_4374_; uint8_t v_isShared_4375_; uint8_t v_isSharedCheck_4386_; 
v_a_4372_ = lean_ctor_get(v___x_4371_, 0);
v_isSharedCheck_4386_ = !lean_is_exclusive(v___x_4371_);
if (v_isSharedCheck_4386_ == 0)
{
v___x_4374_ = v___x_4371_;
v_isShared_4375_ = v_isSharedCheck_4386_;
goto v_resetjp_4373_;
}
else
{
lean_inc(v_a_4372_);
lean_dec(v___x_4371_);
v___x_4374_ = lean_box(0);
v_isShared_4375_ = v_isSharedCheck_4386_;
goto v_resetjp_4373_;
}
v_resetjp_4373_:
{
uint8_t v___x_4376_; 
v___x_4376_ = lean_unbox(v_a_4372_);
lean_dec(v_a_4372_);
if (v___x_4376_ == 0)
{
lean_object* v___x_4377_; lean_object* v___x_4379_; 
lean_dec_ref(v_x_4354_);
v___x_4377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4377_, 0, v_____s_4355_);
if (v_isShared_4375_ == 0)
{
lean_ctor_set(v___x_4374_, 0, v___x_4377_);
v___x_4379_ = v___x_4374_;
goto v_reusejp_4378_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v___x_4377_);
v___x_4379_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4378_;
}
v_reusejp_4378_:
{
return v___x_4379_;
}
}
else
{
lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4384_; 
v___x_4381_ = lean_array_push(v_____s_4355_, v_x_4354_);
v___x_4382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4382_, 0, v___x_4381_);
if (v_isShared_4375_ == 0)
{
lean_ctor_set(v___x_4374_, 0, v___x_4382_);
v___x_4384_ = v___x_4374_;
goto v_reusejp_4383_;
}
else
{
lean_object* v_reuseFailAlloc_4385_; 
v_reuseFailAlloc_4385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4385_, 0, v___x_4382_);
v___x_4384_ = v_reuseFailAlloc_4385_;
goto v_reusejp_4383_;
}
v_reusejp_4383_:
{
return v___x_4384_;
}
}
}
}
else
{
lean_object* v_a_4387_; lean_object* v___x_4389_; uint8_t v_isShared_4390_; uint8_t v_isSharedCheck_4394_; 
lean_dec_ref(v_____s_4355_);
lean_dec_ref(v_x_4354_);
v_a_4387_ = lean_ctor_get(v___x_4371_, 0);
v_isSharedCheck_4394_ = !lean_is_exclusive(v___x_4371_);
if (v_isSharedCheck_4394_ == 0)
{
v___x_4389_ = v___x_4371_;
v_isShared_4390_ = v_isSharedCheck_4394_;
goto v_resetjp_4388_;
}
else
{
lean_inc(v_a_4387_);
lean_dec(v___x_4371_);
v___x_4389_ = lean_box(0);
v_isShared_4390_ = v_isSharedCheck_4394_;
goto v_resetjp_4388_;
}
v_resetjp_4388_:
{
lean_object* v___x_4392_; 
if (v_isShared_4390_ == 0)
{
v___x_4392_ = v___x_4389_;
goto v_reusejp_4391_;
}
else
{
lean_object* v_reuseFailAlloc_4393_; 
v_reuseFailAlloc_4393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4393_, 0, v_a_4387_);
v___x_4392_ = v_reuseFailAlloc_4393_;
goto v_reusejp_4391_;
}
v_reusejp_4391_:
{
return v___x_4392_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed(lean_object* v_k_4395_, lean_object* v_u_4396_, lean_object* v_x_4397_, lean_object* v_____s_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_){
_start:
{
lean_object* v_res_4411_; 
v_res_4411_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(v_k_4395_, v_u_4396_, v_x_4397_, v_____s_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_, v___y_4408_, v___y_4409_);
lean_dec(v___y_4409_);
lean_dec_ref(v___y_4408_);
lean_dec(v___y_4407_);
lean_dec_ref(v___y_4406_);
lean_dec(v___y_4405_);
lean_dec_ref(v___y_4404_);
lean_dec(v___y_4403_);
lean_dec_ref(v___y_4402_);
lean_dec(v___y_4401_);
lean_dec(v___y_4400_);
lean_dec(v___y_4399_);
lean_dec(v_u_4396_);
lean_dec_ref(v_k_4395_);
return v_res_4411_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(lean_object* v___x_4412_, lean_object* v_fst_4413_, lean_object* v_v_4414_, lean_object* v_as_4415_, size_t v_sz_4416_, size_t v_i_4417_, lean_object* v_b_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_, lean_object* v___y_4429_){
_start:
{
uint8_t v___x_4431_; 
v___x_4431_ = lean_usize_dec_lt(v_i_4417_, v_sz_4416_);
if (v___x_4431_ == 0)
{
lean_object* v___x_4432_; 
lean_dec(v_fst_4413_);
v___x_4432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4432_, 0, v_b_4418_);
return v___x_4432_;
}
else
{
lean_object* v_a_4433_; lean_object* v_fst_4434_; lean_object* v_snd_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; 
v_a_4433_ = lean_array_uget_borrowed(v_as_4415_, v_i_4417_);
v_fst_4434_ = lean_ctor_get(v_a_4433_, 0);
v_snd_4435_ = lean_ctor_get(v_a_4433_, 1);
v___x_4436_ = lean_box(0);
lean_inc(v_snd_4435_);
v___x_4437_ = l_Lean_Meta_Grind_Order_Weight_add(v___x_4412_, v_snd_4435_);
lean_inc(v_fst_4434_);
lean_inc(v_fst_4413_);
v___x_4438_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_4413_, v_fst_4434_, v___x_4437_, v_v_4414_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_, v___y_4423_, v___y_4424_, v___y_4425_, v___y_4426_, v___y_4427_, v___y_4428_, v___y_4429_);
if (lean_ptr_tag(v___x_4438_) == 0)
{
size_t v___x_4439_; size_t v___x_4440_; 
lean_dec_ref_known(v___x_4438_, 1);
v___x_4439_ = ((size_t)1ULL);
v___x_4440_ = lean_usize_add(v_i_4417_, v___x_4439_);
v_i_4417_ = v___x_4440_;
v_b_4418_ = v___x_4436_;
goto _start;
}
else
{
lean_dec(v_fst_4413_);
return v___x_4438_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0___boxed(lean_object** _args){
lean_object* v___x_4442_ = _args[0];
lean_object* v_fst_4443_ = _args[1];
lean_object* v_v_4444_ = _args[2];
lean_object* v_as_4445_ = _args[3];
lean_object* v_sz_4446_ = _args[4];
lean_object* v_i_4447_ = _args[5];
lean_object* v_b_4448_ = _args[6];
lean_object* v___y_4449_ = _args[7];
lean_object* v___y_4450_ = _args[8];
lean_object* v___y_4451_ = _args[9];
lean_object* v___y_4452_ = _args[10];
lean_object* v___y_4453_ = _args[11];
lean_object* v___y_4454_ = _args[12];
lean_object* v___y_4455_ = _args[13];
lean_object* v___y_4456_ = _args[14];
lean_object* v___y_4457_ = _args[15];
lean_object* v___y_4458_ = _args[16];
lean_object* v___y_4459_ = _args[17];
lean_object* v___y_4460_ = _args[18];
_start:
{
size_t v_sz_boxed_4461_; size_t v_i_boxed_4462_; lean_object* v_res_4463_; 
v_sz_boxed_4461_ = lean_unbox_usize(v_sz_4446_);
lean_dec(v_sz_4446_);
v_i_boxed_4462_ = lean_unbox_usize(v_i_4447_);
lean_dec(v_i_4447_);
v_res_4463_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_4442_, v_fst_4443_, v_v_4444_, v_as_4445_, v_sz_boxed_4461_, v_i_boxed_4462_, v_b_4448_, v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
lean_dec(v___y_4459_);
lean_dec_ref(v___y_4458_);
lean_dec(v___y_4457_);
lean_dec_ref(v___y_4456_);
lean_dec(v___y_4455_);
lean_dec_ref(v___y_4454_);
lean_dec(v___y_4453_);
lean_dec_ref(v___y_4452_);
lean_dec(v___y_4451_);
lean_dec(v___y_4450_);
lean_dec(v___y_4449_);
lean_dec_ref(v_as_4445_);
lean_dec(v_v_4444_);
lean_dec_ref(v___x_4442_);
return v_res_4463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(lean_object* v_k_4464_, lean_object* v_v_4465_, lean_object* v_u_4466_, lean_object* v_ts_4467_, lean_object* v_as_4468_, size_t v_sz_4469_, size_t v_i_4470_, lean_object* v_b_4471_, lean_object* v___y_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_){
_start:
{
uint8_t v___x_4484_; 
v___x_4484_ = lean_usize_dec_lt(v_i_4470_, v_sz_4469_);
if (v___x_4484_ == 0)
{
lean_object* v___x_4485_; 
lean_dec(v_v_4465_);
lean_dec_ref(v_k_4464_);
v___x_4485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4485_, 0, v_b_4471_);
return v___x_4485_;
}
else
{
lean_object* v_a_4486_; lean_object* v_fst_4487_; lean_object* v_snd_4488_; lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; 
v_a_4486_ = lean_array_uget_borrowed(v_as_4468_, v_i_4470_);
v_fst_4487_ = lean_ctor_get(v_a_4486_, 0);
v_snd_4488_ = lean_ctor_get(v_a_4486_, 1);
v___x_4489_ = lean_box(0);
lean_inc_ref(v_k_4464_);
v___x_4490_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_4488_, v_k_4464_);
lean_inc_ref(v___x_4490_);
lean_inc(v_v_4465_);
lean_inc(v_fst_4487_);
v___x_4491_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_4487_, v_v_4465_, v___x_4490_, v_u_4466_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_);
if (lean_ptr_tag(v___x_4491_) == 0)
{
size_t v_sz_4492_; size_t v___x_4493_; lean_object* v___x_4494_; 
lean_dec_ref_known(v___x_4491_, 1);
v_sz_4492_ = lean_array_size(v_ts_4467_);
v___x_4493_ = ((size_t)0ULL);
lean_inc(v_fst_4487_);
v___x_4494_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_4490_, v_fst_4487_, v_v_4465_, v_ts_4467_, v_sz_4492_, v___x_4493_, v___x_4489_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_);
lean_dec_ref(v___x_4490_);
if (lean_ptr_tag(v___x_4494_) == 0)
{
size_t v___x_4495_; size_t v___x_4496_; 
lean_dec_ref_known(v___x_4494_, 1);
v___x_4495_ = ((size_t)1ULL);
v___x_4496_ = lean_usize_add(v_i_4470_, v___x_4495_);
v_i_4470_ = v___x_4496_;
v_b_4471_ = v___x_4489_;
goto _start;
}
else
{
lean_dec(v_v_4465_);
lean_dec_ref(v_k_4464_);
return v___x_4494_;
}
}
else
{
lean_dec_ref(v___x_4490_);
lean_dec(v_v_4465_);
lean_dec_ref(v_k_4464_);
return v___x_4491_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1___boxed(lean_object** _args){
lean_object* v_k_4498_ = _args[0];
lean_object* v_v_4499_ = _args[1];
lean_object* v_u_4500_ = _args[2];
lean_object* v_ts_4501_ = _args[3];
lean_object* v_as_4502_ = _args[4];
lean_object* v_sz_4503_ = _args[5];
lean_object* v_i_4504_ = _args[6];
lean_object* v_b_4505_ = _args[7];
lean_object* v___y_4506_ = _args[8];
lean_object* v___y_4507_ = _args[9];
lean_object* v___y_4508_ = _args[10];
lean_object* v___y_4509_ = _args[11];
lean_object* v___y_4510_ = _args[12];
lean_object* v___y_4511_ = _args[13];
lean_object* v___y_4512_ = _args[14];
lean_object* v___y_4513_ = _args[15];
lean_object* v___y_4514_ = _args[16];
lean_object* v___y_4515_ = _args[17];
lean_object* v___y_4516_ = _args[18];
lean_object* v___y_4517_ = _args[19];
_start:
{
size_t v_sz_boxed_4518_; size_t v_i_boxed_4519_; lean_object* v_res_4520_; 
v_sz_boxed_4518_ = lean_unbox_usize(v_sz_4503_);
lean_dec(v_sz_4503_);
v_i_boxed_4519_ = lean_unbox_usize(v_i_4504_);
lean_dec(v_i_4504_);
v_res_4520_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_4498_, v_v_4499_, v_u_4500_, v_ts_4501_, v_as_4502_, v_sz_boxed_4518_, v_i_boxed_4519_, v_b_4505_, v___y_4506_, v___y_4507_, v___y_4508_, v___y_4509_, v___y_4510_, v___y_4511_, v___y_4512_, v___y_4513_, v___y_4514_, v___y_4515_, v___y_4516_);
lean_dec(v___y_4516_);
lean_dec_ref(v___y_4515_);
lean_dec(v___y_4514_);
lean_dec_ref(v___y_4513_);
lean_dec(v___y_4512_);
lean_dec_ref(v___y_4511_);
lean_dec(v___y_4510_);
lean_dec_ref(v___y_4509_);
lean_dec(v___y_4508_);
lean_dec(v___y_4507_);
lean_dec(v___y_4506_);
lean_dec_ref(v_as_4502_);
lean_dec_ref(v_ts_4501_);
lean_dec(v_u_4500_);
return v_res_4520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(lean_object* v_f_4521_, lean_object* v_keys_4522_, lean_object* v_vals_4523_, lean_object* v_i_4524_, lean_object* v_acc_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_){
_start:
{
lean_object* v___x_4538_; uint8_t v___x_4539_; 
v___x_4538_ = lean_array_get_size(v_keys_4522_);
v___x_4539_ = lean_nat_dec_lt(v_i_4524_, v___x_4538_);
if (v___x_4539_ == 0)
{
lean_object* v___x_4540_; lean_object* v___x_4541_; 
lean_dec(v_i_4524_);
lean_dec_ref(v_f_4521_);
v___x_4540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4540_, 0, v_acc_4525_);
v___x_4541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4541_, 0, v___x_4540_);
return v___x_4541_;
}
else
{
lean_object* v_k_4542_; lean_object* v_v_4543_; lean_object* v___x_4544_; 
v_k_4542_ = lean_array_fget_borrowed(v_keys_4522_, v_i_4524_);
v_v_4543_ = lean_array_fget_borrowed(v_vals_4523_, v_i_4524_);
lean_inc_ref(v_f_4521_);
lean_inc(v___y_4536_);
lean_inc_ref(v___y_4535_);
lean_inc(v___y_4534_);
lean_inc_ref(v___y_4533_);
lean_inc(v___y_4532_);
lean_inc_ref(v___y_4531_);
lean_inc(v___y_4530_);
lean_inc_ref(v___y_4529_);
lean_inc(v___y_4528_);
lean_inc(v___y_4527_);
lean_inc(v___y_4526_);
lean_inc(v_v_4543_);
lean_inc(v_k_4542_);
v___x_4544_ = lean_apply_15(v_f_4521_, v_acc_4525_, v_k_4542_, v_v_4543_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_, lean_box(0));
if (lean_ptr_tag(v___x_4544_) == 0)
{
lean_object* v_a_4545_; 
v_a_4545_ = lean_ctor_get(v___x_4544_, 0);
lean_inc(v_a_4545_);
if (lean_obj_tag(v_a_4545_) == 0)
{
lean_dec_ref_known(v_a_4545_, 1);
lean_dec(v_i_4524_);
lean_dec_ref(v_f_4521_);
return v___x_4544_;
}
else
{
lean_object* v_a_4546_; lean_object* v___x_4547_; lean_object* v___x_4548_; 
lean_dec_ref_known(v___x_4544_, 1);
v_a_4546_ = lean_ctor_get(v_a_4545_, 0);
lean_inc(v_a_4546_);
lean_dec_ref_known(v_a_4545_, 1);
v___x_4547_ = lean_unsigned_to_nat(1u);
v___x_4548_ = lean_nat_add(v_i_4524_, v___x_4547_);
lean_dec(v_i_4524_);
v_i_4524_ = v___x_4548_;
v_acc_4525_ = v_a_4546_;
goto _start;
}
}
else
{
lean_dec(v_i_4524_);
lean_dec_ref(v_f_4521_);
return v___x_4544_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object** _args){
lean_object* v_f_4550_ = _args[0];
lean_object* v_keys_4551_ = _args[1];
lean_object* v_vals_4552_ = _args[2];
lean_object* v_i_4553_ = _args[3];
lean_object* v_acc_4554_ = _args[4];
lean_object* v___y_4555_ = _args[5];
lean_object* v___y_4556_ = _args[6];
lean_object* v___y_4557_ = _args[7];
lean_object* v___y_4558_ = _args[8];
lean_object* v___y_4559_ = _args[9];
lean_object* v___y_4560_ = _args[10];
lean_object* v___y_4561_ = _args[11];
lean_object* v___y_4562_ = _args[12];
lean_object* v___y_4563_ = _args[13];
lean_object* v___y_4564_ = _args[14];
lean_object* v___y_4565_ = _args[15];
lean_object* v___y_4566_ = _args[16];
_start:
{
lean_object* v_res_4567_; 
v_res_4567_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4550_, v_keys_4551_, v_vals_4552_, v_i_4553_, v_acc_4554_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_, v___y_4563_, v___y_4564_, v___y_4565_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4564_);
lean_dec(v___y_4563_);
lean_dec_ref(v___y_4562_);
lean_dec(v___y_4561_);
lean_dec_ref(v___y_4560_);
lean_dec(v___y_4559_);
lean_dec_ref(v___y_4558_);
lean_dec(v___y_4557_);
lean_dec(v___y_4556_);
lean_dec(v___y_4555_);
lean_dec_ref(v_vals_4552_);
lean_dec_ref(v_keys_4551_);
return v_res_4567_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(lean_object* v_f_4568_, lean_object* v_as_4569_, size_t v_i_4570_, size_t v_stop_4571_, lean_object* v_b_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_){
_start:
{
lean_object* v_a_4586_; lean_object* v___y_4591_; uint8_t v___x_4594_; 
v___x_4594_ = lean_usize_dec_eq(v_i_4570_, v_stop_4571_);
if (v___x_4594_ == 0)
{
lean_object* v___x_4595_; 
v___x_4595_ = lean_array_uget_borrowed(v_as_4569_, v_i_4570_);
switch(lean_obj_tag(v___x_4595_))
{
case 0:
{
lean_object* v_key_4596_; lean_object* v_val_4597_; lean_object* v___x_4598_; 
v_key_4596_ = lean_ctor_get(v___x_4595_, 0);
v_val_4597_ = lean_ctor_get(v___x_4595_, 1);
lean_inc_ref(v_f_4568_);
lean_inc(v___y_4583_);
lean_inc_ref(v___y_4582_);
lean_inc(v___y_4581_);
lean_inc_ref(v___y_4580_);
lean_inc(v___y_4579_);
lean_inc_ref(v___y_4578_);
lean_inc(v___y_4577_);
lean_inc_ref(v___y_4576_);
lean_inc(v___y_4575_);
lean_inc(v___y_4574_);
lean_inc(v___y_4573_);
lean_inc(v_val_4597_);
lean_inc(v_key_4596_);
v___x_4598_ = lean_apply_15(v_f_4568_, v_b_4572_, v_key_4596_, v_val_4597_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_, v___y_4578_, v___y_4579_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_, lean_box(0));
v___y_4591_ = v___x_4598_;
goto v___jp_4590_;
}
case 1:
{
lean_object* v_node_4599_; lean_object* v___x_4600_; 
v_node_4599_ = lean_ctor_get(v___x_4595_, 0);
lean_inc(v_node_4599_);
lean_inc_ref(v_f_4568_);
v___x_4600_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4568_, v_node_4599_, v_b_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_, v___y_4578_, v___y_4579_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_);
v___y_4591_ = v___x_4600_;
goto v___jp_4590_;
}
default: 
{
v_a_4586_ = v_b_4572_;
goto v___jp_4585_;
}
}
}
else
{
lean_object* v___x_4601_; lean_object* v___x_4602_; 
lean_dec_ref(v_f_4568_);
v___x_4601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4601_, 0, v_b_4572_);
v___x_4602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4602_, 0, v___x_4601_);
return v___x_4602_;
}
v___jp_4585_:
{
size_t v___x_4587_; size_t v___x_4588_; 
v___x_4587_ = ((size_t)1ULL);
v___x_4588_ = lean_usize_add(v_i_4570_, v___x_4587_);
v_i_4570_ = v___x_4588_;
v_b_4572_ = v_a_4586_;
goto _start;
}
v___jp_4590_:
{
if (lean_ptr_tag(v___y_4591_) == 0)
{
lean_object* v_a_4592_; 
v_a_4592_ = lean_ctor_get(v___y_4591_, 0);
if (lean_obj_tag(v_a_4592_) == 0)
{
lean_dec_ref(v_f_4568_);
return v___y_4591_;
}
else
{
lean_object* v_a_4593_; 
lean_inc_ref(v_a_4592_);
lean_dec_ref_known(v___y_4591_, 1);
v_a_4593_ = lean_ctor_get(v_a_4592_, 0);
lean_inc(v_a_4593_);
lean_dec_ref_known(v_a_4592_, 1);
v_a_4586_ = v_a_4593_;
goto v___jp_4585_;
}
}
else
{
lean_dec_ref(v_f_4568_);
return v___y_4591_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(lean_object* v_f_4603_, lean_object* v_x_4604_, lean_object* v_x_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_, lean_object* v___y_4615_, lean_object* v___y_4616_){
_start:
{
if (lean_ptr_tag(v_x_4604_) == 0)
{
lean_object* v_es_4618_; lean_object* v___x_4620_; uint8_t v_isShared_4621_; uint8_t v_isSharedCheck_4632_; 
v_es_4618_ = lean_ctor_get(v_x_4604_, 0);
v_isSharedCheck_4632_ = !lean_is_exclusive(v_x_4604_);
if (v_isSharedCheck_4632_ == 0)
{
v___x_4620_ = v_x_4604_;
v_isShared_4621_ = v_isSharedCheck_4632_;
goto v_resetjp_4619_;
}
else
{
lean_inc(v_es_4618_);
lean_dec(v_x_4604_);
v___x_4620_ = lean_box(0);
v_isShared_4621_ = v_isSharedCheck_4632_;
goto v_resetjp_4619_;
}
v_resetjp_4619_:
{
lean_object* v___x_4622_; lean_object* v___x_4623_; uint8_t v___x_4624_; 
v___x_4622_ = lean_unsigned_to_nat(0u);
v___x_4623_ = lean_array_get_size(v_es_4618_);
v___x_4624_ = lean_nat_dec_lt(v___x_4622_, v___x_4623_);
if (v___x_4624_ == 0)
{
lean_object* v___x_4626_; 
lean_dec_ref(v_es_4618_);
lean_dec_ref(v_f_4603_);
if (v_isShared_4621_ == 0)
{
lean_ctor_set_tag(v___x_4620_, 1);
lean_ctor_set(v___x_4620_, 0, v_x_4605_);
v___x_4626_ = v___x_4620_;
goto v_reusejp_4625_;
}
else
{
lean_object* v_reuseFailAlloc_4628_; 
v_reuseFailAlloc_4628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4628_, 0, v_x_4605_);
v___x_4626_ = v_reuseFailAlloc_4628_;
goto v_reusejp_4625_;
}
v_reusejp_4625_:
{
lean_object* v___x_4627_; 
v___x_4627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4627_, 0, v___x_4626_);
return v___x_4627_;
}
}
else
{
size_t v___x_4629_; size_t v___x_4630_; lean_object* v___x_4631_; 
lean_del_object(v___x_4620_);
v___x_4629_ = ((size_t)0ULL);
v___x_4630_ = lean_usize_of_nat(v___x_4623_);
v___x_4631_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4603_, v_es_4618_, v___x_4629_, v___x_4630_, v_x_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_, v___y_4613_, v___y_4614_, v___y_4615_, v___y_4616_);
lean_dec_ref(v_es_4618_);
return v___x_4631_;
}
}
}
else
{
lean_object* v_ks_4633_; lean_object* v_vs_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; 
v_ks_4633_ = lean_ctor_get(v_x_4604_, 0);
lean_inc_ref(v_ks_4633_);
v_vs_4634_ = lean_ctor_get(v_x_4604_, 1);
lean_inc_ref(v_vs_4634_);
lean_dec_ref_known(v_x_4604_, 2);
v___x_4635_ = lean_unsigned_to_nat(0u);
v___x_4636_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4603_, v_ks_4633_, v_vs_4634_, v___x_4635_, v_x_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_, v___y_4613_, v___y_4614_, v___y_4615_, v___y_4616_);
lean_dec_ref(v_vs_4634_);
lean_dec_ref(v_ks_4633_);
return v___x_4636_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_f_4637_, lean_object* v_x_4638_, lean_object* v_x_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_){
_start:
{
lean_object* v_res_4652_; 
v_res_4652_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4637_, v_x_4638_, v_x_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_, v___y_4646_, v___y_4647_, v___y_4648_, v___y_4649_, v___y_4650_);
lean_dec(v___y_4650_);
lean_dec_ref(v___y_4649_);
lean_dec(v___y_4648_);
lean_dec_ref(v___y_4647_);
lean_dec(v___y_4646_);
lean_dec_ref(v___y_4645_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4643_);
lean_dec(v___y_4642_);
lean_dec(v___y_4641_);
lean_dec(v___y_4640_);
return v_res_4652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object** _args){
lean_object* v_f_4653_ = _args[0];
lean_object* v_as_4654_ = _args[1];
lean_object* v_i_4655_ = _args[2];
lean_object* v_stop_4656_ = _args[3];
lean_object* v_b_4657_ = _args[4];
lean_object* v___y_4658_ = _args[5];
lean_object* v___y_4659_ = _args[6];
lean_object* v___y_4660_ = _args[7];
lean_object* v___y_4661_ = _args[8];
lean_object* v___y_4662_ = _args[9];
lean_object* v___y_4663_ = _args[10];
lean_object* v___y_4664_ = _args[11];
lean_object* v___y_4665_ = _args[12];
lean_object* v___y_4666_ = _args[13];
lean_object* v___y_4667_ = _args[14];
lean_object* v___y_4668_ = _args[15];
lean_object* v___y_4669_ = _args[16];
_start:
{
size_t v_i_boxed_4670_; size_t v_stop_boxed_4671_; lean_object* v_res_4672_; 
v_i_boxed_4670_ = lean_unbox_usize(v_i_4655_);
lean_dec(v_i_4655_);
v_stop_boxed_4671_ = lean_unbox_usize(v_stop_4656_);
lean_dec(v_stop_4656_);
v_res_4672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4653_, v_as_4654_, v_i_boxed_4670_, v_stop_boxed_4671_, v_b_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_, v___y_4663_, v___y_4664_, v___y_4665_, v___y_4666_, v___y_4667_, v___y_4668_);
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
lean_dec_ref(v_as_4654_);
return v_res_4672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(lean_object* v_f_4673_, lean_object* v_s_4674_, lean_object* v_a_4675_, lean_object* v_b_4676_, lean_object* v___y_4677_, lean_object* v___y_4678_, lean_object* v___y_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_){
_start:
{
lean_object* v___x_4689_; lean_object* v___x_4690_; 
v___x_4689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4689_, 0, v_a_4675_);
lean_ctor_set(v___x_4689_, 1, v_b_4676_);
lean_inc(v___y_4687_);
lean_inc_ref(v___y_4686_);
lean_inc(v___y_4685_);
lean_inc_ref(v___y_4684_);
lean_inc(v___y_4683_);
lean_inc_ref(v___y_4682_);
lean_inc(v___y_4681_);
lean_inc_ref(v___y_4680_);
lean_inc(v___y_4679_);
lean_inc(v___y_4678_);
lean_inc(v___y_4677_);
v___x_4690_ = lean_apply_14(v_f_4673_, v___x_4689_, v_s_4674_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_, v___y_4686_, v___y_4687_, lean_box(0));
if (lean_ptr_tag(v___x_4690_) == 0)
{
lean_object* v_a_4691_; lean_object* v___x_4693_; uint8_t v_isShared_4694_; uint8_t v_isSharedCheck_4717_; 
v_a_4691_ = lean_ctor_get(v___x_4690_, 0);
v_isSharedCheck_4717_ = !lean_is_exclusive(v___x_4690_);
if (v_isSharedCheck_4717_ == 0)
{
v___x_4693_ = v___x_4690_;
v_isShared_4694_ = v_isSharedCheck_4717_;
goto v_resetjp_4692_;
}
else
{
lean_inc(v_a_4691_);
lean_dec(v___x_4690_);
v___x_4693_ = lean_box(0);
v_isShared_4694_ = v_isSharedCheck_4717_;
goto v_resetjp_4692_;
}
v_resetjp_4692_:
{
if (lean_obj_tag(v_a_4691_) == 0)
{
lean_object* v_a_4695_; lean_object* v___x_4697_; uint8_t v_isShared_4698_; uint8_t v_isSharedCheck_4705_; 
v_a_4695_ = lean_ctor_get(v_a_4691_, 0);
v_isSharedCheck_4705_ = !lean_is_exclusive(v_a_4691_);
if (v_isSharedCheck_4705_ == 0)
{
v___x_4697_ = v_a_4691_;
v_isShared_4698_ = v_isSharedCheck_4705_;
goto v_resetjp_4696_;
}
else
{
lean_inc(v_a_4695_);
lean_dec(v_a_4691_);
v___x_4697_ = lean_box(0);
v_isShared_4698_ = v_isSharedCheck_4705_;
goto v_resetjp_4696_;
}
v_resetjp_4696_:
{
lean_object* v___x_4700_; 
if (v_isShared_4698_ == 0)
{
v___x_4700_ = v___x_4697_;
goto v_reusejp_4699_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v_a_4695_);
v___x_4700_ = v_reuseFailAlloc_4704_;
goto v_reusejp_4699_;
}
v_reusejp_4699_:
{
lean_object* v___x_4702_; 
if (v_isShared_4694_ == 0)
{
lean_ctor_set(v___x_4693_, 0, v___x_4700_);
v___x_4702_ = v___x_4693_;
goto v_reusejp_4701_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v___x_4700_);
v___x_4702_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4701_;
}
v_reusejp_4701_:
{
return v___x_4702_;
}
}
}
}
else
{
lean_object* v_a_4706_; lean_object* v___x_4708_; uint8_t v_isShared_4709_; uint8_t v_isSharedCheck_4716_; 
v_a_4706_ = lean_ctor_get(v_a_4691_, 0);
v_isSharedCheck_4716_ = !lean_is_exclusive(v_a_4691_);
if (v_isSharedCheck_4716_ == 0)
{
v___x_4708_ = v_a_4691_;
v_isShared_4709_ = v_isSharedCheck_4716_;
goto v_resetjp_4707_;
}
else
{
lean_inc(v_a_4706_);
lean_dec(v_a_4691_);
v___x_4708_ = lean_box(0);
v_isShared_4709_ = v_isSharedCheck_4716_;
goto v_resetjp_4707_;
}
v_resetjp_4707_:
{
lean_object* v___x_4711_; 
if (v_isShared_4709_ == 0)
{
v___x_4711_ = v___x_4708_;
goto v_reusejp_4710_;
}
else
{
lean_object* v_reuseFailAlloc_4715_; 
v_reuseFailAlloc_4715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4715_, 0, v_a_4706_);
v___x_4711_ = v_reuseFailAlloc_4715_;
goto v_reusejp_4710_;
}
v_reusejp_4710_:
{
lean_object* v___x_4713_; 
if (v_isShared_4694_ == 0)
{
lean_ctor_set(v___x_4693_, 0, v___x_4711_);
v___x_4713_ = v___x_4693_;
goto v_reusejp_4712_;
}
else
{
lean_object* v_reuseFailAlloc_4714_; 
v_reuseFailAlloc_4714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4714_, 0, v___x_4711_);
v___x_4713_ = v_reuseFailAlloc_4714_;
goto v_reusejp_4712_;
}
v_reusejp_4712_:
{
return v___x_4713_;
}
}
}
}
}
}
else
{
lean_object* v_a_4718_; lean_object* v___x_4720_; uint8_t v_isShared_4721_; uint8_t v_isSharedCheck_4725_; 
v_a_4718_ = lean_ctor_get(v___x_4690_, 0);
v_isSharedCheck_4725_ = !lean_is_exclusive(v___x_4690_);
if (v_isSharedCheck_4725_ == 0)
{
v___x_4720_ = v___x_4690_;
v_isShared_4721_ = v_isSharedCheck_4725_;
goto v_resetjp_4719_;
}
else
{
lean_inc(v_a_4718_);
lean_dec(v___x_4690_);
v___x_4720_ = lean_box(0);
v_isShared_4721_ = v_isSharedCheck_4725_;
goto v_resetjp_4719_;
}
v_resetjp_4719_:
{
lean_object* v___x_4723_; 
if (v_isShared_4721_ == 0)
{
v___x_4723_ = v___x_4720_;
goto v_reusejp_4722_;
}
else
{
lean_object* v_reuseFailAlloc_4724_; 
v_reuseFailAlloc_4724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4724_, 0, v_a_4718_);
v___x_4723_ = v_reuseFailAlloc_4724_;
goto v_reusejp_4722_;
}
v_reusejp_4722_:
{
return v___x_4723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed(lean_object* v_f_4726_, lean_object* v_s_4727_, lean_object* v_a_4728_, lean_object* v_b_4729_, lean_object* v___y_4730_, lean_object* v___y_4731_, lean_object* v___y_4732_, lean_object* v___y_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_){
_start:
{
lean_object* v_res_4742_; 
v_res_4742_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(v_f_4726_, v_s_4727_, v_a_4728_, v_b_4729_, v___y_4730_, v___y_4731_, v___y_4732_, v___y_4733_, v___y_4734_, v___y_4735_, v___y_4736_, v___y_4737_, v___y_4738_, v___y_4739_, v___y_4740_);
lean_dec(v___y_4740_);
lean_dec_ref(v___y_4739_);
lean_dec(v___y_4738_);
lean_dec_ref(v___y_4737_);
lean_dec(v___y_4736_);
lean_dec_ref(v___y_4735_);
lean_dec(v___y_4734_);
lean_dec_ref(v___y_4733_);
lean_dec(v___y_4732_);
lean_dec(v___y_4731_);
lean_dec(v___y_4730_);
return v_res_4742_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(lean_object* v_map_4743_, lean_object* v_init_4744_, lean_object* v_f_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_){
_start:
{
lean_object* v___f_4758_; lean_object* v___x_4759_; 
v___f_4758_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed), 16, 1);
lean_closure_set(v___f_4758_, 0, v_f_4745_);
lean_inc_ref(v_map_4743_);
v___x_4759_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v___f_4758_, v_map_4743_, v_init_4744_, v___y_4746_, v___y_4747_, v___y_4748_, v___y_4749_, v___y_4750_, v___y_4751_, v___y_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_);
if (lean_ptr_tag(v___x_4759_) == 0)
{
lean_object* v_a_4760_; lean_object* v___x_4762_; uint8_t v_isShared_4763_; uint8_t v_isSharedCheck_4768_; 
v_a_4760_ = lean_ctor_get(v___x_4759_, 0);
v_isSharedCheck_4768_ = !lean_is_exclusive(v___x_4759_);
if (v_isSharedCheck_4768_ == 0)
{
v___x_4762_ = v___x_4759_;
v_isShared_4763_ = v_isSharedCheck_4768_;
goto v_resetjp_4761_;
}
else
{
lean_inc(v_a_4760_);
lean_dec(v___x_4759_);
v___x_4762_ = lean_box(0);
v_isShared_4763_ = v_isSharedCheck_4768_;
goto v_resetjp_4761_;
}
v_resetjp_4761_:
{
lean_object* v_a_4764_; lean_object* v___x_4766_; 
v_a_4764_ = lean_ctor_get(v_a_4760_, 0);
lean_inc(v_a_4764_);
lean_dec(v_a_4760_);
if (v_isShared_4763_ == 0)
{
lean_ctor_set(v___x_4762_, 0, v_a_4764_);
v___x_4766_ = v___x_4762_;
goto v_reusejp_4765_;
}
else
{
lean_object* v_reuseFailAlloc_4767_; 
v_reuseFailAlloc_4767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4767_, 0, v_a_4764_);
v___x_4766_ = v_reuseFailAlloc_4767_;
goto v_reusejp_4765_;
}
v_reusejp_4765_:
{
return v___x_4766_;
}
}
}
else
{
lean_object* v_a_4769_; lean_object* v___x_4771_; uint8_t v_isShared_4772_; uint8_t v_isSharedCheck_4776_; 
v_a_4769_ = lean_ctor_get(v___x_4759_, 0);
v_isSharedCheck_4776_ = !lean_is_exclusive(v___x_4759_);
if (v_isSharedCheck_4776_ == 0)
{
v___x_4771_ = v___x_4759_;
v_isShared_4772_ = v_isSharedCheck_4776_;
goto v_resetjp_4770_;
}
else
{
lean_inc(v_a_4769_);
lean_dec(v___x_4759_);
v___x_4771_ = lean_box(0);
v_isShared_4772_ = v_isSharedCheck_4776_;
goto v_resetjp_4770_;
}
v_resetjp_4770_:
{
lean_object* v___x_4774_; 
if (v_isShared_4772_ == 0)
{
v___x_4774_ = v___x_4771_;
goto v_reusejp_4773_;
}
else
{
lean_object* v_reuseFailAlloc_4775_; 
v_reuseFailAlloc_4775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4775_, 0, v_a_4769_);
v___x_4774_ = v_reuseFailAlloc_4775_;
goto v_reusejp_4773_;
}
v_reusejp_4773_:
{
return v___x_4774_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___boxed(lean_object* v_map_4777_, lean_object* v_init_4778_, lean_object* v_f_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_){
_start:
{
lean_object* v_res_4792_; 
v_res_4792_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4777_, v_init_4778_, v_f_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_, v___y_4786_, v___y_4787_, v___y_4788_, v___y_4789_, v___y_4790_);
lean_dec(v___y_4790_);
lean_dec_ref(v___y_4789_);
lean_dec(v___y_4788_);
lean_dec_ref(v___y_4787_);
lean_dec(v___y_4786_);
lean_dec_ref(v___y_4785_);
lean_dec(v___y_4784_);
lean_dec_ref(v___y_4783_);
lean_dec(v___y_4782_);
lean_dec(v___y_4781_);
lean_dec(v___y_4780_);
lean_dec_ref(v_map_4777_);
return v_res_4792_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1(void){
_start:
{
lean_object* v___x_4795_; 
v___x_4795_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_4795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(lean_object* v_u_4796_, lean_object* v_v_4797_, lean_object* v_k_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_, lean_object* v_a_4804_, lean_object* v_a_4805_, lean_object* v_a_4806_, lean_object* v_a_4807_, lean_object* v_a_4808_, lean_object* v_a_4809_){
_start:
{
lean_object* v___y_4812_; lean_object* v_ss_4813_; lean_object* v___y_4814_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v___y_4817_; lean_object* v___y_4818_; lean_object* v___y_4819_; lean_object* v___y_4820_; lean_object* v___y_4821_; lean_object* v___y_4822_; lean_object* v___y_4823_; lean_object* v___y_4824_; lean_object* v___f_4839_; lean_object* v___f_4840_; lean_object* v___x_4841_; 
lean_inc(v_v_4797_);
lean_inc_ref_n(v_k_4798_, 2);
v___f_4839_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed), 16, 2);
lean_closure_set(v___f_4839_, 0, v_k_4798_);
lean_closure_set(v___f_4839_, 1, v_v_4797_);
lean_inc(v_u_4796_);
v___f_4840_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed), 16, 2);
lean_closure_set(v___f_4840_, 0, v_k_4798_);
lean_closure_set(v___f_4840_, 1, v_u_4796_);
v___x_4841_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4799_, v_a_4800_, v_a_4808_);
if (lean_ptr_tag(v___x_4841_) == 0)
{
lean_object* v_a_4842_; lean_object* v_zero_x3f_4843_; lean_object* v___x_4844_; lean_object* v___y_4846_; lean_object* v___y_4847_; lean_object* v___y_4848_; lean_object* v___y_4849_; lean_object* v___y_4850_; lean_object* v___y_4851_; lean_object* v___y_4852_; lean_object* v___y_4853_; lean_object* v___y_4854_; lean_object* v___y_4855_; lean_object* v___y_4856_; lean_object* v___y_4857_; lean_object* v___y_4858_; lean_object* v_ts_4870_; lean_object* v___y_4871_; lean_object* v___y_4872_; lean_object* v___y_4873_; lean_object* v___y_4874_; lean_object* v___y_4875_; lean_object* v___y_4876_; lean_object* v___y_4877_; lean_object* v___y_4878_; lean_object* v___y_4879_; lean_object* v___y_4880_; lean_object* v___y_4881_; lean_object* v___x_4900_; uint8_t v___x_4901_; 
v_a_4842_ = lean_ctor_get(v___x_4841_, 0);
lean_inc(v_a_4842_);
lean_dec_ref_known(v___x_4841_, 1);
v_zero_x3f_4843_ = lean_ctor_get(v_a_4842_, 6);
lean_inc(v_zero_x3f_4843_);
lean_dec(v_a_4842_);
v___x_4844_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0));
lean_inc(v_v_4797_);
v___x_4900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4900_, 0, v_v_4797_);
v___x_4901_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4843_, v___x_4900_);
lean_dec_ref_known(v___x_4900_, 1);
if (v___x_4901_ == 0)
{
lean_object* v___x_4902_; lean_object* v___x_4903_; 
v___x_4902_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
v___x_4903_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4799_, v_a_4800_, v_a_4808_);
if (lean_ptr_tag(v___x_4903_) == 0)
{
lean_object* v_a_4904_; lean_object* v___y_4906_; lean_object* v_targets_4917_; lean_object* v_size_4918_; uint8_t v___x_4919_; 
v_a_4904_ = lean_ctor_get(v___x_4903_, 0);
lean_inc(v_a_4904_);
lean_dec_ref_known(v___x_4903_, 1);
v_targets_4917_ = lean_ctor_get(v_a_4904_, 9);
lean_inc_ref(v_targets_4917_);
lean_dec(v_a_4904_);
v_size_4918_ = lean_ctor_get(v_targets_4917_, 2);
v___x_4919_ = lean_nat_dec_lt(v_v_4797_, v_size_4918_);
if (v___x_4919_ == 0)
{
lean_object* v___x_4920_; 
lean_dec_ref(v_targets_4917_);
v___x_4920_ = l_outOfBounds___redArg(v___x_4902_);
v___y_4906_ = v___x_4920_;
goto v___jp_4905_;
}
else
{
lean_object* v___x_4921_; 
v___x_4921_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4902_, v_targets_4917_, v_v_4797_);
lean_dec_ref(v_targets_4917_);
v___y_4906_ = v___x_4921_;
goto v___jp_4905_;
}
v___jp_4905_:
{
lean_object* v___x_4907_; 
v___x_4907_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4906_, v___x_4844_, v___f_4840_, v_a_4799_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_, v_a_4804_, v_a_4805_, v_a_4806_, v_a_4807_, v_a_4808_, v_a_4809_);
lean_dec_ref(v___y_4906_);
if (lean_ptr_tag(v___x_4907_) == 0)
{
lean_object* v_a_4908_; 
v_a_4908_ = lean_ctor_get(v___x_4907_, 0);
lean_inc(v_a_4908_);
lean_dec_ref_known(v___x_4907_, 1);
v_ts_4870_ = v_a_4908_;
v___y_4871_ = v_a_4799_;
v___y_4872_ = v_a_4800_;
v___y_4873_ = v_a_4801_;
v___y_4874_ = v_a_4802_;
v___y_4875_ = v_a_4803_;
v___y_4876_ = v_a_4804_;
v___y_4877_ = v_a_4805_;
v___y_4878_ = v_a_4806_;
v___y_4879_ = v_a_4807_;
v___y_4880_ = v_a_4808_;
v___y_4881_ = v_a_4809_;
goto v___jp_4869_;
}
else
{
lean_object* v_a_4909_; lean_object* v___x_4911_; uint8_t v_isShared_4912_; uint8_t v_isSharedCheck_4916_; 
lean_dec(v_zero_x3f_4843_);
lean_dec_ref(v___f_4839_);
lean_dec_ref(v_k_4798_);
lean_dec(v_v_4797_);
lean_dec(v_u_4796_);
v_a_4909_ = lean_ctor_get(v___x_4907_, 0);
v_isSharedCheck_4916_ = !lean_is_exclusive(v___x_4907_);
if (v_isSharedCheck_4916_ == 0)
{
v___x_4911_ = v___x_4907_;
v_isShared_4912_ = v_isSharedCheck_4916_;
goto v_resetjp_4910_;
}
else
{
lean_inc(v_a_4909_);
lean_dec(v___x_4907_);
v___x_4911_ = lean_box(0);
v_isShared_4912_ = v_isSharedCheck_4916_;
goto v_resetjp_4910_;
}
v_resetjp_4910_:
{
lean_object* v___x_4914_; 
if (v_isShared_4912_ == 0)
{
v___x_4914_ = v___x_4911_;
goto v_reusejp_4913_;
}
else
{
lean_object* v_reuseFailAlloc_4915_; 
v_reuseFailAlloc_4915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4915_, 0, v_a_4909_);
v___x_4914_ = v_reuseFailAlloc_4915_;
goto v_reusejp_4913_;
}
v_reusejp_4913_:
{
return v___x_4914_;
}
}
}
}
}
else
{
lean_object* v_a_4922_; lean_object* v___x_4924_; uint8_t v_isShared_4925_; uint8_t v_isSharedCheck_4929_; 
lean_dec(v_zero_x3f_4843_);
lean_dec_ref(v___f_4840_);
lean_dec_ref(v___f_4839_);
lean_dec_ref(v_k_4798_);
lean_dec(v_v_4797_);
lean_dec(v_u_4796_);
v_a_4922_ = lean_ctor_get(v___x_4903_, 0);
v_isSharedCheck_4929_ = !lean_is_exclusive(v___x_4903_);
if (v_isSharedCheck_4929_ == 0)
{
v___x_4924_ = v___x_4903_;
v_isShared_4925_ = v_isSharedCheck_4929_;
goto v_resetjp_4923_;
}
else
{
lean_inc(v_a_4922_);
lean_dec(v___x_4903_);
v___x_4924_ = lean_box(0);
v_isShared_4925_ = v_isSharedCheck_4929_;
goto v_resetjp_4923_;
}
v_resetjp_4923_:
{
lean_object* v___x_4927_; 
if (v_isShared_4925_ == 0)
{
v___x_4927_ = v___x_4924_;
goto v_reusejp_4926_;
}
else
{
lean_object* v_reuseFailAlloc_4928_; 
v_reuseFailAlloc_4928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4928_, 0, v_a_4922_);
v___x_4927_ = v_reuseFailAlloc_4928_;
goto v_reusejp_4926_;
}
v_reusejp_4926_:
{
return v___x_4927_;
}
}
}
}
else
{
lean_dec_ref(v___f_4840_);
v_ts_4870_ = v___x_4844_;
v___y_4871_ = v_a_4799_;
v___y_4872_ = v_a_4800_;
v___y_4873_ = v_a_4801_;
v___y_4874_ = v_a_4802_;
v___y_4875_ = v_a_4803_;
v___y_4876_ = v_a_4804_;
v___y_4877_ = v_a_4805_;
v___y_4878_ = v_a_4806_;
v___y_4879_ = v_a_4807_;
v___y_4880_ = v_a_4808_;
v___y_4881_ = v_a_4809_;
goto v___jp_4869_;
}
v___jp_4845_:
{
lean_object* v___x_4859_; 
v___x_4859_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4858_, v___x_4844_, v___f_4839_, v___y_4848_, v___y_4849_, v___y_4850_, v___y_4851_, v___y_4847_, v___y_4852_, v___y_4846_, v___y_4857_, v___y_4854_, v___y_4855_, v___y_4853_);
lean_dec_ref(v___y_4858_);
if (lean_ptr_tag(v___x_4859_) == 0)
{
lean_object* v_a_4860_; 
v_a_4860_ = lean_ctor_get(v___x_4859_, 0);
lean_inc(v_a_4860_);
lean_dec_ref_known(v___x_4859_, 1);
v___y_4812_ = v___y_4856_;
v_ss_4813_ = v_a_4860_;
v___y_4814_ = v___y_4848_;
v___y_4815_ = v___y_4849_;
v___y_4816_ = v___y_4850_;
v___y_4817_ = v___y_4851_;
v___y_4818_ = v___y_4847_;
v___y_4819_ = v___y_4852_;
v___y_4820_ = v___y_4846_;
v___y_4821_ = v___y_4857_;
v___y_4822_ = v___y_4854_;
v___y_4823_ = v___y_4855_;
v___y_4824_ = v___y_4853_;
goto v___jp_4811_;
}
else
{
lean_object* v_a_4861_; lean_object* v___x_4863_; uint8_t v_isShared_4864_; uint8_t v_isSharedCheck_4868_; 
lean_dec_ref(v___y_4856_);
lean_dec_ref(v_k_4798_);
lean_dec(v_v_4797_);
lean_dec(v_u_4796_);
v_a_4861_ = lean_ctor_get(v___x_4859_, 0);
v_isSharedCheck_4868_ = !lean_is_exclusive(v___x_4859_);
if (v_isSharedCheck_4868_ == 0)
{
v___x_4863_ = v___x_4859_;
v_isShared_4864_ = v_isSharedCheck_4868_;
goto v_resetjp_4862_;
}
else
{
lean_inc(v_a_4861_);
lean_dec(v___x_4859_);
v___x_4863_ = lean_box(0);
v_isShared_4864_ = v_isSharedCheck_4868_;
goto v_resetjp_4862_;
}
v_resetjp_4862_:
{
lean_object* v___x_4866_; 
if (v_isShared_4864_ == 0)
{
v___x_4866_ = v___x_4863_;
goto v_reusejp_4865_;
}
else
{
lean_object* v_reuseFailAlloc_4867_; 
v_reuseFailAlloc_4867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4867_, 0, v_a_4861_);
v___x_4866_ = v_reuseFailAlloc_4867_;
goto v_reusejp_4865_;
}
v_reusejp_4865_:
{
return v___x_4866_;
}
}
}
}
v___jp_4869_:
{
lean_object* v___x_4882_; uint8_t v___x_4883_; 
lean_inc(v_u_4796_);
v___x_4882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4882_, 0, v_u_4796_);
v___x_4883_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4843_, v___x_4882_);
lean_dec_ref_known(v___x_4882_, 1);
lean_dec(v_zero_x3f_4843_);
if (v___x_4883_ == 0)
{
lean_object* v___x_4884_; lean_object* v___x_4885_; 
v___x_4884_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
v___x_4885_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v___y_4871_, v___y_4872_, v___y_4880_);
if (lean_ptr_tag(v___x_4885_) == 0)
{
lean_object* v_a_4886_; lean_object* v_sources_4887_; lean_object* v_size_4888_; uint8_t v___x_4889_; 
v_a_4886_ = lean_ctor_get(v___x_4885_, 0);
lean_inc(v_a_4886_);
lean_dec_ref_known(v___x_4885_, 1);
v_sources_4887_ = lean_ctor_get(v_a_4886_, 8);
lean_inc_ref(v_sources_4887_);
lean_dec(v_a_4886_);
v_size_4888_ = lean_ctor_get(v_sources_4887_, 2);
v___x_4889_ = lean_nat_dec_lt(v_u_4796_, v_size_4888_);
if (v___x_4889_ == 0)
{
lean_object* v___x_4890_; 
lean_dec_ref(v_sources_4887_);
v___x_4890_ = l_outOfBounds___redArg(v___x_4884_);
v___y_4846_ = v___y_4877_;
v___y_4847_ = v___y_4875_;
v___y_4848_ = v___y_4871_;
v___y_4849_ = v___y_4872_;
v___y_4850_ = v___y_4873_;
v___y_4851_ = v___y_4874_;
v___y_4852_ = v___y_4876_;
v___y_4853_ = v___y_4881_;
v___y_4854_ = v___y_4879_;
v___y_4855_ = v___y_4880_;
v___y_4856_ = v_ts_4870_;
v___y_4857_ = v___y_4878_;
v___y_4858_ = v___x_4890_;
goto v___jp_4845_;
}
else
{
lean_object* v___x_4891_; 
v___x_4891_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4884_, v_sources_4887_, v_u_4796_);
lean_dec_ref(v_sources_4887_);
v___y_4846_ = v___y_4877_;
v___y_4847_ = v___y_4875_;
v___y_4848_ = v___y_4871_;
v___y_4849_ = v___y_4872_;
v___y_4850_ = v___y_4873_;
v___y_4851_ = v___y_4874_;
v___y_4852_ = v___y_4876_;
v___y_4853_ = v___y_4881_;
v___y_4854_ = v___y_4879_;
v___y_4855_ = v___y_4880_;
v___y_4856_ = v_ts_4870_;
v___y_4857_ = v___y_4878_;
v___y_4858_ = v___x_4891_;
goto v___jp_4845_;
}
}
else
{
lean_object* v_a_4892_; lean_object* v___x_4894_; uint8_t v_isShared_4895_; uint8_t v_isSharedCheck_4899_; 
lean_dec_ref(v_ts_4870_);
lean_dec_ref(v___f_4839_);
lean_dec_ref(v_k_4798_);
lean_dec(v_v_4797_);
lean_dec(v_u_4796_);
v_a_4892_ = lean_ctor_get(v___x_4885_, 0);
v_isSharedCheck_4899_ = !lean_is_exclusive(v___x_4885_);
if (v_isSharedCheck_4899_ == 0)
{
v___x_4894_ = v___x_4885_;
v_isShared_4895_ = v_isSharedCheck_4899_;
goto v_resetjp_4893_;
}
else
{
lean_inc(v_a_4892_);
lean_dec(v___x_4885_);
v___x_4894_ = lean_box(0);
v_isShared_4895_ = v_isSharedCheck_4899_;
goto v_resetjp_4893_;
}
v_resetjp_4893_:
{
lean_object* v___x_4897_; 
if (v_isShared_4895_ == 0)
{
v___x_4897_ = v___x_4894_;
goto v_reusejp_4896_;
}
else
{
lean_object* v_reuseFailAlloc_4898_; 
v_reuseFailAlloc_4898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4898_, 0, v_a_4892_);
v___x_4897_ = v_reuseFailAlloc_4898_;
goto v_reusejp_4896_;
}
v_reusejp_4896_:
{
return v___x_4897_;
}
}
}
}
else
{
lean_dec_ref(v___f_4839_);
v___y_4812_ = v_ts_4870_;
v_ss_4813_ = v___x_4844_;
v___y_4814_ = v___y_4871_;
v___y_4815_ = v___y_4872_;
v___y_4816_ = v___y_4873_;
v___y_4817_ = v___y_4874_;
v___y_4818_ = v___y_4875_;
v___y_4819_ = v___y_4876_;
v___y_4820_ = v___y_4877_;
v___y_4821_ = v___y_4878_;
v___y_4822_ = v___y_4879_;
v___y_4823_ = v___y_4880_;
v___y_4824_ = v___y_4881_;
goto v___jp_4811_;
}
}
}
else
{
lean_object* v_a_4930_; lean_object* v___x_4932_; uint8_t v_isShared_4933_; uint8_t v_isSharedCheck_4937_; 
lean_dec_ref(v___f_4840_);
lean_dec_ref(v___f_4839_);
lean_dec_ref(v_k_4798_);
lean_dec(v_v_4797_);
lean_dec(v_u_4796_);
v_a_4930_ = lean_ctor_get(v___x_4841_, 0);
v_isSharedCheck_4937_ = !lean_is_exclusive(v___x_4841_);
if (v_isSharedCheck_4937_ == 0)
{
v___x_4932_ = v___x_4841_;
v_isShared_4933_ = v_isSharedCheck_4937_;
goto v_resetjp_4931_;
}
else
{
lean_inc(v_a_4930_);
lean_dec(v___x_4841_);
v___x_4932_ = lean_box(0);
v_isShared_4933_ = v_isSharedCheck_4937_;
goto v_resetjp_4931_;
}
v_resetjp_4931_:
{
lean_object* v___x_4935_; 
if (v_isShared_4933_ == 0)
{
v___x_4935_ = v___x_4932_;
goto v_reusejp_4934_;
}
else
{
lean_object* v_reuseFailAlloc_4936_; 
v_reuseFailAlloc_4936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4936_, 0, v_a_4930_);
v___x_4935_ = v_reuseFailAlloc_4936_;
goto v_reusejp_4934_;
}
v_reusejp_4934_:
{
return v___x_4935_;
}
}
}
v___jp_4811_:
{
lean_object* v___x_4825_; size_t v_sz_4826_; size_t v___x_4827_; lean_object* v___x_4828_; 
v___x_4825_ = lean_box(0);
v_sz_4826_ = lean_array_size(v___y_4812_);
v___x_4827_ = ((size_t)0ULL);
lean_inc(v_u_4796_);
v___x_4828_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v_k_4798_, v_u_4796_, v_v_4797_, v___y_4812_, v_sz_4826_, v___x_4827_, v___x_4825_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
if (lean_ptr_tag(v___x_4828_) == 0)
{
size_t v_sz_4829_; lean_object* v___x_4830_; 
lean_dec_ref_known(v___x_4828_, 1);
v_sz_4829_ = lean_array_size(v_ss_4813_);
v___x_4830_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_4798_, v_v_4797_, v_u_4796_, v___y_4812_, v_ss_4813_, v_sz_4829_, v___x_4827_, v___x_4825_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
lean_dec_ref(v_ss_4813_);
lean_dec_ref(v___y_4812_);
lean_dec(v_u_4796_);
if (lean_ptr_tag(v___x_4830_) == 0)
{
lean_object* v___x_4832_; uint8_t v_isShared_4833_; uint8_t v_isSharedCheck_4837_; 
v_isSharedCheck_4837_ = !lean_is_exclusive(v___x_4830_);
if (v_isSharedCheck_4837_ == 0)
{
lean_object* v_unused_4838_; 
v_unused_4838_ = lean_ctor_get(v___x_4830_, 0);
lean_dec(v_unused_4838_);
v___x_4832_ = v___x_4830_;
v_isShared_4833_ = v_isSharedCheck_4837_;
goto v_resetjp_4831_;
}
else
{
lean_dec(v___x_4830_);
v___x_4832_ = lean_box(0);
v_isShared_4833_ = v_isSharedCheck_4837_;
goto v_resetjp_4831_;
}
v_resetjp_4831_:
{
lean_object* v___x_4835_; 
if (v_isShared_4833_ == 0)
{
lean_ctor_set(v___x_4832_, 0, v___x_4825_);
v___x_4835_ = v___x_4832_;
goto v_reusejp_4834_;
}
else
{
lean_object* v_reuseFailAlloc_4836_; 
v_reuseFailAlloc_4836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4836_, 0, v___x_4825_);
v___x_4835_ = v_reuseFailAlloc_4836_;
goto v_reusejp_4834_;
}
v_reusejp_4834_:
{
return v___x_4835_;
}
}
}
else
{
return v___x_4830_;
}
}
else
{
lean_dec_ref(v_ss_4813_);
lean_dec_ref(v___y_4812_);
lean_dec_ref(v_k_4798_);
lean_dec(v_v_4797_);
lean_dec(v_u_4796_);
return v___x_4828_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___boxed(lean_object* v_u_4938_, lean_object* v_v_4939_, lean_object* v_k_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_, lean_object* v_a_4944_, lean_object* v_a_4945_, lean_object* v_a_4946_, lean_object* v_a_4947_, lean_object* v_a_4948_, lean_object* v_a_4949_, lean_object* v_a_4950_, lean_object* v_a_4951_, lean_object* v_a_4952_){
_start:
{
lean_object* v_res_4953_; 
v_res_4953_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_4938_, v_v_4939_, v_k_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_, v_a_4945_, v_a_4946_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_);
lean_dec(v_a_4951_);
lean_dec_ref(v_a_4950_);
lean_dec(v_a_4949_);
lean_dec_ref(v_a_4948_);
lean_dec(v_a_4947_);
lean_dec_ref(v_a_4946_);
lean_dec(v_a_4945_);
lean_dec_ref(v_a_4944_);
lean_dec(v_a_4943_);
lean_dec(v_a_4942_);
lean_dec(v_a_4941_);
return v_res_4953_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(lean_object* v_00_u03c3_4954_, lean_object* v_00_u03b2_4955_, lean_object* v_map_4956_, lean_object* v_init_4957_, lean_object* v_f_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_, lean_object* v___y_4966_, lean_object* v___y_4967_, lean_object* v___y_4968_, lean_object* v___y_4969_){
_start:
{
lean_object* v___x_4971_; 
v___x_4971_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4956_, v_init_4957_, v_f_4958_, v___y_4959_, v___y_4960_, v___y_4961_, v___y_4962_, v___y_4963_, v___y_4964_, v___y_4965_, v___y_4966_, v___y_4967_, v___y_4968_, v___y_4969_);
return v___x_4971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_4972_ = _args[0];
lean_object* v_00_u03b2_4973_ = _args[1];
lean_object* v_map_4974_ = _args[2];
lean_object* v_init_4975_ = _args[3];
lean_object* v_f_4976_ = _args[4];
lean_object* v___y_4977_ = _args[5];
lean_object* v___y_4978_ = _args[6];
lean_object* v___y_4979_ = _args[7];
lean_object* v___y_4980_ = _args[8];
lean_object* v___y_4981_ = _args[9];
lean_object* v___y_4982_ = _args[10];
lean_object* v___y_4983_ = _args[11];
lean_object* v___y_4984_ = _args[12];
lean_object* v___y_4985_ = _args[13];
lean_object* v___y_4986_ = _args[14];
lean_object* v___y_4987_ = _args[15];
lean_object* v___y_4988_ = _args[16];
_start:
{
lean_object* v_res_4989_; 
v_res_4989_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(v_00_u03c3_4972_, v_00_u03b2_4973_, v_map_4974_, v_init_4975_, v_f_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_, v___y_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_);
lean_dec(v___y_4987_);
lean_dec_ref(v___y_4986_);
lean_dec(v___y_4985_);
lean_dec_ref(v___y_4984_);
lean_dec(v___y_4983_);
lean_dec_ref(v___y_4982_);
lean_dec(v___y_4981_);
lean_dec_ref(v___y_4980_);
lean_dec(v___y_4979_);
lean_dec(v___y_4978_);
lean_dec(v___y_4977_);
lean_dec_ref(v_map_4974_);
return v_res_4989_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(lean_object* v_map_4990_, lean_object* v_f_4991_, lean_object* v_init_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_, lean_object* v___y_4995_, lean_object* v___y_4996_, lean_object* v___y_4997_, lean_object* v___y_4998_, lean_object* v___y_4999_, lean_object* v___y_5000_, lean_object* v___y_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_){
_start:
{
lean_object* v___x_5005_; 
v___x_5005_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4991_, v_map_4990_, v_init_4992_, v___y_4993_, v___y_4994_, v___y_4995_, v___y_4996_, v___y_4997_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_, v___y_5002_, v___y_5003_);
return v___x_5005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg___boxed(lean_object* v_map_5006_, lean_object* v_f_5007_, lean_object* v_init_5008_, lean_object* v___y_5009_, lean_object* v___y_5010_, lean_object* v___y_5011_, lean_object* v___y_5012_, lean_object* v___y_5013_, lean_object* v___y_5014_, lean_object* v___y_5015_, lean_object* v___y_5016_, lean_object* v___y_5017_, lean_object* v___y_5018_, lean_object* v___y_5019_, lean_object* v___y_5020_){
_start:
{
lean_object* v_res_5021_; 
v_res_5021_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(v_map_5006_, v_f_5007_, v_init_5008_, v___y_5009_, v___y_5010_, v___y_5011_, v___y_5012_, v___y_5013_, v___y_5014_, v___y_5015_, v___y_5016_, v___y_5017_, v___y_5018_, v___y_5019_);
lean_dec(v___y_5019_);
lean_dec_ref(v___y_5018_);
lean_dec(v___y_5017_);
lean_dec_ref(v___y_5016_);
lean_dec(v___y_5015_);
lean_dec_ref(v___y_5014_);
lean_dec(v___y_5013_);
lean_dec_ref(v___y_5012_);
lean_dec(v___y_5011_);
lean_dec(v___y_5010_);
lean_dec(v___y_5009_);
return v_res_5021_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(lean_object* v_00_u03c3_5022_, lean_object* v_00_u03c3_5023_, lean_object* v_00_u03b2_5024_, lean_object* v_map_5025_, lean_object* v_f_5026_, lean_object* v_init_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_){
_start:
{
lean_object* v___x_5040_; 
v___x_5040_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_5026_, v_map_5025_, v_init_5027_, v___y_5028_, v___y_5029_, v___y_5030_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_);
return v___x_5040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_5041_ = _args[0];
lean_object* v_00_u03c3_5042_ = _args[1];
lean_object* v_00_u03b2_5043_ = _args[2];
lean_object* v_map_5044_ = _args[3];
lean_object* v_f_5045_ = _args[4];
lean_object* v_init_5046_ = _args[5];
lean_object* v___y_5047_ = _args[6];
lean_object* v___y_5048_ = _args[7];
lean_object* v___y_5049_ = _args[8];
lean_object* v___y_5050_ = _args[9];
lean_object* v___y_5051_ = _args[10];
lean_object* v___y_5052_ = _args[11];
lean_object* v___y_5053_ = _args[12];
lean_object* v___y_5054_ = _args[13];
lean_object* v___y_5055_ = _args[14];
lean_object* v___y_5056_ = _args[15];
lean_object* v___y_5057_ = _args[16];
lean_object* v___y_5058_ = _args[17];
_start:
{
lean_object* v_res_5059_; 
v_res_5059_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(v_00_u03c3_5041_, v_00_u03c3_5042_, v_00_u03b2_5043_, v_map_5044_, v_f_5045_, v_init_5046_, v___y_5047_, v___y_5048_, v___y_5049_, v___y_5050_, v___y_5051_, v___y_5052_, v___y_5053_, v___y_5054_, v___y_5055_, v___y_5056_, v___y_5057_);
lean_dec(v___y_5057_);
lean_dec_ref(v___y_5056_);
lean_dec(v___y_5055_);
lean_dec_ref(v___y_5054_);
lean_dec(v___y_5053_);
lean_dec_ref(v___y_5052_);
lean_dec(v___y_5051_);
lean_dec_ref(v___y_5050_);
lean_dec(v___y_5049_);
lean_dec(v___y_5048_);
lean_dec(v___y_5047_);
return v_res_5059_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(lean_object* v_00_u03c3_5060_, lean_object* v_00_u03c3_5061_, lean_object* v_00_u03b1_5062_, lean_object* v_00_u03b2_5063_, lean_object* v_f_5064_, lean_object* v_x_5065_, lean_object* v_x_5066_, lean_object* v___y_5067_, lean_object* v___y_5068_, lean_object* v___y_5069_, lean_object* v___y_5070_, lean_object* v___y_5071_, lean_object* v___y_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_, lean_object* v___y_5075_, lean_object* v___y_5076_, lean_object* v___y_5077_){
_start:
{
lean_object* v___x_5079_; 
v___x_5079_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_5064_, v_x_5065_, v_x_5066_, v___y_5067_, v___y_5068_, v___y_5069_, v___y_5070_, v___y_5071_, v___y_5072_, v___y_5073_, v___y_5074_, v___y_5075_, v___y_5076_, v___y_5077_);
return v___x_5079_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_00_u03c3_5080_ = _args[0];
lean_object* v_00_u03c3_5081_ = _args[1];
lean_object* v_00_u03b1_5082_ = _args[2];
lean_object* v_00_u03b2_5083_ = _args[3];
lean_object* v_f_5084_ = _args[4];
lean_object* v_x_5085_ = _args[5];
lean_object* v_x_5086_ = _args[6];
lean_object* v___y_5087_ = _args[7];
lean_object* v___y_5088_ = _args[8];
lean_object* v___y_5089_ = _args[9];
lean_object* v___y_5090_ = _args[10];
lean_object* v___y_5091_ = _args[11];
lean_object* v___y_5092_ = _args[12];
lean_object* v___y_5093_ = _args[13];
lean_object* v___y_5094_ = _args[14];
lean_object* v___y_5095_ = _args[15];
lean_object* v___y_5096_ = _args[16];
lean_object* v___y_5097_ = _args[17];
lean_object* v___y_5098_ = _args[18];
_start:
{
lean_object* v_res_5099_; 
v_res_5099_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(v_00_u03c3_5080_, v_00_u03c3_5081_, v_00_u03b1_5082_, v_00_u03b2_5083_, v_f_5084_, v_x_5085_, v_x_5086_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_, v___y_5091_, v___y_5092_, v___y_5093_, v___y_5094_, v___y_5095_, v___y_5096_, v___y_5097_);
lean_dec(v___y_5097_);
lean_dec_ref(v___y_5096_);
lean_dec(v___y_5095_);
lean_dec_ref(v___y_5094_);
lean_dec(v___y_5093_);
lean_dec_ref(v___y_5092_);
lean_dec(v___y_5091_);
lean_dec_ref(v___y_5090_);
lean_dec(v___y_5089_);
lean_dec(v___y_5088_);
lean_dec(v___y_5087_);
return v_res_5099_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(lean_object* v_00_u03b1_5100_, lean_object* v_00_u03b2_5101_, lean_object* v_00_u03c3_5102_, lean_object* v_00_u03c3_5103_, lean_object* v_f_5104_, lean_object* v_as_5105_, size_t v_i_5106_, size_t v_stop_5107_, lean_object* v_b_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_, lean_object* v___y_5111_, lean_object* v___y_5112_, lean_object* v___y_5113_, lean_object* v___y_5114_, lean_object* v___y_5115_, lean_object* v___y_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_, lean_object* v___y_5119_){
_start:
{
lean_object* v___x_5121_; 
v___x_5121_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_5104_, v_as_5105_, v_i_5106_, v_stop_5107_, v_b_5108_, v___y_5109_, v___y_5110_, v___y_5111_, v___y_5112_, v___y_5113_, v___y_5114_, v___y_5115_, v___y_5116_, v___y_5117_, v___y_5118_, v___y_5119_);
return v___x_5121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___boxed(lean_object** _args){
lean_object* v_00_u03b1_5122_ = _args[0];
lean_object* v_00_u03b2_5123_ = _args[1];
lean_object* v_00_u03c3_5124_ = _args[2];
lean_object* v_00_u03c3_5125_ = _args[3];
lean_object* v_f_5126_ = _args[4];
lean_object* v_as_5127_ = _args[5];
lean_object* v_i_5128_ = _args[6];
lean_object* v_stop_5129_ = _args[7];
lean_object* v_b_5130_ = _args[8];
lean_object* v___y_5131_ = _args[9];
lean_object* v___y_5132_ = _args[10];
lean_object* v___y_5133_ = _args[11];
lean_object* v___y_5134_ = _args[12];
lean_object* v___y_5135_ = _args[13];
lean_object* v___y_5136_ = _args[14];
lean_object* v___y_5137_ = _args[15];
lean_object* v___y_5138_ = _args[16];
lean_object* v___y_5139_ = _args[17];
lean_object* v___y_5140_ = _args[18];
lean_object* v___y_5141_ = _args[19];
lean_object* v___y_5142_ = _args[20];
_start:
{
size_t v_i_boxed_5143_; size_t v_stop_boxed_5144_; lean_object* v_res_5145_; 
v_i_boxed_5143_ = lean_unbox_usize(v_i_5128_);
lean_dec(v_i_5128_);
v_stop_boxed_5144_ = lean_unbox_usize(v_stop_5129_);
lean_dec(v_stop_5129_);
v_res_5145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(v_00_u03b1_5122_, v_00_u03b2_5123_, v_00_u03c3_5124_, v_00_u03c3_5125_, v_f_5126_, v_as_5127_, v_i_boxed_5143_, v_stop_boxed_5144_, v_b_5130_, v___y_5131_, v___y_5132_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_, v___y_5141_);
lean_dec(v___y_5141_);
lean_dec_ref(v___y_5140_);
lean_dec(v___y_5139_);
lean_dec_ref(v___y_5138_);
lean_dec(v___y_5137_);
lean_dec_ref(v___y_5136_);
lean_dec(v___y_5135_);
lean_dec_ref(v___y_5134_);
lean_dec(v___y_5133_);
lean_dec(v___y_5132_);
lean_dec(v___y_5131_);
lean_dec_ref(v_as_5127_);
return v_res_5145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(lean_object* v_00_u03c3_5146_, lean_object* v_00_u03c3_5147_, lean_object* v_00_u03b1_5148_, lean_object* v_00_u03b2_5149_, lean_object* v_f_5150_, lean_object* v_keys_5151_, lean_object* v_vals_5152_, lean_object* v_heq_5153_, lean_object* v_i_5154_, lean_object* v_acc_5155_, lean_object* v___y_5156_, lean_object* v___y_5157_, lean_object* v___y_5158_, lean_object* v___y_5159_, lean_object* v___y_5160_, lean_object* v___y_5161_, lean_object* v___y_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_, lean_object* v___y_5165_, lean_object* v___y_5166_){
_start:
{
lean_object* v___x_5168_; 
v___x_5168_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_5150_, v_keys_5151_, v_vals_5152_, v_i_5154_, v_acc_5155_, v___y_5156_, v___y_5157_, v___y_5158_, v___y_5159_, v___y_5160_, v___y_5161_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_);
return v___x_5168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___boxed(lean_object** _args){
lean_object* v_00_u03c3_5169_ = _args[0];
lean_object* v_00_u03c3_5170_ = _args[1];
lean_object* v_00_u03b1_5171_ = _args[2];
lean_object* v_00_u03b2_5172_ = _args[3];
lean_object* v_f_5173_ = _args[4];
lean_object* v_keys_5174_ = _args[5];
lean_object* v_vals_5175_ = _args[6];
lean_object* v_heq_5176_ = _args[7];
lean_object* v_i_5177_ = _args[8];
lean_object* v_acc_5178_ = _args[9];
lean_object* v___y_5179_ = _args[10];
lean_object* v___y_5180_ = _args[11];
lean_object* v___y_5181_ = _args[12];
lean_object* v___y_5182_ = _args[13];
lean_object* v___y_5183_ = _args[14];
lean_object* v___y_5184_ = _args[15];
lean_object* v___y_5185_ = _args[16];
lean_object* v___y_5186_ = _args[17];
lean_object* v___y_5187_ = _args[18];
lean_object* v___y_5188_ = _args[19];
lean_object* v___y_5189_ = _args[20];
lean_object* v___y_5190_ = _args[21];
_start:
{
lean_object* v_res_5191_; 
v_res_5191_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(v_00_u03c3_5169_, v_00_u03c3_5170_, v_00_u03b1_5171_, v_00_u03b2_5172_, v_f_5173_, v_keys_5174_, v_vals_5175_, v_heq_5176_, v_i_5177_, v_acc_5178_, v___y_5179_, v___y_5180_, v___y_5181_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_);
lean_dec(v___y_5189_);
lean_dec_ref(v___y_5188_);
lean_dec(v___y_5187_);
lean_dec_ref(v___y_5186_);
lean_dec(v___y_5185_);
lean_dec_ref(v___y_5184_);
lean_dec(v___y_5183_);
lean_dec_ref(v___y_5182_);
lean_dec(v___y_5181_);
lean_dec(v___y_5180_);
lean_dec(v___y_5179_);
lean_dec_ref(v_vals_5175_);
lean_dec_ref(v_keys_5174_);
return v_res_5191_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_addEdge___closed__2(void){
_start:
{
lean_object* v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5200_; 
v___x_5198_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_5199_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_5200_ = l_Lean_Name_append(v___x_5199_, v___x_5198_);
return v___x_5200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge(lean_object* v_u_5201_, lean_object* v_v_5202_, lean_object* v_k_5203_, lean_object* v_h_5204_, lean_object* v_a_5205_, lean_object* v_a_5206_, lean_object* v_a_5207_, lean_object* v_a_5208_, lean_object* v_a_5209_, lean_object* v_a_5210_, lean_object* v_a_5211_, lean_object* v_a_5212_, lean_object* v_a_5213_, lean_object* v_a_5214_, lean_object* v_a_5215_){
_start:
{
lean_object* v___y_5218_; lean_object* v___y_5219_; lean_object* v___y_5220_; lean_object* v___y_5221_; lean_object* v___y_5222_; lean_object* v___y_5223_; lean_object* v___y_5224_; lean_object* v___y_5225_; lean_object* v___y_5226_; lean_object* v___y_5227_; lean_object* v___y_5228_; lean_object* v___y_5256_; lean_object* v___y_5257_; lean_object* v___y_5258_; lean_object* v___y_5259_; lean_object* v___y_5260_; lean_object* v___y_5261_; lean_object* v___y_5262_; lean_object* v___y_5263_; lean_object* v___y_5264_; lean_object* v___y_5265_; lean_object* v___y_5266_; lean_object* v___x_5293_; 
v___x_5293_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_5206_);
if (lean_ptr_tag(v___x_5293_) == 0)
{
lean_object* v_a_5294_; lean_object* v___x_5296_; uint8_t v_isShared_5297_; uint8_t v_isSharedCheck_5371_; 
v_a_5294_ = lean_ctor_get(v___x_5293_, 0);
v_isSharedCheck_5371_ = !lean_is_exclusive(v___x_5293_);
if (v_isSharedCheck_5371_ == 0)
{
v___x_5296_ = v___x_5293_;
v_isShared_5297_ = v_isSharedCheck_5371_;
goto v_resetjp_5295_;
}
else
{
lean_inc(v_a_5294_);
lean_dec(v___x_5293_);
v___x_5296_ = lean_box(0);
v_isShared_5297_ = v_isSharedCheck_5371_;
goto v_resetjp_5295_;
}
v_resetjp_5295_:
{
uint8_t v___x_5298_; 
v___x_5298_ = lean_unbox(v_a_5294_);
lean_dec(v_a_5294_);
if (v___x_5298_ == 0)
{
uint8_t v___x_5299_; 
lean_del_object(v___x_5296_);
v___x_5299_ = lean_nat_dec_eq(v_u_5201_, v_v_5202_);
if (v___x_5299_ == 0)
{
lean_object* v_toCold_5300_; lean_object* v_options_5301_; uint8_t v_hasTrace_5302_; 
v_toCold_5300_ = lean_ctor_get(v_a_5214_, 0);
v_options_5301_ = lean_ctor_get(v_toCold_5300_, 2);
v_hasTrace_5302_ = lean_ctor_get_uint8(v_options_5301_, sizeof(void*)*1);
if (v_hasTrace_5302_ == 0)
{
v___y_5256_ = v_a_5205_;
v___y_5257_ = v_a_5206_;
v___y_5258_ = v_a_5207_;
v___y_5259_ = v_a_5208_;
v___y_5260_ = v_a_5209_;
v___y_5261_ = v_a_5210_;
v___y_5262_ = v_a_5211_;
v___y_5263_ = v_a_5212_;
v___y_5264_ = v_a_5213_;
v___y_5265_ = v_a_5214_;
v___y_5266_ = v_a_5215_;
goto v___jp_5255_;
}
else
{
lean_object* v_inheritedTraceOptions_5303_; lean_object* v___x_5304_; lean_object* v___x_5305_; uint8_t v___x_5306_; 
v_inheritedTraceOptions_5303_ = lean_ctor_get(v_toCold_5300_, 11);
v___x_5304_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_5305_ = lean_obj_once(&l_Lean_Meta_Grind_Order_addEdge___closed__2, &l_Lean_Meta_Grind_Order_addEdge___closed__2_once, _init_l_Lean_Meta_Grind_Order_addEdge___closed__2);
v___x_5306_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5303_, v_options_5301_, v___x_5305_);
if (v___x_5306_ == 0)
{
v___y_5256_ = v_a_5205_;
v___y_5257_ = v_a_5206_;
v___y_5258_ = v_a_5207_;
v___y_5259_ = v_a_5208_;
v___y_5260_ = v_a_5209_;
v___y_5261_ = v_a_5210_;
v___y_5262_ = v_a_5211_;
v___y_5263_ = v_a_5212_;
v___y_5264_ = v_a_5213_;
v___y_5265_ = v_a_5214_;
v___y_5266_ = v_a_5215_;
goto v___jp_5255_;
}
else
{
lean_object* v___x_5307_; 
v___x_5307_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5201_, v_a_5205_, v_a_5206_, v_a_5214_);
if (lean_ptr_tag(v___x_5307_) == 0)
{
lean_object* v_a_5308_; lean_object* v___x_5309_; 
v_a_5308_ = lean_ctor_get(v___x_5307_, 0);
lean_inc(v_a_5308_);
lean_dec_ref_known(v___x_5307_, 1);
v___x_5309_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5202_, v_a_5205_, v_a_5206_, v_a_5214_);
if (lean_ptr_tag(v___x_5309_) == 0)
{
lean_object* v_a_5310_; lean_object* v_k_5311_; uint8_t v_strict_5312_; lean_object* v___x_5313_; lean_object* v___x_5314_; lean_object* v___x_5315_; lean_object* v___x_5316_; lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___y_5320_; 
v_a_5310_ = lean_ctor_get(v___x_5309_, 0);
lean_inc(v_a_5310_);
lean_dec_ref_known(v___x_5309_, 1);
v_k_5311_ = lean_ctor_get(v_k_5203_, 0);
v_strict_5312_ = lean_ctor_get_uint8(v_k_5203_, sizeof(void*)*1);
v___x_5313_ = l_Lean_MessageData_ofExpr(v_a_5308_);
v___x_5314_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_5315_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5315_, 0, v___x_5313_);
lean_ctor_set(v___x_5315_, 1, v___x_5314_);
v___x_5316_ = l_Lean_MessageData_ofExpr(v_a_5310_);
v___x_5317_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5317_, 0, v___x_5315_);
lean_ctor_set(v___x_5317_, 1, v___x_5316_);
v___x_5318_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5318_, 0, v___x_5317_);
lean_ctor_set(v___x_5318_, 1, v___x_5314_);
if (v_strict_5312_ == 0)
{
lean_object* v___x_5325_; 
v___x_5325_ = l_Int_repr(v_k_5311_);
v___y_5320_ = v___x_5325_;
goto v___jp_5319_;
}
else
{
lean_object* v___x_5326_; lean_object* v___x_5327_; lean_object* v___x_5328_; 
v___x_5326_ = l_Int_repr(v_k_5311_);
v___x_5327_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_5328_ = lean_string_append(v___x_5326_, v___x_5327_);
v___y_5320_ = v___x_5328_;
goto v___jp_5319_;
}
v___jp_5319_:
{
lean_object* v___x_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; 
v___x_5321_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5321_, 0, v___y_5320_);
v___x_5322_ = l_Lean_MessageData_ofFormat(v___x_5321_);
v___x_5323_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5323_, 0, v___x_5318_);
lean_ctor_set(v___x_5323_, 1, v___x_5322_);
v___x_5324_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_5304_, v___x_5323_, v_a_5212_, v_a_5213_, v_a_5214_, v_a_5215_);
if (lean_ptr_tag(v___x_5324_) == 0)
{
lean_dec_ref_known(v___x_5324_, 1);
v___y_5256_ = v_a_5205_;
v___y_5257_ = v_a_5206_;
v___y_5258_ = v_a_5207_;
v___y_5259_ = v_a_5208_;
v___y_5260_ = v_a_5209_;
v___y_5261_ = v_a_5210_;
v___y_5262_ = v_a_5211_;
v___y_5263_ = v_a_5212_;
v___y_5264_ = v_a_5213_;
v___y_5265_ = v_a_5214_;
v___y_5266_ = v_a_5215_;
goto v___jp_5255_;
}
else
{
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
return v___x_5324_;
}
}
}
else
{
lean_object* v_a_5329_; lean_object* v___x_5331_; uint8_t v_isShared_5332_; uint8_t v_isSharedCheck_5336_; 
lean_dec(v_a_5308_);
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
v_a_5329_ = lean_ctor_get(v___x_5309_, 0);
v_isSharedCheck_5336_ = !lean_is_exclusive(v___x_5309_);
if (v_isSharedCheck_5336_ == 0)
{
v___x_5331_ = v___x_5309_;
v_isShared_5332_ = v_isSharedCheck_5336_;
goto v_resetjp_5330_;
}
else
{
lean_inc(v_a_5329_);
lean_dec(v___x_5309_);
v___x_5331_ = lean_box(0);
v_isShared_5332_ = v_isSharedCheck_5336_;
goto v_resetjp_5330_;
}
v_resetjp_5330_:
{
lean_object* v___x_5334_; 
if (v_isShared_5332_ == 0)
{
v___x_5334_ = v___x_5331_;
goto v_reusejp_5333_;
}
else
{
lean_object* v_reuseFailAlloc_5335_; 
v_reuseFailAlloc_5335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5335_, 0, v_a_5329_);
v___x_5334_ = v_reuseFailAlloc_5335_;
goto v_reusejp_5333_;
}
v_reusejp_5333_:
{
return v___x_5334_;
}
}
}
}
else
{
lean_object* v_a_5337_; lean_object* v___x_5339_; uint8_t v_isShared_5340_; uint8_t v_isSharedCheck_5344_; 
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
v_a_5337_ = lean_ctor_get(v___x_5307_, 0);
v_isSharedCheck_5344_ = !lean_is_exclusive(v___x_5307_);
if (v_isSharedCheck_5344_ == 0)
{
v___x_5339_ = v___x_5307_;
v_isShared_5340_ = v_isSharedCheck_5344_;
goto v_resetjp_5338_;
}
else
{
lean_inc(v_a_5337_);
lean_dec(v___x_5307_);
v___x_5339_ = lean_box(0);
v_isShared_5340_ = v_isSharedCheck_5344_;
goto v_resetjp_5338_;
}
v_resetjp_5338_:
{
lean_object* v___x_5342_; 
if (v_isShared_5340_ == 0)
{
v___x_5342_ = v___x_5339_;
goto v_reusejp_5341_;
}
else
{
lean_object* v_reuseFailAlloc_5343_; 
v_reuseFailAlloc_5343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5343_, 0, v_a_5337_);
v___x_5342_ = v_reuseFailAlloc_5343_;
goto v_reusejp_5341_;
}
v_reusejp_5341_:
{
return v___x_5342_;
}
}
}
}
}
}
else
{
uint8_t v___x_5345_; 
lean_dec(v_v_5202_);
v___x_5345_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v_k_5203_);
if (v___x_5345_ == 0)
{
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_u_5201_);
goto v___jp_5290_;
}
else
{
lean_object* v___x_5346_; 
v___x_5346_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5201_, v_a_5205_, v_a_5206_, v_a_5214_);
lean_dec(v_u_5201_);
if (lean_ptr_tag(v___x_5346_) == 0)
{
lean_object* v_a_5347_; lean_object* v___x_5348_; 
v_a_5347_ = lean_ctor_get(v___x_5346_, 0);
lean_inc(v_a_5347_);
lean_dec_ref_known(v___x_5346_, 1);
v___x_5348_ = l_Lean_Meta_Grind_Order_mkSelfUnsatProof(v_a_5347_, v_k_5203_, v_h_5204_, v_a_5205_, v_a_5206_, v_a_5207_, v_a_5208_, v_a_5209_, v_a_5210_, v_a_5211_, v_a_5212_, v_a_5213_, v_a_5214_, v_a_5215_);
lean_dec_ref(v_k_5203_);
if (lean_ptr_tag(v___x_5348_) == 0)
{
lean_object* v_a_5349_; lean_object* v___x_5350_; 
v_a_5349_ = lean_ctor_get(v___x_5348_, 0);
lean_inc(v_a_5349_);
lean_dec_ref_known(v___x_5348_, 1);
v___x_5350_ = l_Lean_Meta_Grind_closeGoal(v_a_5349_, v_a_5206_, v_a_5207_, v_a_5208_, v_a_5209_, v_a_5210_, v_a_5211_, v_a_5212_, v_a_5213_, v_a_5214_, v_a_5215_);
if (lean_ptr_tag(v___x_5350_) == 0)
{
lean_dec_ref_known(v___x_5350_, 1);
goto v___jp_5290_;
}
else
{
return v___x_5350_;
}
}
else
{
lean_object* v_a_5351_; lean_object* v___x_5353_; uint8_t v_isShared_5354_; uint8_t v_isSharedCheck_5358_; 
v_a_5351_ = lean_ctor_get(v___x_5348_, 0);
v_isSharedCheck_5358_ = !lean_is_exclusive(v___x_5348_);
if (v_isSharedCheck_5358_ == 0)
{
v___x_5353_ = v___x_5348_;
v_isShared_5354_ = v_isSharedCheck_5358_;
goto v_resetjp_5352_;
}
else
{
lean_inc(v_a_5351_);
lean_dec(v___x_5348_);
v___x_5353_ = lean_box(0);
v_isShared_5354_ = v_isSharedCheck_5358_;
goto v_resetjp_5352_;
}
v_resetjp_5352_:
{
lean_object* v___x_5356_; 
if (v_isShared_5354_ == 0)
{
v___x_5356_ = v___x_5353_;
goto v_reusejp_5355_;
}
else
{
lean_object* v_reuseFailAlloc_5357_; 
v_reuseFailAlloc_5357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5357_, 0, v_a_5351_);
v___x_5356_ = v_reuseFailAlloc_5357_;
goto v_reusejp_5355_;
}
v_reusejp_5355_:
{
return v___x_5356_;
}
}
}
}
else
{
lean_object* v_a_5359_; lean_object* v___x_5361_; uint8_t v_isShared_5362_; uint8_t v_isSharedCheck_5366_; 
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
v_a_5359_ = lean_ctor_get(v___x_5346_, 0);
v_isSharedCheck_5366_ = !lean_is_exclusive(v___x_5346_);
if (v_isSharedCheck_5366_ == 0)
{
v___x_5361_ = v___x_5346_;
v_isShared_5362_ = v_isSharedCheck_5366_;
goto v_resetjp_5360_;
}
else
{
lean_inc(v_a_5359_);
lean_dec(v___x_5346_);
v___x_5361_ = lean_box(0);
v_isShared_5362_ = v_isSharedCheck_5366_;
goto v_resetjp_5360_;
}
v_resetjp_5360_:
{
lean_object* v___x_5364_; 
if (v_isShared_5362_ == 0)
{
v___x_5364_ = v___x_5361_;
goto v_reusejp_5363_;
}
else
{
lean_object* v_reuseFailAlloc_5365_; 
v_reuseFailAlloc_5365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5365_, 0, v_a_5359_);
v___x_5364_ = v_reuseFailAlloc_5365_;
goto v_reusejp_5363_;
}
v_reusejp_5363_:
{
return v___x_5364_;
}
}
}
}
}
}
else
{
lean_object* v___x_5367_; lean_object* v___x_5369_; 
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
v___x_5367_ = lean_box(0);
if (v_isShared_5297_ == 0)
{
lean_ctor_set(v___x_5296_, 0, v___x_5367_);
v___x_5369_ = v___x_5296_;
goto v_reusejp_5368_;
}
else
{
lean_object* v_reuseFailAlloc_5370_; 
v_reuseFailAlloc_5370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5370_, 0, v___x_5367_);
v___x_5369_ = v_reuseFailAlloc_5370_;
goto v_reusejp_5368_;
}
v_reusejp_5368_:
{
return v___x_5369_;
}
}
}
}
else
{
lean_object* v_a_5372_; lean_object* v___x_5374_; uint8_t v_isShared_5375_; uint8_t v_isSharedCheck_5379_; 
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
v_a_5372_ = lean_ctor_get(v___x_5293_, 0);
v_isSharedCheck_5379_ = !lean_is_exclusive(v___x_5293_);
if (v_isSharedCheck_5379_ == 0)
{
v___x_5374_ = v___x_5293_;
v_isShared_5375_ = v_isSharedCheck_5379_;
goto v_resetjp_5373_;
}
else
{
lean_inc(v_a_5372_);
lean_dec(v___x_5293_);
v___x_5374_ = lean_box(0);
v_isShared_5375_ = v_isSharedCheck_5379_;
goto v_resetjp_5373_;
}
v_resetjp_5373_:
{
lean_object* v___x_5377_; 
if (v_isShared_5375_ == 0)
{
v___x_5377_ = v___x_5374_;
goto v_reusejp_5376_;
}
else
{
lean_object* v_reuseFailAlloc_5378_; 
v_reuseFailAlloc_5378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5378_, 0, v_a_5372_);
v___x_5377_ = v_reuseFailAlloc_5378_;
goto v_reusejp_5376_;
}
v_reusejp_5376_:
{
return v___x_5377_;
}
}
}
v___jp_5217_:
{
lean_object* v___x_5229_; 
v___x_5229_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_5201_, v_v_5202_, v_k_5203_, v___y_5218_, v___y_5219_, v___y_5227_);
if (lean_ptr_tag(v___x_5229_) == 0)
{
lean_object* v_a_5230_; lean_object* v___x_5232_; uint8_t v_isShared_5233_; uint8_t v_isSharedCheck_5246_; 
v_a_5230_ = lean_ctor_get(v___x_5229_, 0);
v_isSharedCheck_5246_ = !lean_is_exclusive(v___x_5229_);
if (v_isSharedCheck_5246_ == 0)
{
v___x_5232_ = v___x_5229_;
v_isShared_5233_ = v_isSharedCheck_5246_;
goto v_resetjp_5231_;
}
else
{
lean_inc(v_a_5230_);
lean_dec(v___x_5229_);
v___x_5232_ = lean_box(0);
v_isShared_5233_ = v_isSharedCheck_5246_;
goto v_resetjp_5231_;
}
v_resetjp_5231_:
{
uint8_t v___x_5234_; 
v___x_5234_ = lean_unbox(v_a_5230_);
lean_dec(v_a_5230_);
if (v___x_5234_ == 0)
{
lean_object* v___x_5235_; lean_object* v___x_5237_; 
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
v___x_5235_ = lean_box(0);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 0, v___x_5235_);
v___x_5237_ = v___x_5232_;
goto v_reusejp_5236_;
}
else
{
lean_object* v_reuseFailAlloc_5238_; 
v_reuseFailAlloc_5238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5238_, 0, v___x_5235_);
v___x_5237_ = v_reuseFailAlloc_5238_;
goto v_reusejp_5236_;
}
v_reusejp_5236_:
{
return v___x_5237_;
}
}
else
{
lean_object* v___x_5239_; 
lean_del_object(v___x_5232_);
lean_inc_ref(v_k_5203_);
lean_inc(v_v_5202_);
lean_inc(v_u_5201_);
v___x_5239_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_5201_, v_v_5202_, v_k_5203_, v___y_5218_, v___y_5219_);
if (lean_ptr_tag(v___x_5239_) == 0)
{
lean_object* v___x_5240_; lean_object* v___x_5241_; 
lean_dec_ref_known(v___x_5239_, 1);
lean_inc_ref(v_k_5203_);
lean_inc_n(v_u_5201_, 2);
v___x_5240_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5240_, 0, v_u_5201_);
lean_ctor_set(v___x_5240_, 1, v_k_5203_);
lean_ctor_set(v___x_5240_, 2, v_h_5204_);
lean_inc(v_v_5202_);
v___x_5241_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_5201_, v_v_5202_, v___x_5240_, v___y_5218_, v___y_5219_);
if (lean_ptr_tag(v___x_5241_) == 0)
{
lean_object* v___x_5242_; 
lean_dec_ref_known(v___x_5241_, 1);
lean_inc(v_v_5202_);
lean_inc(v_u_5201_);
v___x_5242_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_5201_, v_v_5202_, v_k_5203_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
if (lean_ptr_tag(v___x_5242_) == 0)
{
lean_object* v___x_5243_; 
lean_dec_ref_known(v___x_5242_, 1);
lean_inc_ref(v_k_5203_);
lean_inc(v_v_5202_);
lean_inc(v_u_5201_);
v___x_5243_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_5201_, v_v_5202_, v_k_5203_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
if (lean_ptr_tag(v___x_5243_) == 0)
{
lean_object* v___x_5244_; 
lean_dec_ref_known(v___x_5243_, 1);
v___x_5244_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_5201_, v_v_5202_, v_k_5203_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
if (lean_ptr_tag(v___x_5244_) == 0)
{
lean_object* v___x_5245_; 
lean_dec_ref_known(v___x_5244_, 1);
v___x_5245_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
return v___x_5245_;
}
else
{
return v___x_5244_;
}
}
else
{
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
return v___x_5243_;
}
}
else
{
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
return v___x_5242_;
}
}
else
{
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
return v___x_5241_;
}
}
else
{
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
return v___x_5239_;
}
}
}
}
else
{
lean_object* v_a_5247_; lean_object* v___x_5249_; uint8_t v_isShared_5250_; uint8_t v_isSharedCheck_5254_; 
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
v_a_5247_ = lean_ctor_get(v___x_5229_, 0);
v_isSharedCheck_5254_ = !lean_is_exclusive(v___x_5229_);
if (v_isSharedCheck_5254_ == 0)
{
v___x_5249_ = v___x_5229_;
v_isShared_5250_ = v_isSharedCheck_5254_;
goto v_resetjp_5248_;
}
else
{
lean_inc(v_a_5247_);
lean_dec(v___x_5229_);
v___x_5249_ = lean_box(0);
v_isShared_5250_ = v_isSharedCheck_5254_;
goto v_resetjp_5248_;
}
v_resetjp_5248_:
{
lean_object* v___x_5252_; 
if (v_isShared_5250_ == 0)
{
v___x_5252_ = v___x_5249_;
goto v_reusejp_5251_;
}
else
{
lean_object* v_reuseFailAlloc_5253_; 
v_reuseFailAlloc_5253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5253_, 0, v_a_5247_);
v___x_5252_ = v_reuseFailAlloc_5253_;
goto v_reusejp_5251_;
}
v_reusejp_5251_:
{
return v___x_5252_;
}
}
}
}
v___jp_5255_:
{
lean_object* v___x_5267_; 
v___x_5267_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_5202_, v_u_5201_, v___y_5256_, v___y_5257_, v___y_5265_);
if (lean_ptr_tag(v___x_5267_) == 0)
{
lean_object* v_a_5268_; 
v_a_5268_ = lean_ctor_get(v___x_5267_, 0);
lean_inc(v_a_5268_);
lean_dec_ref_known(v___x_5267_, 1);
if (lean_obj_tag(v_a_5268_) == 1)
{
lean_object* v_val_5269_; lean_object* v___x_5270_; uint8_t v___x_5271_; 
v_val_5269_ = lean_ctor_get(v_a_5268_, 0);
lean_inc_n(v_val_5269_, 2);
lean_dec_ref_known(v_a_5268_, 1);
v___x_5270_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_5203_, v_val_5269_);
v___x_5271_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_5270_);
lean_dec_ref(v___x_5270_);
if (v___x_5271_ == 0)
{
lean_dec(v_val_5269_);
v___y_5218_ = v___y_5256_;
v___y_5219_ = v___y_5257_;
v___y_5220_ = v___y_5258_;
v___y_5221_ = v___y_5259_;
v___y_5222_ = v___y_5260_;
v___y_5223_ = v___y_5261_;
v___y_5224_ = v___y_5262_;
v___y_5225_ = v___y_5263_;
v___y_5226_ = v___y_5264_;
v___y_5227_ = v___y_5265_;
v___y_5228_ = v___y_5266_;
goto v___jp_5217_;
}
else
{
lean_object* v___x_5272_; 
v___x_5272_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(v_u_5201_, v_v_5202_, v_k_5203_, v_h_5204_, v_val_5269_, v___y_5256_, v___y_5257_, v___y_5258_, v___y_5259_, v___y_5260_, v___y_5261_, v___y_5262_, v___y_5263_, v___y_5264_, v___y_5265_, v___y_5266_);
lean_dec(v_val_5269_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
if (lean_ptr_tag(v___x_5272_) == 0)
{
lean_object* v___x_5274_; uint8_t v_isShared_5275_; uint8_t v_isSharedCheck_5280_; 
v_isSharedCheck_5280_ = !lean_is_exclusive(v___x_5272_);
if (v_isSharedCheck_5280_ == 0)
{
lean_object* v_unused_5281_; 
v_unused_5281_ = lean_ctor_get(v___x_5272_, 0);
lean_dec(v_unused_5281_);
v___x_5274_ = v___x_5272_;
v_isShared_5275_ = v_isSharedCheck_5280_;
goto v_resetjp_5273_;
}
else
{
lean_dec(v___x_5272_);
v___x_5274_ = lean_box(0);
v_isShared_5275_ = v_isSharedCheck_5280_;
goto v_resetjp_5273_;
}
v_resetjp_5273_:
{
lean_object* v___x_5276_; lean_object* v___x_5278_; 
v___x_5276_ = lean_box(0);
if (v_isShared_5275_ == 0)
{
lean_ctor_set(v___x_5274_, 0, v___x_5276_);
v___x_5278_ = v___x_5274_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5279_; 
v_reuseFailAlloc_5279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5279_, 0, v___x_5276_);
v___x_5278_ = v_reuseFailAlloc_5279_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
return v___x_5278_;
}
}
}
else
{
return v___x_5272_;
}
}
}
else
{
lean_dec(v_a_5268_);
v___y_5218_ = v___y_5256_;
v___y_5219_ = v___y_5257_;
v___y_5220_ = v___y_5258_;
v___y_5221_ = v___y_5259_;
v___y_5222_ = v___y_5260_;
v___y_5223_ = v___y_5261_;
v___y_5224_ = v___y_5262_;
v___y_5225_ = v___y_5263_;
v___y_5226_ = v___y_5264_;
v___y_5227_ = v___y_5265_;
v___y_5228_ = v___y_5266_;
goto v___jp_5217_;
}
}
else
{
lean_object* v_a_5282_; lean_object* v___x_5284_; uint8_t v_isShared_5285_; uint8_t v_isSharedCheck_5289_; 
lean_dec_ref(v_h_5204_);
lean_dec_ref(v_k_5203_);
lean_dec(v_v_5202_);
lean_dec(v_u_5201_);
v_a_5282_ = lean_ctor_get(v___x_5267_, 0);
v_isSharedCheck_5289_ = !lean_is_exclusive(v___x_5267_);
if (v_isSharedCheck_5289_ == 0)
{
v___x_5284_ = v___x_5267_;
v_isShared_5285_ = v_isSharedCheck_5289_;
goto v_resetjp_5283_;
}
else
{
lean_inc(v_a_5282_);
lean_dec(v___x_5267_);
v___x_5284_ = lean_box(0);
v_isShared_5285_ = v_isSharedCheck_5289_;
goto v_resetjp_5283_;
}
v_resetjp_5283_:
{
lean_object* v___x_5287_; 
if (v_isShared_5285_ == 0)
{
v___x_5287_ = v___x_5284_;
goto v_reusejp_5286_;
}
else
{
lean_object* v_reuseFailAlloc_5288_; 
v_reuseFailAlloc_5288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5288_, 0, v_a_5282_);
v___x_5287_ = v_reuseFailAlloc_5288_;
goto v_reusejp_5286_;
}
v_reusejp_5286_:
{
return v___x_5287_;
}
}
}
}
v___jp_5290_:
{
lean_object* v___x_5291_; lean_object* v___x_5292_; 
v___x_5291_ = lean_box(0);
v___x_5292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5292_, 0, v___x_5291_);
return v___x_5292_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge___boxed(lean_object* v_u_5380_, lean_object* v_v_5381_, lean_object* v_k_5382_, lean_object* v_h_5383_, lean_object* v_a_5384_, lean_object* v_a_5385_, lean_object* v_a_5386_, lean_object* v_a_5387_, lean_object* v_a_5388_, lean_object* v_a_5389_, lean_object* v_a_5390_, lean_object* v_a_5391_, lean_object* v_a_5392_, lean_object* v_a_5393_, lean_object* v_a_5394_, lean_object* v_a_5395_){
_start:
{
lean_object* v_res_5396_; 
v_res_5396_ = l_Lean_Meta_Grind_Order_addEdge(v_u_5380_, v_v_5381_, v_k_5382_, v_h_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_);
lean_dec(v_a_5394_);
lean_dec_ref(v_a_5393_);
lean_dec(v_a_5392_);
lean_dec_ref(v_a_5391_);
lean_dec(v_a_5390_);
lean_dec_ref(v_a_5389_);
lean_dec(v_a_5388_);
lean_dec_ref(v_a_5387_);
lean_dec(v_a_5386_);
lean_dec(v_a_5385_);
lean_dec(v_a_5384_);
return v_res_5396_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2(void){
_start:
{
lean_object* v___x_5403_; lean_object* v___x_5404_; lean_object* v___x_5405_; 
v___x_5403_ = lean_box(0);
v___x_5404_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1));
v___x_5405_ = l_Lean_mkConst(v___x_5404_, v___x_5403_);
return v___x_5405_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5(void){
_start:
{
lean_object* v_cls_5411_; lean_object* v___x_5412_; lean_object* v___x_5413_; 
v_cls_5411_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5412_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_5413_ = l_Lean_Name_append(v___x_5412_, v_cls_5411_);
return v___x_5413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(lean_object* v_c_5414_, lean_object* v_e_5415_, lean_object* v_he_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_, lean_object* v_a_5419_, lean_object* v_a_5420_, lean_object* v_a_5421_, lean_object* v_a_5422_, lean_object* v_a_5423_, lean_object* v_a_5424_, lean_object* v_a_5425_, lean_object* v_a_5426_, lean_object* v_a_5427_){
_start:
{
lean_object* v___y_5430_; lean_object* v___y_5431_; lean_object* v___y_5432_; lean_object* v___y_5433_; lean_object* v___y_5434_; lean_object* v___y_5435_; lean_object* v___y_5436_; lean_object* v___y_5437_; lean_object* v___y_5438_; lean_object* v___y_5439_; lean_object* v___y_5440_; lean_object* v___y_5441_; lean_object* v___y_5442_; lean_object* v___y_5443_; lean_object* v___y_5444_; uint8_t v___y_5445_; lean_object* v_h_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5454_; lean_object* v___y_5455_; lean_object* v___y_5456_; lean_object* v___y_5457_; lean_object* v___y_5458_; lean_object* v___y_5459_; lean_object* v___y_5460_; lean_object* v___y_5471_; lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v___y_5474_; lean_object* v___y_5475_; lean_object* v___y_5476_; lean_object* v___y_5477_; lean_object* v___y_5478_; lean_object* v___y_5479_; lean_object* v___y_5480_; lean_object* v___y_5481_; lean_object* v_toCold_5489_; lean_object* v_options_5490_; uint8_t v_hasTrace_5491_; 
v_toCold_5489_ = lean_ctor_get(v_a_5426_, 0);
v_options_5490_ = lean_ctor_get(v_toCold_5489_, 2);
v_hasTrace_5491_ = lean_ctor_get_uint8(v_options_5490_, sizeof(void*)*1);
if (v_hasTrace_5491_ == 0)
{
v___y_5471_ = v_a_5417_;
v___y_5472_ = v_a_5418_;
v___y_5473_ = v_a_5419_;
v___y_5474_ = v_a_5420_;
v___y_5475_ = v_a_5421_;
v___y_5476_ = v_a_5422_;
v___y_5477_ = v_a_5423_;
v___y_5478_ = v_a_5424_;
v___y_5479_ = v_a_5425_;
v___y_5480_ = v_a_5426_;
v___y_5481_ = v_a_5427_;
goto v___jp_5470_;
}
else
{
lean_object* v_inheritedTraceOptions_5492_; lean_object* v_cls_5493_; lean_object* v___x_5494_; uint8_t v___x_5495_; 
v_inheritedTraceOptions_5492_ = lean_ctor_get(v_toCold_5489_, 11);
v_cls_5493_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5494_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_5495_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5492_, v_options_5490_, v___x_5494_);
if (v___x_5495_ == 0)
{
v___y_5471_ = v_a_5417_;
v___y_5472_ = v_a_5418_;
v___y_5473_ = v_a_5419_;
v___y_5474_ = v_a_5420_;
v___y_5475_ = v_a_5421_;
v___y_5476_ = v_a_5422_;
v___y_5477_ = v_a_5423_;
v___y_5478_ = v_a_5424_;
v___y_5479_ = v_a_5425_;
v___y_5480_ = v_a_5426_;
v___y_5481_ = v_a_5427_;
goto v___jp_5470_;
}
else
{
lean_object* v___x_5496_; 
v___x_5496_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_5414_, v_a_5417_, v_a_5418_, v_a_5426_);
if (lean_ptr_tag(v___x_5496_) == 0)
{
lean_object* v_a_5497_; lean_object* v___x_5498_; 
v_a_5497_ = lean_ctor_get(v___x_5496_, 0);
lean_inc(v_a_5497_);
lean_dec_ref_known(v___x_5496_, 1);
v___x_5498_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_5493_, v_a_5497_, v_a_5424_, v_a_5425_, v_a_5426_, v_a_5427_);
if (lean_ptr_tag(v___x_5498_) == 0)
{
lean_dec_ref_known(v___x_5498_, 1);
v___y_5471_ = v_a_5417_;
v___y_5472_ = v_a_5418_;
v___y_5473_ = v_a_5419_;
v___y_5474_ = v_a_5420_;
v___y_5475_ = v_a_5421_;
v___y_5476_ = v_a_5422_;
v___y_5477_ = v_a_5423_;
v___y_5478_ = v_a_5424_;
v___y_5479_ = v_a_5425_;
v___y_5480_ = v_a_5426_;
v___y_5481_ = v_a_5427_;
goto v___jp_5470_;
}
else
{
lean_dec_ref(v_he_5416_);
lean_dec_ref(v_e_5415_);
lean_dec_ref(v_c_5414_);
return v___x_5498_;
}
}
else
{
lean_object* v_a_5499_; lean_object* v___x_5501_; uint8_t v_isShared_5502_; uint8_t v_isSharedCheck_5506_; 
lean_dec_ref(v_he_5416_);
lean_dec_ref(v_e_5415_);
lean_dec_ref(v_c_5414_);
v_a_5499_ = lean_ctor_get(v___x_5496_, 0);
v_isSharedCheck_5506_ = !lean_is_exclusive(v___x_5496_);
if (v_isSharedCheck_5506_ == 0)
{
v___x_5501_ = v___x_5496_;
v_isShared_5502_ = v_isSharedCheck_5506_;
goto v_resetjp_5500_;
}
else
{
lean_inc(v_a_5499_);
lean_dec(v___x_5496_);
v___x_5501_ = lean_box(0);
v_isShared_5502_ = v_isSharedCheck_5506_;
goto v_resetjp_5500_;
}
v_resetjp_5500_:
{
lean_object* v___x_5504_; 
if (v_isShared_5502_ == 0)
{
v___x_5504_ = v___x_5501_;
goto v_reusejp_5503_;
}
else
{
lean_object* v_reuseFailAlloc_5505_; 
v_reuseFailAlloc_5505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5505_, 0, v_a_5499_);
v___x_5504_ = v_reuseFailAlloc_5505_;
goto v_reusejp_5503_;
}
v_reusejp_5503_:
{
return v___x_5504_;
}
}
}
}
}
v___jp_5429_:
{
lean_object* v___x_5446_; lean_object* v___x_5447_; 
v___x_5446_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5446_, 0, v___y_5430_);
lean_ctor_set_uint8(v___x_5446_, sizeof(void*)*1, v___y_5445_);
v___x_5447_ = l_Lean_Meta_Grind_Order_addEdge(v___y_5444_, v___y_5441_, v___x_5446_, v___y_5442_, v___y_5432_, v___y_5438_, v___y_5434_, v___y_5433_, v___y_5436_, v___y_5443_, v___y_5439_, v___y_5440_, v___y_5437_, v___y_5435_, v___y_5431_);
return v___x_5447_;
}
v___jp_5448_:
{
uint8_t v_kind_5461_; 
v_kind_5461_ = lean_ctor_get_uint8(v_c_5414_, sizeof(void*)*5);
if (v_kind_5461_ == 1)
{
lean_object* v_u_5462_; lean_object* v_v_5463_; lean_object* v_k_5464_; uint8_t v___x_5465_; 
v_u_5462_ = lean_ctor_get(v_c_5414_, 0);
lean_inc(v_u_5462_);
v_v_5463_ = lean_ctor_get(v_c_5414_, 1);
lean_inc(v_v_5463_);
v_k_5464_ = lean_ctor_get(v_c_5414_, 2);
lean_inc(v_k_5464_);
lean_dec_ref(v_c_5414_);
v___x_5465_ = 1;
v___y_5430_ = v_k_5464_;
v___y_5431_ = v___y_5460_;
v___y_5432_ = v___y_5450_;
v___y_5433_ = v___y_5453_;
v___y_5434_ = v___y_5452_;
v___y_5435_ = v___y_5459_;
v___y_5436_ = v___y_5454_;
v___y_5437_ = v___y_5458_;
v___y_5438_ = v___y_5451_;
v___y_5439_ = v___y_5456_;
v___y_5440_ = v___y_5457_;
v___y_5441_ = v_v_5463_;
v___y_5442_ = v_h_5449_;
v___y_5443_ = v___y_5455_;
v___y_5444_ = v_u_5462_;
v___y_5445_ = v___x_5465_;
goto v___jp_5429_;
}
else
{
lean_object* v_u_5466_; lean_object* v_v_5467_; lean_object* v_k_5468_; uint8_t v___x_5469_; 
v_u_5466_ = lean_ctor_get(v_c_5414_, 0);
lean_inc(v_u_5466_);
v_v_5467_ = lean_ctor_get(v_c_5414_, 1);
lean_inc(v_v_5467_);
v_k_5468_ = lean_ctor_get(v_c_5414_, 2);
lean_inc(v_k_5468_);
lean_dec_ref(v_c_5414_);
v___x_5469_ = 0;
v___y_5430_ = v_k_5468_;
v___y_5431_ = v___y_5460_;
v___y_5432_ = v___y_5450_;
v___y_5433_ = v___y_5453_;
v___y_5434_ = v___y_5452_;
v___y_5435_ = v___y_5459_;
v___y_5436_ = v___y_5454_;
v___y_5437_ = v___y_5458_;
v___y_5438_ = v___y_5451_;
v___y_5439_ = v___y_5456_;
v___y_5440_ = v___y_5457_;
v___y_5441_ = v_v_5467_;
v___y_5442_ = v_h_5449_;
v___y_5443_ = v___y_5455_;
v___y_5444_ = v_u_5466_;
v___y_5445_ = v___x_5469_;
goto v___jp_5429_;
}
}
v___jp_5470_:
{
lean_object* v_h_x3f_5482_; 
v_h_x3f_5482_ = lean_ctor_get(v_c_5414_, 4);
if (lean_obj_tag(v_h_x3f_5482_) == 1)
{
lean_object* v_e_5483_; lean_object* v_val_5484_; lean_object* v___x_5485_; lean_object* v___x_5486_; lean_object* v___x_5487_; 
v_e_5483_ = lean_ctor_get(v_c_5414_, 3);
v_val_5484_ = lean_ctor_get(v_h_x3f_5482_, 0);
v___x_5485_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2);
lean_inc_ref(v_e_5415_);
v___x_5486_ = l_Lean_Meta_mkOfEqTrueCore(v_e_5415_, v_he_5416_);
lean_inc(v_val_5484_);
lean_inc_ref(v_e_5483_);
v___x_5487_ = l_Lean_mkApp4(v___x_5485_, v_e_5415_, v_e_5483_, v_val_5484_, v___x_5486_);
v_h_5449_ = v___x_5487_;
v___y_5450_ = v___y_5471_;
v___y_5451_ = v___y_5472_;
v___y_5452_ = v___y_5473_;
v___y_5453_ = v___y_5474_;
v___y_5454_ = v___y_5475_;
v___y_5455_ = v___y_5476_;
v___y_5456_ = v___y_5477_;
v___y_5457_ = v___y_5478_;
v___y_5458_ = v___y_5479_;
v___y_5459_ = v___y_5480_;
v___y_5460_ = v___y_5481_;
goto v___jp_5448_;
}
else
{
lean_object* v___x_5488_; 
v___x_5488_ = l_Lean_Meta_mkOfEqTrueCore(v_e_5415_, v_he_5416_);
v_h_5449_ = v___x_5488_;
v___y_5450_ = v___y_5471_;
v___y_5451_ = v___y_5472_;
v___y_5452_ = v___y_5473_;
v___y_5453_ = v___y_5474_;
v___y_5454_ = v___y_5475_;
v___y_5455_ = v___y_5476_;
v___y_5456_ = v___y_5477_;
v___y_5457_ = v___y_5478_;
v___y_5458_ = v___y_5479_;
v___y_5459_ = v___y_5480_;
v___y_5460_ = v___y_5481_;
goto v___jp_5448_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___boxed(lean_object* v_c_5507_, lean_object* v_e_5508_, lean_object* v_he_5509_, lean_object* v_a_5510_, lean_object* v_a_5511_, lean_object* v_a_5512_, lean_object* v_a_5513_, lean_object* v_a_5514_, lean_object* v_a_5515_, lean_object* v_a_5516_, lean_object* v_a_5517_, lean_object* v_a_5518_, lean_object* v_a_5519_, lean_object* v_a_5520_, lean_object* v_a_5521_){
_start:
{
lean_object* v_res_5522_; 
v_res_5522_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_c_5507_, v_e_5508_, v_he_5509_, v_a_5510_, v_a_5511_, v_a_5512_, v_a_5513_, v_a_5514_, v_a_5515_, v_a_5516_, v_a_5517_, v_a_5518_, v_a_5519_, v_a_5520_);
lean_dec(v_a_5520_);
lean_dec_ref(v_a_5519_);
lean_dec(v_a_5518_);
lean_dec_ref(v_a_5517_);
lean_dec(v_a_5516_);
lean_dec_ref(v_a_5515_);
lean_dec(v_a_5514_);
lean_dec_ref(v_a_5513_);
lean_dec(v_a_5512_);
lean_dec(v_a_5511_);
lean_dec(v_a_5510_);
return v_res_5522_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2(void){
_start:
{
lean_object* v___x_5529_; lean_object* v___x_5530_; lean_object* v___x_5531_; 
v___x_5529_ = lean_box(0);
v___x_5530_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1));
v___x_5531_ = l_Lean_mkConst(v___x_5530_, v___x_5529_);
return v___x_5531_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3(void){
_start:
{
lean_object* v___x_5532_; lean_object* v___x_5533_; 
v___x_5532_ = lean_unsigned_to_nat(1u);
v___x_5533_ = lean_nat_to_int(v___x_5532_);
return v___x_5533_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7(void){
_start:
{
lean_object* v___x_5539_; lean_object* v___x_5540_; 
v___x_5539_ = lean_unsigned_to_nat(0u);
v___x_5540_ = l_Lean_Level_ofNat(v___x_5539_);
return v___x_5540_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8(void){
_start:
{
lean_object* v___x_5541_; lean_object* v___x_5542_; lean_object* v___x_5543_; 
v___x_5541_ = lean_box(0);
v___x_5542_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7);
v___x_5543_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5543_, 0, v___x_5542_);
lean_ctor_set(v___x_5543_, 1, v___x_5541_);
return v___x_5543_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9(void){
_start:
{
lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; 
v___x_5544_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8);
v___x_5545_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6));
v___x_5546_ = l_Lean_Expr_const___override(v___x_5545_, v___x_5544_);
return v___x_5546_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12(void){
_start:
{
lean_object* v___x_5550_; lean_object* v___x_5551_; lean_object* v___x_5552_; 
v___x_5550_ = lean_box(0);
v___x_5551_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__11));
v___x_5552_ = l_Lean_Expr_const___override(v___x_5551_, v___x_5550_);
return v___x_5552_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15(void){
_start:
{
lean_object* v___x_5557_; lean_object* v___x_5558_; lean_object* v___x_5559_; 
v___x_5557_ = lean_box(0);
v___x_5558_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14));
v___x_5559_ = l_Lean_Expr_const___override(v___x_5558_, v___x_5557_);
return v___x_5559_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28(void){
_start:
{
lean_object* v___x_5596_; lean_object* v___x_5597_; lean_object* v___x_5598_; 
v___x_5596_ = lean_box(0);
v___x_5597_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27));
v___x_5598_ = l_Lean_mkConst(v___x_5597_, v___x_5596_);
return v___x_5598_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30(void){
_start:
{
lean_object* v___x_5600_; lean_object* v___x_5601_; 
v___x_5600_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__29));
v___x_5601_ = l_Lean_stringToMessageData(v___x_5600_);
return v___x_5601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(lean_object* v_c_5602_, lean_object* v_e_5603_, lean_object* v_he_5604_, lean_object* v_a_5605_, lean_object* v_a_5606_, lean_object* v_a_5607_, lean_object* v_a_5608_, lean_object* v_a_5609_, lean_object* v_a_5610_, lean_object* v_a_5611_, lean_object* v_a_5612_, lean_object* v_a_5613_, lean_object* v_a_5614_, lean_object* v_a_5615_){
_start:
{
lean_object* v___y_5618_; lean_object* v___y_5619_; lean_object* v_k_x27_5620_; lean_object* v_h_5621_; uint8_t v_strict_5622_; lean_object* v___y_5623_; lean_object* v___y_5624_; lean_object* v___y_5625_; lean_object* v___y_5626_; lean_object* v___y_5627_; lean_object* v___y_5628_; lean_object* v___y_5629_; lean_object* v___y_5630_; lean_object* v___y_5631_; lean_object* v___y_5632_; lean_object* v___y_5633_; lean_object* v___y_5637_; lean_object* v___y_5638_; lean_object* v___y_5639_; lean_object* v___y_5640_; lean_object* v___y_5641_; lean_object* v___y_5642_; lean_object* v___y_5643_; lean_object* v___y_5644_; lean_object* v___y_5645_; lean_object* v___y_5646_; lean_object* v___y_5647_; lean_object* v___y_5648_; lean_object* v___y_5649_; lean_object* v___y_5650_; lean_object* v___y_5651_; lean_object* v___y_5652_; lean_object* v___y_5653_; lean_object* v___y_5654_; lean_object* v___y_5655_; lean_object* v___y_5656_; lean_object* v___y_5657_; lean_object* v___y_5661_; lean_object* v___y_5662_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5666_; lean_object* v___y_5667_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5673_; lean_object* v___y_5674_; lean_object* v___y_5675_; lean_object* v___y_5676_; lean_object* v___y_5677_; uint8_t v___y_5678_; lean_object* v___x_5724_; 
v___x_5724_ = l_Lean_Meta_Grind_Order_isLinearPreorder(v_a_5605_, v_a_5606_, v_a_5607_, v_a_5608_, v_a_5609_, v_a_5610_, v_a_5611_, v_a_5612_, v_a_5613_, v_a_5614_, v_a_5615_);
if (lean_ptr_tag(v___x_5724_) == 0)
{
lean_object* v_a_5725_; lean_object* v___x_5727_; uint8_t v_isShared_5728_; uint8_t v_isSharedCheck_6047_; 
v_a_5725_ = lean_ctor_get(v___x_5724_, 0);
v_isSharedCheck_6047_ = !lean_is_exclusive(v___x_5724_);
if (v_isSharedCheck_6047_ == 0)
{
v___x_5727_ = v___x_5724_;
v_isShared_5728_ = v_isSharedCheck_6047_;
goto v_resetjp_5726_;
}
else
{
lean_inc(v_a_5725_);
lean_dec(v___x_5724_);
v___x_5727_ = lean_box(0);
v_isShared_5728_ = v_isSharedCheck_6047_;
goto v_resetjp_5726_;
}
v_resetjp_5726_:
{
uint8_t v___y_5730_; lean_object* v___y_5731_; lean_object* v___y_5732_; lean_object* v___y_5733_; lean_object* v___y_5734_; lean_object* v___y_5735_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___y_5739_; lean_object* v___y_5740_; lean_object* v___y_5741_; lean_object* v___y_5742_; lean_object* v___y_5743_; lean_object* v___y_5744_; lean_object* v___y_5745_; lean_object* v___y_5746_; lean_object* v___y_5747_; lean_object* v___y_5748_; lean_object* v___y_5749_; lean_object* v___y_5750_; uint8_t v___y_5756_; lean_object* v___y_5757_; lean_object* v___y_5758_; lean_object* v___y_5759_; lean_object* v___y_5760_; lean_object* v___y_5761_; lean_object* v___y_5762_; lean_object* v___y_5763_; lean_object* v___y_5764_; lean_object* v___y_5765_; lean_object* v___y_5766_; lean_object* v___y_5767_; lean_object* v___y_5768_; lean_object* v___y_5769_; lean_object* v___y_5770_; lean_object* v___y_5771_; lean_object* v___y_5772_; lean_object* v___y_5773_; lean_object* v___y_5774_; lean_object* v___y_5775_; uint8_t v___y_5788_; lean_object* v___y_5789_; lean_object* v___y_5790_; lean_object* v___y_5791_; lean_object* v___y_5792_; lean_object* v___y_5793_; lean_object* v___y_5794_; lean_object* v___y_5795_; lean_object* v___y_5796_; lean_object* v___y_5797_; lean_object* v___y_5798_; lean_object* v___y_5799_; lean_object* v___y_5800_; lean_object* v___y_5801_; lean_object* v___y_5802_; lean_object* v___y_5803_; lean_object* v___y_5804_; lean_object* v_h_5847_; lean_object* v___y_5848_; lean_object* v___y_5849_; lean_object* v___y_5850_; lean_object* v___y_5851_; lean_object* v___y_5852_; lean_object* v___y_5853_; lean_object* v___y_5854_; lean_object* v___y_5855_; lean_object* v___y_5856_; lean_object* v___y_5857_; lean_object* v___y_5858_; lean_object* v___y_6004_; lean_object* v___y_6005_; lean_object* v___y_6006_; lean_object* v___y_6007_; lean_object* v___y_6008_; lean_object* v___y_6009_; lean_object* v___y_6010_; lean_object* v___y_6011_; lean_object* v___y_6012_; lean_object* v___y_6013_; lean_object* v___y_6014_; uint8_t v___x_6022_; 
v___x_6022_ = lean_unbox(v_a_5725_);
if (v___x_6022_ == 0)
{
lean_object* v___x_6023_; lean_object* v___x_6025_; 
lean_dec(v_a_5725_);
lean_dec_ref(v_he_5604_);
lean_dec_ref(v_e_5603_);
lean_dec_ref(v_c_5602_);
v___x_6023_ = lean_box(0);
if (v_isShared_5728_ == 0)
{
lean_ctor_set(v___x_5727_, 0, v___x_6023_);
v___x_6025_ = v___x_5727_;
goto v_reusejp_6024_;
}
else
{
lean_object* v_reuseFailAlloc_6026_; 
v_reuseFailAlloc_6026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6026_, 0, v___x_6023_);
v___x_6025_ = v_reuseFailAlloc_6026_;
goto v_reusejp_6024_;
}
v_reusejp_6024_:
{
return v___x_6025_;
}
}
else
{
lean_object* v_toCold_6027_; lean_object* v_options_6028_; uint8_t v_hasTrace_6029_; 
lean_del_object(v___x_5727_);
v_toCold_6027_ = lean_ctor_get(v_a_5614_, 0);
v_options_6028_ = lean_ctor_get(v_toCold_6027_, 2);
v_hasTrace_6029_ = lean_ctor_get_uint8(v_options_6028_, sizeof(void*)*1);
if (v_hasTrace_6029_ == 0)
{
v___y_6004_ = v_a_5605_;
v___y_6005_ = v_a_5606_;
v___y_6006_ = v_a_5607_;
v___y_6007_ = v_a_5608_;
v___y_6008_ = v_a_5609_;
v___y_6009_ = v_a_5610_;
v___y_6010_ = v_a_5611_;
v___y_6011_ = v_a_5612_;
v___y_6012_ = v_a_5613_;
v___y_6013_ = v_a_5614_;
v___y_6014_ = v_a_5615_;
goto v___jp_6003_;
}
else
{
lean_object* v_inheritedTraceOptions_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; uint8_t v___x_6033_; 
v_inheritedTraceOptions_6030_ = lean_ctor_get(v_toCold_6027_, 11);
v___x_6031_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_6032_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_6033_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6030_, v_options_6028_, v___x_6032_);
if (v___x_6033_ == 0)
{
v___y_6004_ = v_a_5605_;
v___y_6005_ = v_a_5606_;
v___y_6006_ = v_a_5607_;
v___y_6007_ = v_a_5608_;
v___y_6008_ = v_a_5609_;
v___y_6009_ = v_a_5610_;
v___y_6010_ = v_a_5611_;
v___y_6011_ = v_a_5612_;
v___y_6012_ = v_a_5613_;
v___y_6013_ = v_a_5614_;
v___y_6014_ = v_a_5615_;
goto v___jp_6003_;
}
else
{
lean_object* v___x_6034_; 
v___x_6034_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_5602_, v_a_5605_, v_a_5606_, v_a_5614_);
if (lean_ptr_tag(v___x_6034_) == 0)
{
lean_object* v_a_6035_; lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; 
v_a_6035_ = lean_ctor_get(v___x_6034_, 0);
lean_inc(v_a_6035_);
lean_dec_ref_known(v___x_6034_, 1);
v___x_6036_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30);
v___x_6037_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6037_, 0, v___x_6036_);
lean_ctor_set(v___x_6037_, 1, v_a_6035_);
v___x_6038_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_6031_, v___x_6037_, v_a_5612_, v_a_5613_, v_a_5614_, v_a_5615_);
if (lean_ptr_tag(v___x_6038_) == 0)
{
lean_dec_ref_known(v___x_6038_, 1);
v___y_6004_ = v_a_5605_;
v___y_6005_ = v_a_5606_;
v___y_6006_ = v_a_5607_;
v___y_6007_ = v_a_5608_;
v___y_6008_ = v_a_5609_;
v___y_6009_ = v_a_5610_;
v___y_6010_ = v_a_5611_;
v___y_6011_ = v_a_5612_;
v___y_6012_ = v_a_5613_;
v___y_6013_ = v_a_5614_;
v___y_6014_ = v_a_5615_;
goto v___jp_6003_;
}
else
{
lean_dec(v_a_5725_);
lean_dec_ref(v_he_5604_);
lean_dec_ref(v_e_5603_);
lean_dec_ref(v_c_5602_);
return v___x_6038_;
}
}
else
{
lean_object* v_a_6039_; lean_object* v___x_6041_; uint8_t v_isShared_6042_; uint8_t v_isSharedCheck_6046_; 
lean_dec(v_a_5725_);
lean_dec_ref(v_he_5604_);
lean_dec_ref(v_e_5603_);
lean_dec_ref(v_c_5602_);
v_a_6039_ = lean_ctor_get(v___x_6034_, 0);
v_isSharedCheck_6046_ = !lean_is_exclusive(v___x_6034_);
if (v_isSharedCheck_6046_ == 0)
{
v___x_6041_ = v___x_6034_;
v_isShared_6042_ = v_isSharedCheck_6046_;
goto v_resetjp_6040_;
}
else
{
lean_inc(v_a_6039_);
lean_dec(v___x_6034_);
v___x_6041_ = lean_box(0);
v_isShared_6042_ = v_isSharedCheck_6046_;
goto v_resetjp_6040_;
}
v_resetjp_6040_:
{
lean_object* v___x_6044_; 
if (v_isShared_6042_ == 0)
{
v___x_6044_ = v___x_6041_;
goto v_reusejp_6043_;
}
else
{
lean_object* v_reuseFailAlloc_6045_; 
v_reuseFailAlloc_6045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6045_, 0, v_a_6039_);
v___x_6044_ = v_reuseFailAlloc_6045_;
goto v_reusejp_6043_;
}
v_reusejp_6043_:
{
return v___x_6044_;
}
}
}
}
}
}
v___jp_5729_:
{
lean_object* v___x_5751_; lean_object* v___x_5752_; 
v___x_5751_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_5750_);
v___x_5752_ = l_Lean_mkApp6(v___y_5736_, v___y_5734_, v___y_5742_, v___y_5731_, v___y_5750_, v___x_5751_, v___y_5745_);
if (v___y_5730_ == 0)
{
uint8_t v___x_5753_; 
v___x_5753_ = lean_unbox(v_a_5725_);
lean_dec(v_a_5725_);
v___y_5661_ = v___x_5751_;
v___y_5662_ = v___y_5732_;
v___y_5663_ = v___y_5733_;
v___y_5664_ = v___y_5735_;
v___y_5665_ = v___y_5737_;
v___y_5666_ = v___x_5752_;
v___y_5667_ = v___y_5738_;
v___y_5668_ = v___y_5739_;
v___y_5669_ = v___y_5740_;
v___y_5670_ = v___y_5741_;
v___y_5671_ = v___y_5743_;
v___y_5672_ = v___y_5744_;
v___y_5673_ = v___y_5747_;
v___y_5674_ = v___y_5746_;
v___y_5675_ = v___y_5748_;
v___y_5676_ = v___y_5750_;
v___y_5677_ = v___y_5749_;
v___y_5678_ = v___x_5753_;
goto v___jp_5660_;
}
else
{
uint8_t v___x_5754_; 
lean_dec(v_a_5725_);
v___x_5754_ = 0;
v___y_5661_ = v___x_5751_;
v___y_5662_ = v___y_5732_;
v___y_5663_ = v___y_5733_;
v___y_5664_ = v___y_5735_;
v___y_5665_ = v___y_5737_;
v___y_5666_ = v___x_5752_;
v___y_5667_ = v___y_5738_;
v___y_5668_ = v___y_5739_;
v___y_5669_ = v___y_5740_;
v___y_5670_ = v___y_5741_;
v___y_5671_ = v___y_5743_;
v___y_5672_ = v___y_5744_;
v___y_5673_ = v___y_5747_;
v___y_5674_ = v___y_5746_;
v___y_5675_ = v___y_5748_;
v___y_5676_ = v___y_5750_;
v___y_5677_ = v___y_5749_;
v___y_5678_ = v___x_5754_;
goto v___jp_5660_;
}
}
v___jp_5755_:
{
lean_object* v___x_5776_; uint8_t v___x_5777_; 
v___x_5776_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5777_ = lean_int_dec_le(v___x_5776_, v___y_5773_);
if (v___x_5777_ == 0)
{
lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; 
v___x_5778_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5779_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5780_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5781_ = lean_int_neg(v___y_5773_);
v___x_5782_ = l_Int_toNat(v___x_5781_);
lean_dec(v___x_5781_);
v___x_5783_ = l_Lean_instToExprInt_mkNat(v___x_5782_);
v___x_5784_ = l_Lean_mkApp3(v___x_5778_, v___x_5779_, v___x_5780_, v___x_5783_);
v___y_5730_ = v___y_5756_;
v___y_5731_ = v___y_5775_;
v___y_5732_ = v___y_5757_;
v___y_5733_ = v___y_5758_;
v___y_5734_ = v___y_5759_;
v___y_5735_ = v___y_5760_;
v___y_5736_ = v___y_5761_;
v___y_5737_ = v___y_5762_;
v___y_5738_ = v___y_5763_;
v___y_5739_ = v___y_5764_;
v___y_5740_ = v___y_5765_;
v___y_5741_ = v___y_5766_;
v___y_5742_ = v___y_5767_;
v___y_5743_ = v___y_5768_;
v___y_5744_ = v___y_5769_;
v___y_5745_ = v___y_5770_;
v___y_5746_ = v___y_5772_;
v___y_5747_ = v___y_5771_;
v___y_5748_ = v___y_5773_;
v___y_5749_ = v___y_5774_;
v___y_5750_ = v___x_5784_;
goto v___jp_5729_;
}
else
{
lean_object* v___x_5785_; lean_object* v___x_5786_; 
v___x_5785_ = l_Int_toNat(v___y_5773_);
v___x_5786_ = l_Lean_instToExprInt_mkNat(v___x_5785_);
v___y_5730_ = v___y_5756_;
v___y_5731_ = v___y_5775_;
v___y_5732_ = v___y_5757_;
v___y_5733_ = v___y_5758_;
v___y_5734_ = v___y_5759_;
v___y_5735_ = v___y_5760_;
v___y_5736_ = v___y_5761_;
v___y_5737_ = v___y_5762_;
v___y_5738_ = v___y_5763_;
v___y_5739_ = v___y_5764_;
v___y_5740_ = v___y_5765_;
v___y_5741_ = v___y_5766_;
v___y_5742_ = v___y_5767_;
v___y_5743_ = v___y_5768_;
v___y_5744_ = v___y_5769_;
v___y_5745_ = v___y_5770_;
v___y_5746_ = v___y_5772_;
v___y_5747_ = v___y_5771_;
v___y_5748_ = v___y_5773_;
v___y_5749_ = v___y_5774_;
v___y_5750_ = v___x_5786_;
goto v___jp_5729_;
}
}
v___jp_5787_:
{
lean_object* v___x_5805_; 
lean_inc(v___y_5804_);
v___x_5805_ = l_Lean_Meta_Grind_Order_mkLinearOrdRingPrefix(v___y_5804_, v___y_5801_, v___y_5796_, v___y_5793_, v___y_5794_, v___y_5802_, v___y_5791_, v___y_5795_, v___y_5789_, v___y_5790_, v___y_5803_, v___y_5792_);
if (lean_ptr_tag(v___x_5805_) == 0)
{
lean_object* v_a_5806_; lean_object* v___x_5807_; lean_object* v___x_5808_; 
v_a_5806_ = lean_ctor_get(v___x_5805_, 0);
lean_inc(v_a_5806_);
lean_dec_ref_known(v___x_5805_, 1);
v___x_5807_ = lean_int_neg(v___y_5798_);
v___x_5808_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5797_, v___y_5801_, v___y_5796_, v___y_5803_);
if (lean_ptr_tag(v___x_5808_) == 0)
{
lean_object* v_a_5809_; lean_object* v___x_5810_; 
v_a_5809_ = lean_ctor_get(v___x_5808_, 0);
lean_inc(v_a_5809_);
lean_dec_ref_known(v___x_5808_, 1);
v___x_5810_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5799_, v___y_5801_, v___y_5796_, v___y_5803_);
if (lean_ptr_tag(v___x_5810_) == 0)
{
lean_object* v_a_5811_; lean_object* v___x_5812_; uint8_t v___x_5813_; 
v_a_5811_ = lean_ctor_get(v___x_5810_, 0);
lean_inc(v_a_5811_);
lean_dec_ref_known(v___x_5810_, 1);
v___x_5812_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5813_ = lean_int_dec_le(v___x_5812_, v___y_5798_);
if (v___x_5813_ == 0)
{
lean_object* v___x_5814_; lean_object* v___x_5815_; lean_object* v___x_5816_; lean_object* v___x_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; 
lean_dec(v___y_5798_);
v___x_5814_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5815_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5816_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5817_ = l_Int_toNat(v___x_5807_);
v___x_5818_ = l_Lean_instToExprInt_mkNat(v___x_5817_);
v___x_5819_ = l_Lean_mkApp3(v___x_5814_, v___x_5815_, v___x_5816_, v___x_5818_);
v___y_5756_ = v___y_5788_;
v___y_5757_ = v___y_5789_;
v___y_5758_ = v___y_5790_;
v___y_5759_ = v_a_5809_;
v___y_5760_ = v___y_5791_;
v___y_5761_ = v_a_5806_;
v___y_5762_ = v___y_5792_;
v___y_5763_ = v___y_5793_;
v___y_5764_ = v___y_5794_;
v___y_5765_ = v___y_5795_;
v___y_5766_ = v___y_5796_;
v___y_5767_ = v_a_5811_;
v___y_5768_ = v___y_5797_;
v___y_5769_ = v___y_5799_;
v___y_5770_ = v___y_5800_;
v___y_5771_ = v___y_5801_;
v___y_5772_ = v___y_5802_;
v___y_5773_ = v___x_5807_;
v___y_5774_ = v___y_5803_;
v___y_5775_ = v___x_5819_;
goto v___jp_5755_;
}
else
{
lean_object* v___x_5820_; lean_object* v___x_5821_; 
v___x_5820_ = l_Int_toNat(v___y_5798_);
lean_dec(v___y_5798_);
v___x_5821_ = l_Lean_instToExprInt_mkNat(v___x_5820_);
v___y_5756_ = v___y_5788_;
v___y_5757_ = v___y_5789_;
v___y_5758_ = v___y_5790_;
v___y_5759_ = v_a_5809_;
v___y_5760_ = v___y_5791_;
v___y_5761_ = v_a_5806_;
v___y_5762_ = v___y_5792_;
v___y_5763_ = v___y_5793_;
v___y_5764_ = v___y_5794_;
v___y_5765_ = v___y_5795_;
v___y_5766_ = v___y_5796_;
v___y_5767_ = v_a_5811_;
v___y_5768_ = v___y_5797_;
v___y_5769_ = v___y_5799_;
v___y_5770_ = v___y_5800_;
v___y_5771_ = v___y_5801_;
v___y_5772_ = v___y_5802_;
v___y_5773_ = v___x_5807_;
v___y_5774_ = v___y_5803_;
v___y_5775_ = v___x_5821_;
goto v___jp_5755_;
}
}
else
{
lean_object* v_a_5822_; lean_object* v___x_5824_; uint8_t v_isShared_5825_; uint8_t v_isSharedCheck_5829_; 
lean_dec(v_a_5809_);
lean_dec(v___x_5807_);
lean_dec(v_a_5806_);
lean_dec_ref(v___y_5800_);
lean_dec(v___y_5799_);
lean_dec(v___y_5798_);
lean_dec(v___y_5797_);
lean_dec(v_a_5725_);
v_a_5822_ = lean_ctor_get(v___x_5810_, 0);
v_isSharedCheck_5829_ = !lean_is_exclusive(v___x_5810_);
if (v_isSharedCheck_5829_ == 0)
{
v___x_5824_ = v___x_5810_;
v_isShared_5825_ = v_isSharedCheck_5829_;
goto v_resetjp_5823_;
}
else
{
lean_inc(v_a_5822_);
lean_dec(v___x_5810_);
v___x_5824_ = lean_box(0);
v_isShared_5825_ = v_isSharedCheck_5829_;
goto v_resetjp_5823_;
}
v_resetjp_5823_:
{
lean_object* v___x_5827_; 
if (v_isShared_5825_ == 0)
{
v___x_5827_ = v___x_5824_;
goto v_reusejp_5826_;
}
else
{
lean_object* v_reuseFailAlloc_5828_; 
v_reuseFailAlloc_5828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5828_, 0, v_a_5822_);
v___x_5827_ = v_reuseFailAlloc_5828_;
goto v_reusejp_5826_;
}
v_reusejp_5826_:
{
return v___x_5827_;
}
}
}
}
else
{
lean_object* v_a_5830_; lean_object* v___x_5832_; uint8_t v_isShared_5833_; uint8_t v_isSharedCheck_5837_; 
lean_dec(v___x_5807_);
lean_dec(v_a_5806_);
lean_dec_ref(v___y_5800_);
lean_dec(v___y_5799_);
lean_dec(v___y_5798_);
lean_dec(v___y_5797_);
lean_dec(v_a_5725_);
v_a_5830_ = lean_ctor_get(v___x_5808_, 0);
v_isSharedCheck_5837_ = !lean_is_exclusive(v___x_5808_);
if (v_isSharedCheck_5837_ == 0)
{
v___x_5832_ = v___x_5808_;
v_isShared_5833_ = v_isSharedCheck_5837_;
goto v_resetjp_5831_;
}
else
{
lean_inc(v_a_5830_);
lean_dec(v___x_5808_);
v___x_5832_ = lean_box(0);
v_isShared_5833_ = v_isSharedCheck_5837_;
goto v_resetjp_5831_;
}
v_resetjp_5831_:
{
lean_object* v___x_5835_; 
if (v_isShared_5833_ == 0)
{
v___x_5835_ = v___x_5832_;
goto v_reusejp_5834_;
}
else
{
lean_object* v_reuseFailAlloc_5836_; 
v_reuseFailAlloc_5836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5836_, 0, v_a_5830_);
v___x_5835_ = v_reuseFailAlloc_5836_;
goto v_reusejp_5834_;
}
v_reusejp_5834_:
{
return v___x_5835_;
}
}
}
}
else
{
lean_object* v_a_5838_; lean_object* v___x_5840_; uint8_t v_isShared_5841_; uint8_t v_isSharedCheck_5845_; 
lean_dec_ref(v___y_5800_);
lean_dec(v___y_5799_);
lean_dec(v___y_5798_);
lean_dec(v___y_5797_);
lean_dec(v_a_5725_);
v_a_5838_ = lean_ctor_get(v___x_5805_, 0);
v_isSharedCheck_5845_ = !lean_is_exclusive(v___x_5805_);
if (v_isSharedCheck_5845_ == 0)
{
v___x_5840_ = v___x_5805_;
v_isShared_5841_ = v_isSharedCheck_5845_;
goto v_resetjp_5839_;
}
else
{
lean_inc(v_a_5838_);
lean_dec(v___x_5805_);
v___x_5840_ = lean_box(0);
v_isShared_5841_ = v_isSharedCheck_5845_;
goto v_resetjp_5839_;
}
v_resetjp_5839_:
{
lean_object* v___x_5843_; 
if (v_isShared_5841_ == 0)
{
v___x_5843_ = v___x_5840_;
goto v_reusejp_5842_;
}
else
{
lean_object* v_reuseFailAlloc_5844_; 
v_reuseFailAlloc_5844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5844_, 0, v_a_5838_);
v___x_5843_ = v_reuseFailAlloc_5844_;
goto v_reusejp_5842_;
}
v_reusejp_5842_:
{
return v___x_5843_;
}
}
}
}
v___jp_5846_:
{
lean_object* v___x_5859_; 
v___x_5859_ = l_Lean_Meta_Grind_Order_isRing(v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
if (lean_ptr_tag(v___x_5859_) == 0)
{
lean_object* v_a_5860_; uint8_t v___x_5861_; 
v_a_5860_ = lean_ctor_get(v___x_5859_, 0);
lean_inc(v_a_5860_);
lean_dec_ref_known(v___x_5859_, 1);
v___x_5861_ = lean_unbox(v_a_5860_);
if (v___x_5861_ == 0)
{
uint8_t v_kind_5862_; 
v_kind_5862_ = lean_ctor_get_uint8(v_c_5602_, sizeof(void*)*5);
if (v_kind_5862_ == 1)
{
lean_object* v_u_5863_; lean_object* v_v_5864_; lean_object* v___x_5865_; lean_object* v___x_5866_; 
lean_dec(v_a_5725_);
v_u_5863_ = lean_ctor_get(v_c_5602_, 0);
lean_inc(v_u_5863_);
v_v_5864_ = lean_ctor_get(v_c_5602_, 1);
lean_inc(v_v_5864_);
lean_dec_ref(v_c_5602_);
v___x_5865_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17));
v___x_5866_ = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_5865_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
if (lean_ptr_tag(v___x_5866_) == 0)
{
lean_object* v_a_5867_; lean_object* v___x_5868_; 
v_a_5867_ = lean_ctor_get(v___x_5866_, 0);
lean_inc(v_a_5867_);
lean_dec_ref_known(v___x_5866_, 1);
v___x_5868_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5863_, v___y_5848_, v___y_5849_, v___y_5857_);
if (lean_ptr_tag(v___x_5868_) == 0)
{
lean_object* v_a_5869_; lean_object* v___x_5870_; 
v_a_5869_ = lean_ctor_get(v___x_5868_, 0);
lean_inc(v_a_5869_);
lean_dec_ref_known(v___x_5868_, 1);
v___x_5870_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5864_, v___y_5848_, v___y_5849_, v___y_5857_);
if (lean_ptr_tag(v___x_5870_) == 0)
{
lean_object* v_a_5871_; lean_object* v___x_5872_; lean_object* v___x_5873_; lean_object* v___x_5874_; uint8_t v___x_5875_; lean_object* v___x_5876_; 
v_a_5871_ = lean_ctor_get(v___x_5870_, 0);
lean_inc(v_a_5871_);
lean_dec_ref_known(v___x_5870_, 1);
v___x_5872_ = l_Lean_mkApp3(v_a_5867_, v_a_5869_, v_a_5871_, v_h_5847_);
v___x_5873_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5874_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5874_, 0, v___x_5873_);
v___x_5875_ = lean_unbox(v_a_5860_);
lean_dec(v_a_5860_);
lean_ctor_set_uint8(v___x_5874_, sizeof(void*)*1, v___x_5875_);
v___x_5876_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5864_, v_u_5863_, v___x_5874_, v___x_5872_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
return v___x_5876_;
}
else
{
lean_object* v_a_5877_; lean_object* v___x_5879_; uint8_t v_isShared_5880_; uint8_t v_isSharedCheck_5884_; 
lean_dec(v_a_5869_);
lean_dec(v_a_5867_);
lean_dec(v_v_5864_);
lean_dec(v_u_5863_);
lean_dec(v_a_5860_);
lean_dec_ref(v_h_5847_);
v_a_5877_ = lean_ctor_get(v___x_5870_, 0);
v_isSharedCheck_5884_ = !lean_is_exclusive(v___x_5870_);
if (v_isSharedCheck_5884_ == 0)
{
v___x_5879_ = v___x_5870_;
v_isShared_5880_ = v_isSharedCheck_5884_;
goto v_resetjp_5878_;
}
else
{
lean_inc(v_a_5877_);
lean_dec(v___x_5870_);
v___x_5879_ = lean_box(0);
v_isShared_5880_ = v_isSharedCheck_5884_;
goto v_resetjp_5878_;
}
v_resetjp_5878_:
{
lean_object* v___x_5882_; 
if (v_isShared_5880_ == 0)
{
v___x_5882_ = v___x_5879_;
goto v_reusejp_5881_;
}
else
{
lean_object* v_reuseFailAlloc_5883_; 
v_reuseFailAlloc_5883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5883_, 0, v_a_5877_);
v___x_5882_ = v_reuseFailAlloc_5883_;
goto v_reusejp_5881_;
}
v_reusejp_5881_:
{
return v___x_5882_;
}
}
}
}
else
{
lean_object* v_a_5885_; lean_object* v___x_5887_; uint8_t v_isShared_5888_; uint8_t v_isSharedCheck_5892_; 
lean_dec(v_a_5867_);
lean_dec(v_v_5864_);
lean_dec(v_u_5863_);
lean_dec(v_a_5860_);
lean_dec_ref(v_h_5847_);
v_a_5885_ = lean_ctor_get(v___x_5868_, 0);
v_isSharedCheck_5892_ = !lean_is_exclusive(v___x_5868_);
if (v_isSharedCheck_5892_ == 0)
{
v___x_5887_ = v___x_5868_;
v_isShared_5888_ = v_isSharedCheck_5892_;
goto v_resetjp_5886_;
}
else
{
lean_inc(v_a_5885_);
lean_dec(v___x_5868_);
v___x_5887_ = lean_box(0);
v_isShared_5888_ = v_isSharedCheck_5892_;
goto v_resetjp_5886_;
}
v_resetjp_5886_:
{
lean_object* v___x_5890_; 
if (v_isShared_5888_ == 0)
{
v___x_5890_ = v___x_5887_;
goto v_reusejp_5889_;
}
else
{
lean_object* v_reuseFailAlloc_5891_; 
v_reuseFailAlloc_5891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5891_, 0, v_a_5885_);
v___x_5890_ = v_reuseFailAlloc_5891_;
goto v_reusejp_5889_;
}
v_reusejp_5889_:
{
return v___x_5890_;
}
}
}
}
else
{
lean_object* v_a_5893_; lean_object* v___x_5895_; uint8_t v_isShared_5896_; uint8_t v_isSharedCheck_5900_; 
lean_dec(v_v_5864_);
lean_dec(v_u_5863_);
lean_dec(v_a_5860_);
lean_dec_ref(v_h_5847_);
v_a_5893_ = lean_ctor_get(v___x_5866_, 0);
v_isSharedCheck_5900_ = !lean_is_exclusive(v___x_5866_);
if (v_isSharedCheck_5900_ == 0)
{
v___x_5895_ = v___x_5866_;
v_isShared_5896_ = v_isSharedCheck_5900_;
goto v_resetjp_5894_;
}
else
{
lean_inc(v_a_5893_);
lean_dec(v___x_5866_);
v___x_5895_ = lean_box(0);
v_isShared_5896_ = v_isSharedCheck_5900_;
goto v_resetjp_5894_;
}
v_resetjp_5894_:
{
lean_object* v___x_5898_; 
if (v_isShared_5896_ == 0)
{
v___x_5898_ = v___x_5895_;
goto v_reusejp_5897_;
}
else
{
lean_object* v_reuseFailAlloc_5899_; 
v_reuseFailAlloc_5899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5899_, 0, v_a_5893_);
v___x_5898_ = v_reuseFailAlloc_5899_;
goto v_reusejp_5897_;
}
v_reusejp_5897_:
{
return v___x_5898_;
}
}
}
}
else
{
lean_object* v_u_5901_; lean_object* v_v_5902_; lean_object* v___x_5903_; 
lean_dec(v_a_5860_);
v_u_5901_ = lean_ctor_get(v_c_5602_, 0);
lean_inc(v_u_5901_);
v_v_5902_ = lean_ctor_get(v_c_5602_, 1);
lean_inc(v_v_5902_);
lean_dec_ref(v_c_5602_);
v___x_5903_ = l_Lean_Meta_Grind_Order_hasLt(v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
if (lean_ptr_tag(v___x_5903_) == 0)
{
lean_object* v_a_5904_; uint8_t v___x_5905_; 
v_a_5904_ = lean_ctor_get(v___x_5903_, 0);
lean_inc(v_a_5904_);
lean_dec_ref_known(v___x_5903_, 1);
v___x_5905_ = lean_unbox(v_a_5904_);
if (v___x_5905_ == 0)
{
lean_object* v___x_5906_; lean_object* v___x_5907_; 
lean_dec(v_a_5725_);
v___x_5906_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19));
v___x_5907_ = l_Lean_Meta_Grind_Order_mkLeLinearPrefix(v___x_5906_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
if (lean_ptr_tag(v___x_5907_) == 0)
{
lean_object* v_a_5908_; lean_object* v___x_5909_; 
v_a_5908_ = lean_ctor_get(v___x_5907_, 0);
lean_inc(v_a_5908_);
lean_dec_ref_known(v___x_5907_, 1);
v___x_5909_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5901_, v___y_5848_, v___y_5849_, v___y_5857_);
if (lean_ptr_tag(v___x_5909_) == 0)
{
lean_object* v_a_5910_; lean_object* v___x_5911_; 
v_a_5910_ = lean_ctor_get(v___x_5909_, 0);
lean_inc(v_a_5910_);
lean_dec_ref_known(v___x_5909_, 1);
v___x_5911_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5902_, v___y_5848_, v___y_5849_, v___y_5857_);
if (lean_ptr_tag(v___x_5911_) == 0)
{
lean_object* v_a_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; lean_object* v___x_5915_; uint8_t v___x_5916_; lean_object* v___x_5917_; 
v_a_5912_ = lean_ctor_get(v___x_5911_, 0);
lean_inc(v_a_5912_);
lean_dec_ref_known(v___x_5911_, 1);
v___x_5913_ = l_Lean_mkApp3(v_a_5908_, v_a_5910_, v_a_5912_, v_h_5847_);
v___x_5914_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5915_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5915_, 0, v___x_5914_);
v___x_5916_ = lean_unbox(v_a_5904_);
lean_dec(v_a_5904_);
lean_ctor_set_uint8(v___x_5915_, sizeof(void*)*1, v___x_5916_);
v___x_5917_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5902_, v_u_5901_, v___x_5915_, v___x_5913_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
return v___x_5917_;
}
else
{
lean_object* v_a_5918_; lean_object* v___x_5920_; uint8_t v_isShared_5921_; uint8_t v_isSharedCheck_5925_; 
lean_dec(v_a_5910_);
lean_dec(v_a_5908_);
lean_dec(v_a_5904_);
lean_dec(v_v_5902_);
lean_dec(v_u_5901_);
lean_dec_ref(v_h_5847_);
v_a_5918_ = lean_ctor_get(v___x_5911_, 0);
v_isSharedCheck_5925_ = !lean_is_exclusive(v___x_5911_);
if (v_isSharedCheck_5925_ == 0)
{
v___x_5920_ = v___x_5911_;
v_isShared_5921_ = v_isSharedCheck_5925_;
goto v_resetjp_5919_;
}
else
{
lean_inc(v_a_5918_);
lean_dec(v___x_5911_);
v___x_5920_ = lean_box(0);
v_isShared_5921_ = v_isSharedCheck_5925_;
goto v_resetjp_5919_;
}
v_resetjp_5919_:
{
lean_object* v___x_5923_; 
if (v_isShared_5921_ == 0)
{
v___x_5923_ = v___x_5920_;
goto v_reusejp_5922_;
}
else
{
lean_object* v_reuseFailAlloc_5924_; 
v_reuseFailAlloc_5924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5924_, 0, v_a_5918_);
v___x_5923_ = v_reuseFailAlloc_5924_;
goto v_reusejp_5922_;
}
v_reusejp_5922_:
{
return v___x_5923_;
}
}
}
}
else
{
lean_object* v_a_5926_; lean_object* v___x_5928_; uint8_t v_isShared_5929_; uint8_t v_isSharedCheck_5933_; 
lean_dec(v_a_5908_);
lean_dec(v_a_5904_);
lean_dec(v_v_5902_);
lean_dec(v_u_5901_);
lean_dec_ref(v_h_5847_);
v_a_5926_ = lean_ctor_get(v___x_5909_, 0);
v_isSharedCheck_5933_ = !lean_is_exclusive(v___x_5909_);
if (v_isSharedCheck_5933_ == 0)
{
v___x_5928_ = v___x_5909_;
v_isShared_5929_ = v_isSharedCheck_5933_;
goto v_resetjp_5927_;
}
else
{
lean_inc(v_a_5926_);
lean_dec(v___x_5909_);
v___x_5928_ = lean_box(0);
v_isShared_5929_ = v_isSharedCheck_5933_;
goto v_resetjp_5927_;
}
v_resetjp_5927_:
{
lean_object* v___x_5931_; 
if (v_isShared_5929_ == 0)
{
v___x_5931_ = v___x_5928_;
goto v_reusejp_5930_;
}
else
{
lean_object* v_reuseFailAlloc_5932_; 
v_reuseFailAlloc_5932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5932_, 0, v_a_5926_);
v___x_5931_ = v_reuseFailAlloc_5932_;
goto v_reusejp_5930_;
}
v_reusejp_5930_:
{
return v___x_5931_;
}
}
}
}
else
{
lean_object* v_a_5934_; lean_object* v___x_5936_; uint8_t v_isShared_5937_; uint8_t v_isSharedCheck_5941_; 
lean_dec(v_a_5904_);
lean_dec(v_v_5902_);
lean_dec(v_u_5901_);
lean_dec_ref(v_h_5847_);
v_a_5934_ = lean_ctor_get(v___x_5907_, 0);
v_isSharedCheck_5941_ = !lean_is_exclusive(v___x_5907_);
if (v_isSharedCheck_5941_ == 0)
{
v___x_5936_ = v___x_5907_;
v_isShared_5937_ = v_isSharedCheck_5941_;
goto v_resetjp_5935_;
}
else
{
lean_inc(v_a_5934_);
lean_dec(v___x_5907_);
v___x_5936_ = lean_box(0);
v_isShared_5937_ = v_isSharedCheck_5941_;
goto v_resetjp_5935_;
}
v_resetjp_5935_:
{
lean_object* v___x_5939_; 
if (v_isShared_5937_ == 0)
{
v___x_5939_ = v___x_5936_;
goto v_reusejp_5938_;
}
else
{
lean_object* v_reuseFailAlloc_5940_; 
v_reuseFailAlloc_5940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5940_, 0, v_a_5934_);
v___x_5939_ = v_reuseFailAlloc_5940_;
goto v_reusejp_5938_;
}
v_reusejp_5938_:
{
return v___x_5939_;
}
}
}
}
else
{
lean_object* v___x_5942_; lean_object* v___x_5943_; 
lean_dec(v_a_5904_);
v___x_5942_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21));
v___x_5943_ = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_5942_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
if (lean_ptr_tag(v___x_5943_) == 0)
{
lean_object* v_a_5944_; lean_object* v___x_5945_; 
v_a_5944_ = lean_ctor_get(v___x_5943_, 0);
lean_inc(v_a_5944_);
lean_dec_ref_known(v___x_5943_, 1);
v___x_5945_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5901_, v___y_5848_, v___y_5849_, v___y_5857_);
if (lean_ptr_tag(v___x_5945_) == 0)
{
lean_object* v_a_5946_; lean_object* v___x_5947_; 
v_a_5946_ = lean_ctor_get(v___x_5945_, 0);
lean_inc(v_a_5946_);
lean_dec_ref_known(v___x_5945_, 1);
v___x_5947_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5902_, v___y_5848_, v___y_5849_, v___y_5857_);
if (lean_ptr_tag(v___x_5947_) == 0)
{
lean_object* v_a_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; uint8_t v___x_5952_; lean_object* v___x_5953_; 
v_a_5948_ = lean_ctor_get(v___x_5947_, 0);
lean_inc(v_a_5948_);
lean_dec_ref_known(v___x_5947_, 1);
v___x_5949_ = l_Lean_mkApp3(v_a_5944_, v_a_5946_, v_a_5948_, v_h_5847_);
v___x_5950_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5951_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5951_, 0, v___x_5950_);
v___x_5952_ = lean_unbox(v_a_5725_);
lean_dec(v_a_5725_);
lean_ctor_set_uint8(v___x_5951_, sizeof(void*)*1, v___x_5952_);
v___x_5953_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5902_, v_u_5901_, v___x_5951_, v___x_5949_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_, v___y_5856_, v___y_5857_, v___y_5858_);
return v___x_5953_;
}
else
{
lean_object* v_a_5954_; lean_object* v___x_5956_; uint8_t v_isShared_5957_; uint8_t v_isSharedCheck_5961_; 
lean_dec(v_a_5946_);
lean_dec(v_a_5944_);
lean_dec(v_v_5902_);
lean_dec(v_u_5901_);
lean_dec_ref(v_h_5847_);
lean_dec(v_a_5725_);
v_a_5954_ = lean_ctor_get(v___x_5947_, 0);
v_isSharedCheck_5961_ = !lean_is_exclusive(v___x_5947_);
if (v_isSharedCheck_5961_ == 0)
{
v___x_5956_ = v___x_5947_;
v_isShared_5957_ = v_isSharedCheck_5961_;
goto v_resetjp_5955_;
}
else
{
lean_inc(v_a_5954_);
lean_dec(v___x_5947_);
v___x_5956_ = lean_box(0);
v_isShared_5957_ = v_isSharedCheck_5961_;
goto v_resetjp_5955_;
}
v_resetjp_5955_:
{
lean_object* v___x_5959_; 
if (v_isShared_5957_ == 0)
{
v___x_5959_ = v___x_5956_;
goto v_reusejp_5958_;
}
else
{
lean_object* v_reuseFailAlloc_5960_; 
v_reuseFailAlloc_5960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5960_, 0, v_a_5954_);
v___x_5959_ = v_reuseFailAlloc_5960_;
goto v_reusejp_5958_;
}
v_reusejp_5958_:
{
return v___x_5959_;
}
}
}
}
else
{
lean_object* v_a_5962_; lean_object* v___x_5964_; uint8_t v_isShared_5965_; uint8_t v_isSharedCheck_5969_; 
lean_dec(v_a_5944_);
lean_dec(v_v_5902_);
lean_dec(v_u_5901_);
lean_dec_ref(v_h_5847_);
lean_dec(v_a_5725_);
v_a_5962_ = lean_ctor_get(v___x_5945_, 0);
v_isSharedCheck_5969_ = !lean_is_exclusive(v___x_5945_);
if (v_isSharedCheck_5969_ == 0)
{
v___x_5964_ = v___x_5945_;
v_isShared_5965_ = v_isSharedCheck_5969_;
goto v_resetjp_5963_;
}
else
{
lean_inc(v_a_5962_);
lean_dec(v___x_5945_);
v___x_5964_ = lean_box(0);
v_isShared_5965_ = v_isSharedCheck_5969_;
goto v_resetjp_5963_;
}
v_resetjp_5963_:
{
lean_object* v___x_5967_; 
if (v_isShared_5965_ == 0)
{
v___x_5967_ = v___x_5964_;
goto v_reusejp_5966_;
}
else
{
lean_object* v_reuseFailAlloc_5968_; 
v_reuseFailAlloc_5968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5968_, 0, v_a_5962_);
v___x_5967_ = v_reuseFailAlloc_5968_;
goto v_reusejp_5966_;
}
v_reusejp_5966_:
{
return v___x_5967_;
}
}
}
}
else
{
lean_object* v_a_5970_; lean_object* v___x_5972_; uint8_t v_isShared_5973_; uint8_t v_isSharedCheck_5977_; 
lean_dec(v_v_5902_);
lean_dec(v_u_5901_);
lean_dec_ref(v_h_5847_);
lean_dec(v_a_5725_);
v_a_5970_ = lean_ctor_get(v___x_5943_, 0);
v_isSharedCheck_5977_ = !lean_is_exclusive(v___x_5943_);
if (v_isSharedCheck_5977_ == 0)
{
v___x_5972_ = v___x_5943_;
v_isShared_5973_ = v_isSharedCheck_5977_;
goto v_resetjp_5971_;
}
else
{
lean_inc(v_a_5970_);
lean_dec(v___x_5943_);
v___x_5972_ = lean_box(0);
v_isShared_5973_ = v_isSharedCheck_5977_;
goto v_resetjp_5971_;
}
v_resetjp_5971_:
{
lean_object* v___x_5975_; 
if (v_isShared_5973_ == 0)
{
v___x_5975_ = v___x_5972_;
goto v_reusejp_5974_;
}
else
{
lean_object* v_reuseFailAlloc_5976_; 
v_reuseFailAlloc_5976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5976_, 0, v_a_5970_);
v___x_5975_ = v_reuseFailAlloc_5976_;
goto v_reusejp_5974_;
}
v_reusejp_5974_:
{
return v___x_5975_;
}
}
}
}
}
else
{
lean_object* v_a_5978_; lean_object* v___x_5980_; uint8_t v_isShared_5981_; uint8_t v_isSharedCheck_5985_; 
lean_dec(v_v_5902_);
lean_dec(v_u_5901_);
lean_dec_ref(v_h_5847_);
lean_dec(v_a_5725_);
v_a_5978_ = lean_ctor_get(v___x_5903_, 0);
v_isSharedCheck_5985_ = !lean_is_exclusive(v___x_5903_);
if (v_isSharedCheck_5985_ == 0)
{
v___x_5980_ = v___x_5903_;
v_isShared_5981_ = v_isSharedCheck_5985_;
goto v_resetjp_5979_;
}
else
{
lean_inc(v_a_5978_);
lean_dec(v___x_5903_);
v___x_5980_ = lean_box(0);
v_isShared_5981_ = v_isSharedCheck_5985_;
goto v_resetjp_5979_;
}
v_resetjp_5979_:
{
lean_object* v___x_5983_; 
if (v_isShared_5981_ == 0)
{
v___x_5983_ = v___x_5980_;
goto v_reusejp_5982_;
}
else
{
lean_object* v_reuseFailAlloc_5984_; 
v_reuseFailAlloc_5984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5984_, 0, v_a_5978_);
v___x_5983_ = v_reuseFailAlloc_5984_;
goto v_reusejp_5982_;
}
v_reusejp_5982_:
{
return v___x_5983_;
}
}
}
}
}
else
{
uint8_t v_kind_5986_; 
lean_dec(v_a_5860_);
v_kind_5986_ = lean_ctor_get_uint8(v_c_5602_, sizeof(void*)*5);
if (v_kind_5986_ == 1)
{
lean_object* v_u_5987_; lean_object* v_v_5988_; lean_object* v_k_5989_; lean_object* v___x_5990_; 
v_u_5987_ = lean_ctor_get(v_c_5602_, 0);
lean_inc(v_u_5987_);
v_v_5988_ = lean_ctor_get(v_c_5602_, 1);
lean_inc(v_v_5988_);
v_k_5989_ = lean_ctor_get(v_c_5602_, 2);
lean_inc(v_k_5989_);
lean_dec_ref(v_c_5602_);
v___x_5990_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23));
v___y_5788_ = v_kind_5986_;
v___y_5789_ = v___y_5855_;
v___y_5790_ = v___y_5856_;
v___y_5791_ = v___y_5853_;
v___y_5792_ = v___y_5858_;
v___y_5793_ = v___y_5850_;
v___y_5794_ = v___y_5851_;
v___y_5795_ = v___y_5854_;
v___y_5796_ = v___y_5849_;
v___y_5797_ = v_u_5987_;
v___y_5798_ = v_k_5989_;
v___y_5799_ = v_v_5988_;
v___y_5800_ = v_h_5847_;
v___y_5801_ = v___y_5848_;
v___y_5802_ = v___y_5852_;
v___y_5803_ = v___y_5857_;
v___y_5804_ = v___x_5990_;
goto v___jp_5787_;
}
else
{
lean_object* v_u_5991_; lean_object* v_v_5992_; lean_object* v_k_5993_; lean_object* v___x_5994_; 
v_u_5991_ = lean_ctor_get(v_c_5602_, 0);
lean_inc(v_u_5991_);
v_v_5992_ = lean_ctor_get(v_c_5602_, 1);
lean_inc(v_v_5992_);
v_k_5993_ = lean_ctor_get(v_c_5602_, 2);
lean_inc(v_k_5993_);
lean_dec_ref(v_c_5602_);
v___x_5994_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25));
v___y_5788_ = v_kind_5986_;
v___y_5789_ = v___y_5855_;
v___y_5790_ = v___y_5856_;
v___y_5791_ = v___y_5853_;
v___y_5792_ = v___y_5858_;
v___y_5793_ = v___y_5850_;
v___y_5794_ = v___y_5851_;
v___y_5795_ = v___y_5854_;
v___y_5796_ = v___y_5849_;
v___y_5797_ = v_u_5991_;
v___y_5798_ = v_k_5993_;
v___y_5799_ = v_v_5992_;
v___y_5800_ = v_h_5847_;
v___y_5801_ = v___y_5848_;
v___y_5802_ = v___y_5852_;
v___y_5803_ = v___y_5857_;
v___y_5804_ = v___x_5994_;
goto v___jp_5787_;
}
}
}
else
{
lean_object* v_a_5995_; lean_object* v___x_5997_; uint8_t v_isShared_5998_; uint8_t v_isSharedCheck_6002_; 
lean_dec_ref(v_h_5847_);
lean_dec(v_a_5725_);
lean_dec_ref(v_c_5602_);
v_a_5995_ = lean_ctor_get(v___x_5859_, 0);
v_isSharedCheck_6002_ = !lean_is_exclusive(v___x_5859_);
if (v_isSharedCheck_6002_ == 0)
{
v___x_5997_ = v___x_5859_;
v_isShared_5998_ = v_isSharedCheck_6002_;
goto v_resetjp_5996_;
}
else
{
lean_inc(v_a_5995_);
lean_dec(v___x_5859_);
v___x_5997_ = lean_box(0);
v_isShared_5998_ = v_isSharedCheck_6002_;
goto v_resetjp_5996_;
}
v_resetjp_5996_:
{
lean_object* v___x_6000_; 
if (v_isShared_5998_ == 0)
{
v___x_6000_ = v___x_5997_;
goto v_reusejp_5999_;
}
else
{
lean_object* v_reuseFailAlloc_6001_; 
v_reuseFailAlloc_6001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6001_, 0, v_a_5995_);
v___x_6000_ = v_reuseFailAlloc_6001_;
goto v_reusejp_5999_;
}
v_reusejp_5999_:
{
return v___x_6000_;
}
}
}
}
v___jp_6003_:
{
lean_object* v_h_x3f_6015_; 
v_h_x3f_6015_ = lean_ctor_get(v_c_5602_, 4);
if (lean_obj_tag(v_h_x3f_6015_) == 1)
{
lean_object* v_e_6016_; lean_object* v_val_6017_; lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6020_; 
v_e_6016_ = lean_ctor_get(v_c_5602_, 3);
v_val_6017_ = lean_ctor_get(v_h_x3f_6015_, 0);
v___x_6018_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28);
lean_inc_ref(v_e_5603_);
v___x_6019_ = l_Lean_Meta_mkOfEqFalseCore(v_e_5603_, v_he_5604_);
lean_inc(v_val_6017_);
lean_inc_ref(v_e_6016_);
v___x_6020_ = l_Lean_mkApp4(v___x_6018_, v_e_5603_, v_e_6016_, v_val_6017_, v___x_6019_);
v_h_5847_ = v___x_6020_;
v___y_5848_ = v___y_6004_;
v___y_5849_ = v___y_6005_;
v___y_5850_ = v___y_6006_;
v___y_5851_ = v___y_6007_;
v___y_5852_ = v___y_6008_;
v___y_5853_ = v___y_6009_;
v___y_5854_ = v___y_6010_;
v___y_5855_ = v___y_6011_;
v___y_5856_ = v___y_6012_;
v___y_5857_ = v___y_6013_;
v___y_5858_ = v___y_6014_;
goto v___jp_5846_;
}
else
{
lean_object* v___x_6021_; 
v___x_6021_ = l_Lean_Meta_mkOfEqFalseCore(v_e_5603_, v_he_5604_);
v_h_5847_ = v___x_6021_;
v___y_5848_ = v___y_6004_;
v___y_5849_ = v___y_6005_;
v___y_5850_ = v___y_6006_;
v___y_5851_ = v___y_6007_;
v___y_5852_ = v___y_6008_;
v___y_5853_ = v___y_6009_;
v___y_5854_ = v___y_6010_;
v___y_5855_ = v___y_6011_;
v___y_5856_ = v___y_6012_;
v___y_5857_ = v___y_6013_;
v___y_5858_ = v___y_6014_;
goto v___jp_5846_;
}
}
}
}
else
{
lean_object* v_a_6048_; lean_object* v___x_6050_; uint8_t v_isShared_6051_; uint8_t v_isSharedCheck_6055_; 
lean_dec_ref(v_he_5604_);
lean_dec_ref(v_e_5603_);
lean_dec_ref(v_c_5602_);
v_a_6048_ = lean_ctor_get(v___x_5724_, 0);
v_isSharedCheck_6055_ = !lean_is_exclusive(v___x_5724_);
if (v_isSharedCheck_6055_ == 0)
{
v___x_6050_ = v___x_5724_;
v_isShared_6051_ = v_isSharedCheck_6055_;
goto v_resetjp_6049_;
}
else
{
lean_inc(v_a_6048_);
lean_dec(v___x_5724_);
v___x_6050_ = lean_box(0);
v_isShared_6051_ = v_isSharedCheck_6055_;
goto v_resetjp_6049_;
}
v_resetjp_6049_:
{
lean_object* v___x_6053_; 
if (v_isShared_6051_ == 0)
{
v___x_6053_ = v___x_6050_;
goto v_reusejp_6052_;
}
else
{
lean_object* v_reuseFailAlloc_6054_; 
v_reuseFailAlloc_6054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6054_, 0, v_a_6048_);
v___x_6053_ = v_reuseFailAlloc_6054_;
goto v_reusejp_6052_;
}
v_reusejp_6052_:
{
return v___x_6053_;
}
}
}
v___jp_5617_:
{
lean_object* v___x_5634_; lean_object* v___x_5635_; 
v___x_5634_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5634_, 0, v_k_x27_5620_);
lean_ctor_set_uint8(v___x_5634_, sizeof(void*)*1, v_strict_5622_);
v___x_5635_ = l_Lean_Meta_Grind_Order_addEdge(v___y_5619_, v___y_5618_, v___x_5634_, v_h_5621_, v___y_5623_, v___y_5624_, v___y_5625_, v___y_5626_, v___y_5627_, v___y_5628_, v___y_5629_, v___y_5630_, v___y_5631_, v___y_5632_, v___y_5633_);
return v___x_5635_;
}
v___jp_5636_:
{
lean_object* v___x_5658_; uint8_t v___x_5659_; 
lean_inc_ref(v___y_5654_);
v___x_5658_ = l_Lean_mkApp6(v___y_5654_, v___y_5650_, v___y_5653_, v___y_5655_, v___y_5657_, v___y_5638_, v___y_5642_);
v___x_5659_ = 0;
v___y_5618_ = v___y_5648_;
v___y_5619_ = v___y_5649_;
v_k_x27_5620_ = v___y_5645_;
v_h_5621_ = v___x_5658_;
v_strict_5622_ = v___x_5659_;
v___y_5623_ = v___y_5651_;
v___y_5624_ = v___y_5647_;
v___y_5625_ = v___y_5643_;
v___y_5626_ = v___y_5646_;
v___y_5627_ = v___y_5652_;
v___y_5628_ = v___y_5640_;
v___y_5629_ = v___y_5644_;
v___y_5630_ = v___y_5637_;
v___y_5631_ = v___y_5639_;
v___y_5632_ = v___y_5656_;
v___y_5633_ = v___y_5641_;
goto v___jp_5617_;
}
v___jp_5660_:
{
lean_object* v___x_5679_; 
v___x_5679_ = l_Lean_Meta_Grind_Order_isInt(v___y_5673_, v___y_5670_, v___y_5667_, v___y_5668_, v___y_5674_, v___y_5664_, v___y_5669_, v___y_5662_, v___y_5663_, v___y_5677_, v___y_5665_);
if (lean_ptr_tag(v___x_5679_) == 0)
{
lean_object* v_a_5680_; uint8_t v___x_5681_; 
v_a_5680_ = lean_ctor_get(v___x_5679_, 0);
lean_inc(v_a_5680_);
lean_dec_ref_known(v___x_5679_, 1);
v___x_5681_ = lean_unbox(v_a_5680_);
lean_dec(v_a_5680_);
if (v___x_5681_ == 0)
{
lean_dec_ref(v___y_5676_);
lean_dec_ref(v___y_5661_);
v___y_5618_ = v___y_5671_;
v___y_5619_ = v___y_5672_;
v_k_x27_5620_ = v___y_5675_;
v_h_5621_ = v___y_5666_;
v_strict_5622_ = v___y_5678_;
v___y_5623_ = v___y_5673_;
v___y_5624_ = v___y_5670_;
v___y_5625_ = v___y_5667_;
v___y_5626_ = v___y_5668_;
v___y_5627_ = v___y_5674_;
v___y_5628_ = v___y_5664_;
v___y_5629_ = v___y_5669_;
v___y_5630_ = v___y_5662_;
v___y_5631_ = v___y_5663_;
v___y_5632_ = v___y_5677_;
v___y_5633_ = v___y_5665_;
goto v___jp_5617_;
}
else
{
if (v___y_5678_ == 0)
{
lean_dec_ref(v___y_5676_);
lean_dec_ref(v___y_5661_);
v___y_5618_ = v___y_5671_;
v___y_5619_ = v___y_5672_;
v_k_x27_5620_ = v___y_5675_;
v_h_5621_ = v___y_5666_;
v_strict_5622_ = v___y_5678_;
v___y_5623_ = v___y_5673_;
v___y_5624_ = v___y_5670_;
v___y_5625_ = v___y_5667_;
v___y_5626_ = v___y_5668_;
v___y_5627_ = v___y_5674_;
v___y_5628_ = v___y_5664_;
v___y_5629_ = v___y_5669_;
v___y_5630_ = v___y_5662_;
v___y_5631_ = v___y_5663_;
v___y_5632_ = v___y_5677_;
v___y_5633_ = v___y_5665_;
goto v___jp_5617_;
}
else
{
lean_object* v___x_5682_; 
v___x_5682_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5672_, v___y_5673_, v___y_5670_, v___y_5677_);
if (lean_ptr_tag(v___x_5682_) == 0)
{
lean_object* v_a_5683_; lean_object* v___x_5684_; 
v_a_5683_ = lean_ctor_get(v___x_5682_, 0);
lean_inc(v_a_5683_);
lean_dec_ref_known(v___x_5682_, 1);
v___x_5684_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5671_, v___y_5673_, v___y_5670_, v___y_5677_);
if (lean_ptr_tag(v___x_5684_) == 0)
{
lean_object* v_a_5685_; lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; uint8_t v___x_5690_; 
v_a_5685_ = lean_ctor_get(v___x_5684_, 0);
lean_inc(v_a_5685_);
lean_dec_ref_known(v___x_5684_, 1);
v___x_5686_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2);
v___x_5687_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3);
v___x_5688_ = lean_int_sub(v___y_5675_, v___x_5687_);
lean_dec(v___y_5675_);
v___x_5689_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5690_ = lean_int_dec_le(v___x_5689_, v___x_5688_);
if (v___x_5690_ == 0)
{
lean_object* v___x_5691_; lean_object* v___x_5692_; lean_object* v___x_5693_; lean_object* v___x_5694_; lean_object* v___x_5695_; lean_object* v___x_5696_; lean_object* v___x_5697_; 
v___x_5691_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5692_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5693_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5694_ = lean_int_neg(v___x_5688_);
v___x_5695_ = l_Int_toNat(v___x_5694_);
lean_dec(v___x_5694_);
v___x_5696_ = l_Lean_instToExprInt_mkNat(v___x_5695_);
v___x_5697_ = l_Lean_mkApp3(v___x_5691_, v___x_5692_, v___x_5693_, v___x_5696_);
v___y_5637_ = v___y_5662_;
v___y_5638_ = v___y_5661_;
v___y_5639_ = v___y_5663_;
v___y_5640_ = v___y_5664_;
v___y_5641_ = v___y_5665_;
v___y_5642_ = v___y_5666_;
v___y_5643_ = v___y_5667_;
v___y_5644_ = v___y_5669_;
v___y_5645_ = v___x_5688_;
v___y_5646_ = v___y_5668_;
v___y_5647_ = v___y_5670_;
v___y_5648_ = v___y_5671_;
v___y_5649_ = v___y_5672_;
v___y_5650_ = v_a_5683_;
v___y_5651_ = v___y_5673_;
v___y_5652_ = v___y_5674_;
v___y_5653_ = v_a_5685_;
v___y_5654_ = v___x_5686_;
v___y_5655_ = v___y_5676_;
v___y_5656_ = v___y_5677_;
v___y_5657_ = v___x_5697_;
goto v___jp_5636_;
}
else
{
lean_object* v___x_5698_; lean_object* v___x_5699_; 
v___x_5698_ = l_Int_toNat(v___x_5688_);
v___x_5699_ = l_Lean_instToExprInt_mkNat(v___x_5698_);
v___y_5637_ = v___y_5662_;
v___y_5638_ = v___y_5661_;
v___y_5639_ = v___y_5663_;
v___y_5640_ = v___y_5664_;
v___y_5641_ = v___y_5665_;
v___y_5642_ = v___y_5666_;
v___y_5643_ = v___y_5667_;
v___y_5644_ = v___y_5669_;
v___y_5645_ = v___x_5688_;
v___y_5646_ = v___y_5668_;
v___y_5647_ = v___y_5670_;
v___y_5648_ = v___y_5671_;
v___y_5649_ = v___y_5672_;
v___y_5650_ = v_a_5683_;
v___y_5651_ = v___y_5673_;
v___y_5652_ = v___y_5674_;
v___y_5653_ = v_a_5685_;
v___y_5654_ = v___x_5686_;
v___y_5655_ = v___y_5676_;
v___y_5656_ = v___y_5677_;
v___y_5657_ = v___x_5699_;
goto v___jp_5636_;
}
}
else
{
lean_object* v_a_5700_; lean_object* v___x_5702_; uint8_t v_isShared_5703_; uint8_t v_isSharedCheck_5707_; 
lean_dec(v_a_5683_);
lean_dec_ref(v___y_5676_);
lean_dec(v___y_5675_);
lean_dec(v___y_5672_);
lean_dec(v___y_5671_);
lean_dec_ref(v___y_5666_);
lean_dec_ref(v___y_5661_);
v_a_5700_ = lean_ctor_get(v___x_5684_, 0);
v_isSharedCheck_5707_ = !lean_is_exclusive(v___x_5684_);
if (v_isSharedCheck_5707_ == 0)
{
v___x_5702_ = v___x_5684_;
v_isShared_5703_ = v_isSharedCheck_5707_;
goto v_resetjp_5701_;
}
else
{
lean_inc(v_a_5700_);
lean_dec(v___x_5684_);
v___x_5702_ = lean_box(0);
v_isShared_5703_ = v_isSharedCheck_5707_;
goto v_resetjp_5701_;
}
v_resetjp_5701_:
{
lean_object* v___x_5705_; 
if (v_isShared_5703_ == 0)
{
v___x_5705_ = v___x_5702_;
goto v_reusejp_5704_;
}
else
{
lean_object* v_reuseFailAlloc_5706_; 
v_reuseFailAlloc_5706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5706_, 0, v_a_5700_);
v___x_5705_ = v_reuseFailAlloc_5706_;
goto v_reusejp_5704_;
}
v_reusejp_5704_:
{
return v___x_5705_;
}
}
}
}
else
{
lean_object* v_a_5708_; lean_object* v___x_5710_; uint8_t v_isShared_5711_; uint8_t v_isSharedCheck_5715_; 
lean_dec_ref(v___y_5676_);
lean_dec(v___y_5675_);
lean_dec(v___y_5672_);
lean_dec(v___y_5671_);
lean_dec_ref(v___y_5666_);
lean_dec_ref(v___y_5661_);
v_a_5708_ = lean_ctor_get(v___x_5682_, 0);
v_isSharedCheck_5715_ = !lean_is_exclusive(v___x_5682_);
if (v_isSharedCheck_5715_ == 0)
{
v___x_5710_ = v___x_5682_;
v_isShared_5711_ = v_isSharedCheck_5715_;
goto v_resetjp_5709_;
}
else
{
lean_inc(v_a_5708_);
lean_dec(v___x_5682_);
v___x_5710_ = lean_box(0);
v_isShared_5711_ = v_isSharedCheck_5715_;
goto v_resetjp_5709_;
}
v_resetjp_5709_:
{
lean_object* v___x_5713_; 
if (v_isShared_5711_ == 0)
{
v___x_5713_ = v___x_5710_;
goto v_reusejp_5712_;
}
else
{
lean_object* v_reuseFailAlloc_5714_; 
v_reuseFailAlloc_5714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5714_, 0, v_a_5708_);
v___x_5713_ = v_reuseFailAlloc_5714_;
goto v_reusejp_5712_;
}
v_reusejp_5712_:
{
return v___x_5713_;
}
}
}
}
}
}
else
{
lean_object* v_a_5716_; lean_object* v___x_5718_; uint8_t v_isShared_5719_; uint8_t v_isSharedCheck_5723_; 
lean_dec_ref(v___y_5676_);
lean_dec(v___y_5675_);
lean_dec(v___y_5672_);
lean_dec(v___y_5671_);
lean_dec_ref(v___y_5666_);
lean_dec_ref(v___y_5661_);
v_a_5716_ = lean_ctor_get(v___x_5679_, 0);
v_isSharedCheck_5723_ = !lean_is_exclusive(v___x_5679_);
if (v_isSharedCheck_5723_ == 0)
{
v___x_5718_ = v___x_5679_;
v_isShared_5719_ = v_isSharedCheck_5723_;
goto v_resetjp_5717_;
}
else
{
lean_inc(v_a_5716_);
lean_dec(v___x_5679_);
v___x_5718_ = lean_box(0);
v_isShared_5719_ = v_isSharedCheck_5723_;
goto v_resetjp_5717_;
}
v_resetjp_5717_:
{
lean_object* v___x_5721_; 
if (v_isShared_5719_ == 0)
{
v___x_5721_ = v___x_5718_;
goto v_reusejp_5720_;
}
else
{
lean_object* v_reuseFailAlloc_5722_; 
v_reuseFailAlloc_5722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5722_, 0, v_a_5716_);
v___x_5721_ = v_reuseFailAlloc_5722_;
goto v_reusejp_5720_;
}
v_reusejp_5720_:
{
return v___x_5721_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___boxed(lean_object* v_c_6056_, lean_object* v_e_6057_, lean_object* v_he_6058_, lean_object* v_a_6059_, lean_object* v_a_6060_, lean_object* v_a_6061_, lean_object* v_a_6062_, lean_object* v_a_6063_, lean_object* v_a_6064_, lean_object* v_a_6065_, lean_object* v_a_6066_, lean_object* v_a_6067_, lean_object* v_a_6068_, lean_object* v_a_6069_, lean_object* v_a_6070_){
_start:
{
lean_object* v_res_6071_; 
v_res_6071_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_c_6056_, v_e_6057_, v_he_6058_, v_a_6059_, v_a_6060_, v_a_6061_, v_a_6062_, v_a_6063_, v_a_6064_, v_a_6065_, v_a_6066_, v_a_6067_, v_a_6068_, v_a_6069_);
lean_dec(v_a_6069_);
lean_dec_ref(v_a_6068_);
lean_dec(v_a_6067_);
lean_dec_ref(v_a_6066_);
lean_dec(v_a_6065_);
lean_dec_ref(v_a_6064_);
lean_dec(v_a_6063_);
lean_dec_ref(v_a_6062_);
lean_dec(v_a_6061_);
lean_dec(v_a_6060_);
lean_dec(v_a_6059_);
return v_res_6071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(lean_object* v_e_6072_, lean_object* v_a_6073_, lean_object* v_a_6074_){
_start:
{
lean_object* v___x_6076_; 
v___x_6076_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6073_, v_a_6074_);
if (lean_ptr_tag(v___x_6076_) == 0)
{
lean_object* v_a_6077_; lean_object* v___x_6079_; uint8_t v_isShared_6080_; uint8_t v_isSharedCheck_6086_; 
v_a_6077_ = lean_ctor_get(v___x_6076_, 0);
v_isSharedCheck_6086_ = !lean_is_exclusive(v___x_6076_);
if (v_isSharedCheck_6086_ == 0)
{
v___x_6079_ = v___x_6076_;
v_isShared_6080_ = v_isSharedCheck_6086_;
goto v_resetjp_6078_;
}
else
{
lean_inc(v_a_6077_);
lean_dec(v___x_6076_);
v___x_6079_ = lean_box(0);
v_isShared_6080_ = v_isSharedCheck_6086_;
goto v_resetjp_6078_;
}
v_resetjp_6078_:
{
lean_object* v_exprToStructId_6081_; lean_object* v___x_6082_; lean_object* v___x_6084_; 
v_exprToStructId_6081_ = lean_ctor_get(v_a_6077_, 2);
lean_inc_ref(v_exprToStructId_6081_);
lean_dec(v_a_6077_);
v___x_6082_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_exprToStructId_6081_, v_e_6072_);
lean_dec_ref(v_exprToStructId_6081_);
if (v_isShared_6080_ == 0)
{
lean_ctor_set(v___x_6079_, 0, v___x_6082_);
v___x_6084_ = v___x_6079_;
goto v_reusejp_6083_;
}
else
{
lean_object* v_reuseFailAlloc_6085_; 
v_reuseFailAlloc_6085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6085_, 0, v___x_6082_);
v___x_6084_ = v_reuseFailAlloc_6085_;
goto v_reusejp_6083_;
}
v_reusejp_6083_:
{
return v___x_6084_;
}
}
}
else
{
lean_object* v_a_6087_; lean_object* v___x_6089_; uint8_t v_isShared_6090_; uint8_t v_isSharedCheck_6094_; 
v_a_6087_ = lean_ctor_get(v___x_6076_, 0);
v_isSharedCheck_6094_ = !lean_is_exclusive(v___x_6076_);
if (v_isSharedCheck_6094_ == 0)
{
v___x_6089_ = v___x_6076_;
v_isShared_6090_ = v_isSharedCheck_6094_;
goto v_resetjp_6088_;
}
else
{
lean_inc(v_a_6087_);
lean_dec(v___x_6076_);
v___x_6089_ = lean_box(0);
v_isShared_6090_ = v_isSharedCheck_6094_;
goto v_resetjp_6088_;
}
v_resetjp_6088_:
{
lean_object* v___x_6092_; 
if (v_isShared_6090_ == 0)
{
v___x_6092_ = v___x_6089_;
goto v_reusejp_6091_;
}
else
{
lean_object* v_reuseFailAlloc_6093_; 
v_reuseFailAlloc_6093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6093_, 0, v_a_6087_);
v___x_6092_ = v_reuseFailAlloc_6093_;
goto v_reusejp_6091_;
}
v_reusejp_6091_:
{
return v___x_6092_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg___boxed(lean_object* v_e_6095_, lean_object* v_a_6096_, lean_object* v_a_6097_, lean_object* v_a_6098_){
_start:
{
lean_object* v_res_6099_; 
v_res_6099_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_6095_, v_a_6096_, v_a_6097_);
lean_dec_ref(v_a_6097_);
lean_dec(v_a_6096_);
lean_dec_ref(v_e_6095_);
return v_res_6099_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(lean_object* v_e_6100_, lean_object* v_a_6101_, lean_object* v_a_6102_, lean_object* v_a_6103_, lean_object* v_a_6104_, lean_object* v_a_6105_, lean_object* v_a_6106_, lean_object* v_a_6107_, lean_object* v_a_6108_, lean_object* v_a_6109_, lean_object* v_a_6110_){
_start:
{
lean_object* v___x_6112_; 
v___x_6112_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_6100_, v_a_6101_, v_a_6109_);
return v___x_6112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___boxed(lean_object* v_e_6113_, lean_object* v_a_6114_, lean_object* v_a_6115_, lean_object* v_a_6116_, lean_object* v_a_6117_, lean_object* v_a_6118_, lean_object* v_a_6119_, lean_object* v_a_6120_, lean_object* v_a_6121_, lean_object* v_a_6122_, lean_object* v_a_6123_, lean_object* v_a_6124_){
_start:
{
lean_object* v_res_6125_; 
v_res_6125_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(v_e_6113_, v_a_6114_, v_a_6115_, v_a_6116_, v_a_6117_, v_a_6118_, v_a_6119_, v_a_6120_, v_a_6121_, v_a_6122_, v_a_6123_);
lean_dec(v_a_6123_);
lean_dec_ref(v_a_6122_);
lean_dec(v_a_6121_);
lean_dec_ref(v_a_6120_);
lean_dec(v_a_6119_);
lean_dec_ref(v_a_6118_);
lean_dec(v_a_6117_);
lean_dec_ref(v_a_6116_);
lean_dec(v_a_6115_);
lean_dec(v_a_6114_);
lean_dec_ref(v_e_6113_);
return v_res_6125_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2(void){
_start:
{
lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; 
v___x_6132_ = lean_box(0);
v___x_6133_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1));
v___x_6134_ = l_Lean_mkConst(v___x_6133_, v___x_6132_);
return v___x_6134_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5(void){
_start:
{
lean_object* v___x_6141_; lean_object* v___x_6142_; lean_object* v___x_6143_; 
v___x_6141_ = lean_box(0);
v___x_6142_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4));
v___x_6143_ = l_Lean_mkConst(v___x_6142_, v___x_6141_);
return v___x_6143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(lean_object* v_e_6144_, lean_object* v_e_x27_6145_, lean_object* v_he_x3f_6146_, lean_object* v_a_6147_, lean_object* v_a_6148_, lean_object* v_a_6149_, lean_object* v_a_6150_, lean_object* v_a_6151_, lean_object* v_a_6152_, lean_object* v_a_6153_, lean_object* v_a_6154_, lean_object* v_a_6155_, lean_object* v_a_6156_){
_start:
{
lean_object* v___x_6158_; 
v___x_6158_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_x27_6145_, v_a_6147_, v_a_6155_);
if (lean_ptr_tag(v___x_6158_) == 0)
{
lean_object* v_a_6159_; lean_object* v___x_6161_; uint8_t v_isShared_6162_; uint8_t v_isSharedCheck_6249_; 
v_a_6159_ = lean_ctor_get(v___x_6158_, 0);
v_isSharedCheck_6249_ = !lean_is_exclusive(v___x_6158_);
if (v_isSharedCheck_6249_ == 0)
{
v___x_6161_ = v___x_6158_;
v_isShared_6162_ = v_isSharedCheck_6249_;
goto v_resetjp_6160_;
}
else
{
lean_inc(v_a_6159_);
lean_dec(v___x_6158_);
v___x_6161_ = lean_box(0);
v_isShared_6162_ = v_isSharedCheck_6249_;
goto v_resetjp_6160_;
}
v_resetjp_6160_:
{
if (lean_obj_tag(v_a_6159_) == 1)
{
lean_object* v_val_6163_; lean_object* v___x_6164_; 
lean_del_object(v___x_6161_);
v_val_6163_ = lean_ctor_get(v_a_6159_, 0);
lean_inc(v_val_6163_);
lean_dec_ref_known(v_a_6159_, 1);
v___x_6164_ = l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(v_e_x27_6145_, v_val_6163_, v_a_6147_, v_a_6155_);
if (lean_ptr_tag(v___x_6164_) == 0)
{
lean_object* v_a_6165_; lean_object* v___x_6167_; uint8_t v_isShared_6168_; uint8_t v_isSharedCheck_6236_; 
v_a_6165_ = lean_ctor_get(v___x_6164_, 0);
v_isSharedCheck_6236_ = !lean_is_exclusive(v___x_6164_);
if (v_isSharedCheck_6236_ == 0)
{
v___x_6167_ = v___x_6164_;
v_isShared_6168_ = v_isSharedCheck_6236_;
goto v_resetjp_6166_;
}
else
{
lean_inc(v_a_6165_);
lean_dec(v___x_6164_);
v___x_6167_ = lean_box(0);
v_isShared_6168_ = v_isSharedCheck_6236_;
goto v_resetjp_6166_;
}
v_resetjp_6166_:
{
if (lean_obj_tag(v_a_6165_) == 1)
{
lean_object* v_val_6169_; lean_object* v___x_6170_; 
lean_del_object(v___x_6167_);
v_val_6169_ = lean_ctor_get(v_a_6165_, 0);
lean_inc(v_val_6169_);
lean_dec_ref_known(v_a_6165_, 1);
lean_inc_ref(v_e_6144_);
v___x_6170_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_6144_, v_a_6147_, v_a_6151_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
if (lean_ptr_tag(v___x_6170_) == 0)
{
lean_object* v_a_6171_; uint8_t v___x_6172_; 
v_a_6171_ = lean_ctor_get(v___x_6170_, 0);
lean_inc(v_a_6171_);
lean_dec_ref_known(v___x_6170_, 1);
v___x_6172_ = lean_unbox(v_a_6171_);
lean_dec(v_a_6171_);
if (v___x_6172_ == 0)
{
lean_object* v___x_6173_; 
lean_inc_ref(v_e_6144_);
v___x_6173_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_6144_, v_a_6147_, v_a_6151_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
if (lean_ptr_tag(v___x_6173_) == 0)
{
lean_object* v_a_6174_; lean_object* v___x_6176_; uint8_t v_isShared_6177_; uint8_t v_isSharedCheck_6199_; 
v_a_6174_ = lean_ctor_get(v___x_6173_, 0);
v_isSharedCheck_6199_ = !lean_is_exclusive(v___x_6173_);
if (v_isSharedCheck_6199_ == 0)
{
v___x_6176_ = v___x_6173_;
v_isShared_6177_ = v_isSharedCheck_6199_;
goto v_resetjp_6175_;
}
else
{
lean_inc(v_a_6174_);
lean_dec(v___x_6173_);
v___x_6176_ = lean_box(0);
v_isShared_6177_ = v_isSharedCheck_6199_;
goto v_resetjp_6175_;
}
v_resetjp_6175_:
{
uint8_t v___x_6178_; 
v___x_6178_ = lean_unbox(v_a_6174_);
lean_dec(v_a_6174_);
if (v___x_6178_ == 0)
{
lean_object* v___x_6179_; lean_object* v___x_6181_; 
lean_dec(v_val_6169_);
lean_dec(v_val_6163_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v___x_6179_ = lean_box(0);
if (v_isShared_6177_ == 0)
{
lean_ctor_set(v___x_6176_, 0, v___x_6179_);
v___x_6181_ = v___x_6176_;
goto v_reusejp_6180_;
}
else
{
lean_object* v_reuseFailAlloc_6182_; 
v_reuseFailAlloc_6182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6182_, 0, v___x_6179_);
v___x_6181_ = v_reuseFailAlloc_6182_;
goto v_reusejp_6180_;
}
v_reusejp_6180_:
{
return v___x_6181_;
}
}
else
{
lean_object* v___x_6183_; 
lean_del_object(v___x_6176_);
lean_inc_ref(v_e_6144_);
v___x_6183_ = l_Lean_Meta_Grind_mkEqFalseProof(v_e_6144_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_, v_a_6151_, v_a_6152_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
if (lean_ptr_tag(v___x_6183_) == 0)
{
if (lean_obj_tag(v_he_x3f_6146_) == 1)
{
lean_object* v_a_6184_; lean_object* v_val_6185_; lean_object* v___x_6186_; lean_object* v___x_6187_; lean_object* v___x_6188_; 
v_a_6184_ = lean_ctor_get(v___x_6183_, 0);
lean_inc(v_a_6184_);
lean_dec_ref_known(v___x_6183_, 1);
v_val_6185_ = lean_ctor_get(v_he_x3f_6146_, 0);
lean_inc(v_val_6185_);
lean_dec_ref_known(v_he_x3f_6146_, 1);
v___x_6186_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2);
lean_inc_ref(v_e_x27_6145_);
v___x_6187_ = l_Lean_mkApp4(v___x_6186_, v_e_6144_, v_e_x27_6145_, v_val_6185_, v_a_6184_);
v___x_6188_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_6169_, v_e_x27_6145_, v___x_6187_, v_val_6163_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_, v_a_6151_, v_a_6152_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
lean_dec(v_val_6163_);
return v___x_6188_;
}
else
{
lean_object* v_a_6189_; lean_object* v___x_6190_; 
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_6144_);
v_a_6189_ = lean_ctor_get(v___x_6183_, 0);
lean_inc(v_a_6189_);
lean_dec_ref_known(v___x_6183_, 1);
v___x_6190_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_6169_, v_e_x27_6145_, v_a_6189_, v_val_6163_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_, v_a_6151_, v_a_6152_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
lean_dec(v_val_6163_);
return v___x_6190_;
}
}
else
{
lean_object* v_a_6191_; lean_object* v___x_6193_; uint8_t v_isShared_6194_; uint8_t v_isSharedCheck_6198_; 
lean_dec(v_val_6169_);
lean_dec(v_val_6163_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v_a_6191_ = lean_ctor_get(v___x_6183_, 0);
v_isSharedCheck_6198_ = !lean_is_exclusive(v___x_6183_);
if (v_isSharedCheck_6198_ == 0)
{
v___x_6193_ = v___x_6183_;
v_isShared_6194_ = v_isSharedCheck_6198_;
goto v_resetjp_6192_;
}
else
{
lean_inc(v_a_6191_);
lean_dec(v___x_6183_);
v___x_6193_ = lean_box(0);
v_isShared_6194_ = v_isSharedCheck_6198_;
goto v_resetjp_6192_;
}
v_resetjp_6192_:
{
lean_object* v___x_6196_; 
if (v_isShared_6194_ == 0)
{
v___x_6196_ = v___x_6193_;
goto v_reusejp_6195_;
}
else
{
lean_object* v_reuseFailAlloc_6197_; 
v_reuseFailAlloc_6197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6197_, 0, v_a_6191_);
v___x_6196_ = v_reuseFailAlloc_6197_;
goto v_reusejp_6195_;
}
v_reusejp_6195_:
{
return v___x_6196_;
}
}
}
}
}
}
else
{
lean_object* v_a_6200_; lean_object* v___x_6202_; uint8_t v_isShared_6203_; uint8_t v_isSharedCheck_6207_; 
lean_dec(v_val_6169_);
lean_dec(v_val_6163_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v_a_6200_ = lean_ctor_get(v___x_6173_, 0);
v_isSharedCheck_6207_ = !lean_is_exclusive(v___x_6173_);
if (v_isSharedCheck_6207_ == 0)
{
v___x_6202_ = v___x_6173_;
v_isShared_6203_ = v_isSharedCheck_6207_;
goto v_resetjp_6201_;
}
else
{
lean_inc(v_a_6200_);
lean_dec(v___x_6173_);
v___x_6202_ = lean_box(0);
v_isShared_6203_ = v_isSharedCheck_6207_;
goto v_resetjp_6201_;
}
v_resetjp_6201_:
{
lean_object* v___x_6205_; 
if (v_isShared_6203_ == 0)
{
v___x_6205_ = v___x_6202_;
goto v_reusejp_6204_;
}
else
{
lean_object* v_reuseFailAlloc_6206_; 
v_reuseFailAlloc_6206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6206_, 0, v_a_6200_);
v___x_6205_ = v_reuseFailAlloc_6206_;
goto v_reusejp_6204_;
}
v_reusejp_6204_:
{
return v___x_6205_;
}
}
}
}
else
{
lean_object* v___x_6208_; 
lean_inc_ref(v_e_6144_);
v___x_6208_ = l_Lean_Meta_Grind_mkEqTrueProof(v_e_6144_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_, v_a_6151_, v_a_6152_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
if (lean_ptr_tag(v___x_6208_) == 0)
{
if (lean_obj_tag(v_he_x3f_6146_) == 1)
{
lean_object* v_a_6209_; lean_object* v_val_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; 
v_a_6209_ = lean_ctor_get(v___x_6208_, 0);
lean_inc(v_a_6209_);
lean_dec_ref_known(v___x_6208_, 1);
v_val_6210_ = lean_ctor_get(v_he_x3f_6146_, 0);
lean_inc(v_val_6210_);
lean_dec_ref_known(v_he_x3f_6146_, 1);
v___x_6211_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5);
lean_inc_ref(v_e_x27_6145_);
v___x_6212_ = l_Lean_mkApp4(v___x_6211_, v_e_6144_, v_e_x27_6145_, v_val_6210_, v_a_6209_);
v___x_6213_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_6169_, v_e_x27_6145_, v___x_6212_, v_val_6163_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_, v_a_6151_, v_a_6152_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
lean_dec(v_val_6163_);
return v___x_6213_;
}
else
{
lean_object* v_a_6214_; lean_object* v___x_6215_; 
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_6144_);
v_a_6214_ = lean_ctor_get(v___x_6208_, 0);
lean_inc(v_a_6214_);
lean_dec_ref_known(v___x_6208_, 1);
v___x_6215_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_6169_, v_e_x27_6145_, v_a_6214_, v_val_6163_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_, v_a_6151_, v_a_6152_, v_a_6153_, v_a_6154_, v_a_6155_, v_a_6156_);
lean_dec(v_val_6163_);
return v___x_6215_;
}
}
else
{
lean_object* v_a_6216_; lean_object* v___x_6218_; uint8_t v_isShared_6219_; uint8_t v_isSharedCheck_6223_; 
lean_dec(v_val_6169_);
lean_dec(v_val_6163_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v_a_6216_ = lean_ctor_get(v___x_6208_, 0);
v_isSharedCheck_6223_ = !lean_is_exclusive(v___x_6208_);
if (v_isSharedCheck_6223_ == 0)
{
v___x_6218_ = v___x_6208_;
v_isShared_6219_ = v_isSharedCheck_6223_;
goto v_resetjp_6217_;
}
else
{
lean_inc(v_a_6216_);
lean_dec(v___x_6208_);
v___x_6218_ = lean_box(0);
v_isShared_6219_ = v_isSharedCheck_6223_;
goto v_resetjp_6217_;
}
v_resetjp_6217_:
{
lean_object* v___x_6221_; 
if (v_isShared_6219_ == 0)
{
v___x_6221_ = v___x_6218_;
goto v_reusejp_6220_;
}
else
{
lean_object* v_reuseFailAlloc_6222_; 
v_reuseFailAlloc_6222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6222_, 0, v_a_6216_);
v___x_6221_ = v_reuseFailAlloc_6222_;
goto v_reusejp_6220_;
}
v_reusejp_6220_:
{
return v___x_6221_;
}
}
}
}
}
else
{
lean_object* v_a_6224_; lean_object* v___x_6226_; uint8_t v_isShared_6227_; uint8_t v_isSharedCheck_6231_; 
lean_dec(v_val_6169_);
lean_dec(v_val_6163_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v_a_6224_ = lean_ctor_get(v___x_6170_, 0);
v_isSharedCheck_6231_ = !lean_is_exclusive(v___x_6170_);
if (v_isSharedCheck_6231_ == 0)
{
v___x_6226_ = v___x_6170_;
v_isShared_6227_ = v_isSharedCheck_6231_;
goto v_resetjp_6225_;
}
else
{
lean_inc(v_a_6224_);
lean_dec(v___x_6170_);
v___x_6226_ = lean_box(0);
v_isShared_6227_ = v_isSharedCheck_6231_;
goto v_resetjp_6225_;
}
v_resetjp_6225_:
{
lean_object* v___x_6229_; 
if (v_isShared_6227_ == 0)
{
v___x_6229_ = v___x_6226_;
goto v_reusejp_6228_;
}
else
{
lean_object* v_reuseFailAlloc_6230_; 
v_reuseFailAlloc_6230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6230_, 0, v_a_6224_);
v___x_6229_ = v_reuseFailAlloc_6230_;
goto v_reusejp_6228_;
}
v_reusejp_6228_:
{
return v___x_6229_;
}
}
}
}
else
{
lean_object* v___x_6232_; lean_object* v___x_6234_; 
lean_dec(v_a_6165_);
lean_dec(v_val_6163_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v___x_6232_ = lean_box(0);
if (v_isShared_6168_ == 0)
{
lean_ctor_set(v___x_6167_, 0, v___x_6232_);
v___x_6234_ = v___x_6167_;
goto v_reusejp_6233_;
}
else
{
lean_object* v_reuseFailAlloc_6235_; 
v_reuseFailAlloc_6235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6235_, 0, v___x_6232_);
v___x_6234_ = v_reuseFailAlloc_6235_;
goto v_reusejp_6233_;
}
v_reusejp_6233_:
{
return v___x_6234_;
}
}
}
}
else
{
lean_object* v_a_6237_; lean_object* v___x_6239_; uint8_t v_isShared_6240_; uint8_t v_isSharedCheck_6244_; 
lean_dec(v_val_6163_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v_a_6237_ = lean_ctor_get(v___x_6164_, 0);
v_isSharedCheck_6244_ = !lean_is_exclusive(v___x_6164_);
if (v_isSharedCheck_6244_ == 0)
{
v___x_6239_ = v___x_6164_;
v_isShared_6240_ = v_isSharedCheck_6244_;
goto v_resetjp_6238_;
}
else
{
lean_inc(v_a_6237_);
lean_dec(v___x_6164_);
v___x_6239_ = lean_box(0);
v_isShared_6240_ = v_isSharedCheck_6244_;
goto v_resetjp_6238_;
}
v_resetjp_6238_:
{
lean_object* v___x_6242_; 
if (v_isShared_6240_ == 0)
{
v___x_6242_ = v___x_6239_;
goto v_reusejp_6241_;
}
else
{
lean_object* v_reuseFailAlloc_6243_; 
v_reuseFailAlloc_6243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6243_, 0, v_a_6237_);
v___x_6242_ = v_reuseFailAlloc_6243_;
goto v_reusejp_6241_;
}
v_reusejp_6241_:
{
return v___x_6242_;
}
}
}
}
else
{
lean_object* v___x_6245_; lean_object* v___x_6247_; 
lean_dec(v_a_6159_);
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v___x_6245_ = lean_box(0);
if (v_isShared_6162_ == 0)
{
lean_ctor_set(v___x_6161_, 0, v___x_6245_);
v___x_6247_ = v___x_6161_;
goto v_reusejp_6246_;
}
else
{
lean_object* v_reuseFailAlloc_6248_; 
v_reuseFailAlloc_6248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6248_, 0, v___x_6245_);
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
lean_object* v_a_6250_; lean_object* v___x_6252_; uint8_t v_isShared_6253_; uint8_t v_isSharedCheck_6257_; 
lean_dec(v_he_x3f_6146_);
lean_dec_ref(v_e_x27_6145_);
lean_dec_ref(v_e_6144_);
v_a_6250_ = lean_ctor_get(v___x_6158_, 0);
v_isSharedCheck_6257_ = !lean_is_exclusive(v___x_6158_);
if (v_isSharedCheck_6257_ == 0)
{
v___x_6252_ = v___x_6158_;
v_isShared_6253_ = v_isSharedCheck_6257_;
goto v_resetjp_6251_;
}
else
{
lean_inc(v_a_6250_);
lean_dec(v___x_6158_);
v___x_6252_ = lean_box(0);
v_isShared_6253_ = v_isSharedCheck_6257_;
goto v_resetjp_6251_;
}
v_resetjp_6251_:
{
lean_object* v___x_6255_; 
if (v_isShared_6253_ == 0)
{
v___x_6255_ = v___x_6252_;
goto v_reusejp_6254_;
}
else
{
lean_object* v_reuseFailAlloc_6256_; 
v_reuseFailAlloc_6256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6256_, 0, v_a_6250_);
v___x_6255_ = v_reuseFailAlloc_6256_;
goto v_reusejp_6254_;
}
v_reusejp_6254_:
{
return v___x_6255_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___boxed(lean_object* v_e_6258_, lean_object* v_e_x27_6259_, lean_object* v_he_x3f_6260_, lean_object* v_a_6261_, lean_object* v_a_6262_, lean_object* v_a_6263_, lean_object* v_a_6264_, lean_object* v_a_6265_, lean_object* v_a_6266_, lean_object* v_a_6267_, lean_object* v_a_6268_, lean_object* v_a_6269_, lean_object* v_a_6270_, lean_object* v_a_6271_){
_start:
{
lean_object* v_res_6272_; 
v_res_6272_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6258_, v_e_x27_6259_, v_he_x3f_6260_, v_a_6261_, v_a_6262_, v_a_6263_, v_a_6264_, v_a_6265_, v_a_6266_, v_a_6267_, v_a_6268_, v_a_6269_, v_a_6270_);
lean_dec(v_a_6270_);
lean_dec_ref(v_a_6269_);
lean_dec(v_a_6268_);
lean_dec_ref(v_a_6267_);
lean_dec(v_a_6266_);
lean_dec_ref(v_a_6265_);
lean_dec(v_a_6264_);
lean_dec_ref(v_a_6263_);
lean_dec(v_a_6262_);
lean_dec(v_a_6261_);
return v_res_6272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(lean_object* v_e_6273_, lean_object* v_a_6274_, lean_object* v_a_6275_, lean_object* v_a_6276_, lean_object* v_a_6277_, lean_object* v_a_6278_, lean_object* v_a_6279_, lean_object* v_a_6280_, lean_object* v_a_6281_, lean_object* v_a_6282_, lean_object* v_a_6283_){
_start:
{
lean_object* v___x_6285_; 
v___x_6285_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6274_, v_a_6282_);
if (lean_ptr_tag(v___x_6285_) == 0)
{
lean_object* v_a_6286_; lean_object* v_termMap_6287_; lean_object* v___x_6288_; 
v_a_6286_ = lean_ctor_get(v___x_6285_, 0);
lean_inc(v_a_6286_);
lean_dec_ref_known(v___x_6285_, 1);
v_termMap_6287_ = lean_ctor_get(v_a_6286_, 3);
lean_inc_ref(v_termMap_6287_);
lean_dec(v_a_6286_);
v___x_6288_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_6287_, v_e_6273_);
lean_dec_ref(v_termMap_6287_);
if (lean_obj_tag(v___x_6288_) == 1)
{
lean_object* v_val_6289_; lean_object* v___x_6291_; uint8_t v_isShared_6292_; uint8_t v_isSharedCheck_6299_; 
v_val_6289_ = lean_ctor_get(v___x_6288_, 0);
v_isSharedCheck_6299_ = !lean_is_exclusive(v___x_6288_);
if (v_isSharedCheck_6299_ == 0)
{
v___x_6291_ = v___x_6288_;
v_isShared_6292_ = v_isSharedCheck_6299_;
goto v_resetjp_6290_;
}
else
{
lean_inc(v_val_6289_);
lean_dec(v___x_6288_);
v___x_6291_ = lean_box(0);
v_isShared_6292_ = v_isSharedCheck_6299_;
goto v_resetjp_6290_;
}
v_resetjp_6290_:
{
lean_object* v_e_6293_; lean_object* v_h_6294_; lean_object* v___x_6296_; 
v_e_6293_ = lean_ctor_get(v_val_6289_, 0);
lean_inc_ref(v_e_6293_);
v_h_6294_ = lean_ctor_get(v_val_6289_, 1);
lean_inc_ref(v_h_6294_);
lean_dec(v_val_6289_);
if (v_isShared_6292_ == 0)
{
lean_ctor_set(v___x_6291_, 0, v_h_6294_);
v___x_6296_ = v___x_6291_;
goto v_reusejp_6295_;
}
else
{
lean_object* v_reuseFailAlloc_6298_; 
v_reuseFailAlloc_6298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6298_, 0, v_h_6294_);
v___x_6296_ = v_reuseFailAlloc_6298_;
goto v_reusejp_6295_;
}
v_reusejp_6295_:
{
lean_object* v___x_6297_; 
v___x_6297_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6273_, v_e_6293_, v___x_6296_, v_a_6274_, v_a_6275_, v_a_6276_, v_a_6277_, v_a_6278_, v_a_6279_, v_a_6280_, v_a_6281_, v_a_6282_, v_a_6283_);
return v___x_6297_;
}
}
}
else
{
lean_object* v___x_6300_; lean_object* v___x_6301_; 
lean_dec(v___x_6288_);
v___x_6300_ = lean_box(0);
lean_inc_ref(v_e_6273_);
v___x_6301_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6273_, v_e_6273_, v___x_6300_, v_a_6274_, v_a_6275_, v_a_6276_, v_a_6277_, v_a_6278_, v_a_6279_, v_a_6280_, v_a_6281_, v_a_6282_, v_a_6283_);
return v___x_6301_;
}
}
else
{
lean_object* v_a_6302_; lean_object* v___x_6304_; uint8_t v_isShared_6305_; uint8_t v_isSharedCheck_6309_; 
lean_dec_ref(v_e_6273_);
v_a_6302_ = lean_ctor_get(v___x_6285_, 0);
v_isSharedCheck_6309_ = !lean_is_exclusive(v___x_6285_);
if (v_isSharedCheck_6309_ == 0)
{
v___x_6304_ = v___x_6285_;
v_isShared_6305_ = v_isSharedCheck_6309_;
goto v_resetjp_6303_;
}
else
{
lean_inc(v_a_6302_);
lean_dec(v___x_6285_);
v___x_6304_ = lean_box(0);
v_isShared_6305_ = v_isSharedCheck_6309_;
goto v_resetjp_6303_;
}
v_resetjp_6303_:
{
lean_object* v___x_6307_; 
if (v_isShared_6305_ == 0)
{
v___x_6307_ = v___x_6304_;
goto v_reusejp_6306_;
}
else
{
lean_object* v_reuseFailAlloc_6308_; 
v_reuseFailAlloc_6308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6308_, 0, v_a_6302_);
v___x_6307_ = v_reuseFailAlloc_6308_;
goto v_reusejp_6306_;
}
v_reusejp_6306_:
{
return v___x_6307_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq___boxed(lean_object* v_e_6310_, lean_object* v_a_6311_, lean_object* v_a_6312_, lean_object* v_a_6313_, lean_object* v_a_6314_, lean_object* v_a_6315_, lean_object* v_a_6316_, lean_object* v_a_6317_, lean_object* v_a_6318_, lean_object* v_a_6319_, lean_object* v_a_6320_, lean_object* v_a_6321_){
_start:
{
lean_object* v_res_6322_; 
v_res_6322_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6310_, v_a_6311_, v_a_6312_, v_a_6313_, v_a_6314_, v_a_6315_, v_a_6316_, v_a_6317_, v_a_6318_, v_a_6319_, v_a_6320_);
lean_dec(v_a_6320_);
lean_dec_ref(v_a_6319_);
lean_dec(v_a_6318_);
lean_dec_ref(v_a_6317_);
lean_dec(v_a_6316_);
lean_dec_ref(v_a_6315_);
lean_dec(v_a_6314_);
lean_dec_ref(v_a_6313_);
lean_dec(v_a_6312_);
lean_dec(v_a_6311_);
return v_res_6322_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(lean_object* v_e_6323_, lean_object* v_a_6324_, lean_object* v_a_6325_, lean_object* v_a_6326_, lean_object* v_a_6327_, lean_object* v_a_6328_, lean_object* v_a_6329_, lean_object* v_a_6330_, lean_object* v_a_6331_, lean_object* v_a_6332_, lean_object* v_a_6333_){
_start:
{
lean_object* v___x_6335_; 
v___x_6335_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6323_, v_a_6324_, v_a_6325_, v_a_6326_, v_a_6327_, v_a_6328_, v_a_6329_, v_a_6330_, v_a_6331_, v_a_6332_, v_a_6333_);
return v___x_6335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___boxed(lean_object* v_e_6336_, lean_object* v_a_6337_, lean_object* v_a_6338_, lean_object* v_a_6339_, lean_object* v_a_6340_, lean_object* v_a_6341_, lean_object* v_a_6342_, lean_object* v_a_6343_, lean_object* v_a_6344_, lean_object* v_a_6345_, lean_object* v_a_6346_, lean_object* v_a_6347_){
_start:
{
lean_object* v_res_6348_; 
v_res_6348_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(v_e_6336_, v_a_6337_, v_a_6338_, v_a_6339_, v_a_6340_, v_a_6341_, v_a_6342_, v_a_6343_, v_a_6344_, v_a_6345_, v_a_6346_);
lean_dec(v_a_6346_);
lean_dec_ref(v_a_6345_);
lean_dec(v_a_6344_);
lean_dec_ref(v_a_6343_);
lean_dec(v_a_6342_);
lean_dec_ref(v_a_6341_);
lean_dec(v_a_6340_);
lean_dec_ref(v_a_6339_);
lean_dec(v_a_6338_);
lean_dec(v_a_6337_);
return v_res_6348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_6356_; lean_object* v___x_6357_; lean_object* v___x_6358_; 
v___f_6356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6357_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6358_ = l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_6357_, v___f_6356_);
return v___x_6358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9____boxed(lean_object* v_a_6359_){
_start:
{
lean_object* v_res_6360_; 
v_res_6360_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_();
return v_res_6360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(lean_object* v_e_6361_, lean_object* v_a_6362_, lean_object* v_a_6363_, lean_object* v_a_6364_, lean_object* v_a_6365_, lean_object* v_a_6366_, lean_object* v_a_6367_, lean_object* v_a_6368_, lean_object* v_a_6369_, lean_object* v_a_6370_, lean_object* v_a_6371_){
_start:
{
lean_object* v___x_6373_; 
v___x_6373_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6361_, v_a_6362_, v_a_6363_, v_a_6364_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_, v_a_6371_);
return v___x_6373_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___boxed(lean_object* v_e_6374_, lean_object* v_a_6375_, lean_object* v_a_6376_, lean_object* v_a_6377_, lean_object* v_a_6378_, lean_object* v_a_6379_, lean_object* v_a_6380_, lean_object* v_a_6381_, lean_object* v_a_6382_, lean_object* v_a_6383_, lean_object* v_a_6384_, lean_object* v_a_6385_){
_start:
{
lean_object* v_res_6386_; 
v_res_6386_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(v_e_6374_, v_a_6375_, v_a_6376_, v_a_6377_, v_a_6378_, v_a_6379_, v_a_6380_, v_a_6381_, v_a_6382_, v_a_6383_, v_a_6384_);
lean_dec(v_a_6384_);
lean_dec_ref(v_a_6383_);
lean_dec(v_a_6382_);
lean_dec_ref(v_a_6381_);
lean_dec(v_a_6380_);
lean_dec_ref(v_a_6379_);
lean_dec(v_a_6378_);
lean_dec_ref(v_a_6377_);
lean_dec(v_a_6376_);
lean_dec(v_a_6375_);
return v_res_6386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_6393_; lean_object* v___x_6394_; lean_object* v___x_6395_; 
v___f_6393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6394_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_));
v___x_6395_ = l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_6394_, v___f_6393_);
return v___x_6395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9____boxed(lean_object* v_a_6396_){
_start:
{
lean_object* v_res_6397_; 
v_res_6397_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_();
return v_res_6397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(lean_object* v_e_6398_, lean_object* v_a_6399_, lean_object* v_a_6400_){
_start:
{
lean_object* v___x_6402_; 
v___x_6402_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6399_, v_a_6400_);
if (lean_ptr_tag(v___x_6402_) == 0)
{
lean_object* v_a_6403_; lean_object* v___x_6405_; uint8_t v_isShared_6406_; uint8_t v_isSharedCheck_6412_; 
v_a_6403_ = lean_ctor_get(v___x_6402_, 0);
v_isSharedCheck_6412_ = !lean_is_exclusive(v___x_6402_);
if (v_isSharedCheck_6412_ == 0)
{
v___x_6405_ = v___x_6402_;
v_isShared_6406_ = v_isSharedCheck_6412_;
goto v_resetjp_6404_;
}
else
{
lean_inc(v_a_6403_);
lean_dec(v___x_6402_);
v___x_6405_ = lean_box(0);
v_isShared_6406_ = v_isSharedCheck_6412_;
goto v_resetjp_6404_;
}
v_resetjp_6404_:
{
lean_object* v_termMap_6407_; lean_object* v___x_6408_; lean_object* v___x_6410_; 
v_termMap_6407_ = lean_ctor_get(v_a_6403_, 3);
lean_inc_ref(v_termMap_6407_);
lean_dec(v_a_6403_);
v___x_6408_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_6407_, v_e_6398_);
lean_dec_ref(v_termMap_6407_);
if (v_isShared_6406_ == 0)
{
lean_ctor_set(v___x_6405_, 0, v___x_6408_);
v___x_6410_ = v___x_6405_;
goto v_reusejp_6409_;
}
else
{
lean_object* v_reuseFailAlloc_6411_; 
v_reuseFailAlloc_6411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6411_, 0, v___x_6408_);
v___x_6410_ = v_reuseFailAlloc_6411_;
goto v_reusejp_6409_;
}
v_reusejp_6409_:
{
return v___x_6410_;
}
}
}
else
{
lean_object* v_a_6413_; lean_object* v___x_6415_; uint8_t v_isShared_6416_; uint8_t v_isSharedCheck_6420_; 
v_a_6413_ = lean_ctor_get(v___x_6402_, 0);
v_isSharedCheck_6420_ = !lean_is_exclusive(v___x_6402_);
if (v_isSharedCheck_6420_ == 0)
{
v___x_6415_ = v___x_6402_;
v_isShared_6416_ = v_isSharedCheck_6420_;
goto v_resetjp_6414_;
}
else
{
lean_inc(v_a_6413_);
lean_dec(v___x_6402_);
v___x_6415_ = lean_box(0);
v_isShared_6416_ = v_isSharedCheck_6420_;
goto v_resetjp_6414_;
}
v_resetjp_6414_:
{
lean_object* v___x_6418_; 
if (v_isShared_6416_ == 0)
{
v___x_6418_ = v___x_6415_;
goto v_reusejp_6417_;
}
else
{
lean_object* v_reuseFailAlloc_6419_; 
v_reuseFailAlloc_6419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6419_, 0, v_a_6413_);
v___x_6418_ = v_reuseFailAlloc_6419_;
goto v_reusejp_6417_;
}
v_reusejp_6417_:
{
return v___x_6418_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg___boxed(lean_object* v_e_6421_, lean_object* v_a_6422_, lean_object* v_a_6423_, lean_object* v_a_6424_){
_start:
{
lean_object* v_res_6425_; 
v_res_6425_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_6421_, v_a_6422_, v_a_6423_);
lean_dec_ref(v_a_6423_);
lean_dec(v_a_6422_);
lean_dec_ref(v_e_6421_);
return v_res_6425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(lean_object* v_e_6426_, lean_object* v_a_6427_, lean_object* v_a_6428_, lean_object* v_a_6429_, lean_object* v_a_6430_, lean_object* v_a_6431_, lean_object* v_a_6432_, lean_object* v_a_6433_, lean_object* v_a_6434_, lean_object* v_a_6435_, lean_object* v_a_6436_){
_start:
{
lean_object* v___x_6438_; 
v___x_6438_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_6426_, v_a_6427_, v_a_6435_);
return v___x_6438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___boxed(lean_object* v_e_6439_, lean_object* v_a_6440_, lean_object* v_a_6441_, lean_object* v_a_6442_, lean_object* v_a_6443_, lean_object* v_a_6444_, lean_object* v_a_6445_, lean_object* v_a_6446_, lean_object* v_a_6447_, lean_object* v_a_6448_, lean_object* v_a_6449_, lean_object* v_a_6450_){
_start:
{
lean_object* v_res_6451_; 
v_res_6451_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(v_e_6439_, v_a_6440_, v_a_6441_, v_a_6442_, v_a_6443_, v_a_6444_, v_a_6445_, v_a_6446_, v_a_6447_, v_a_6448_, v_a_6449_);
lean_dec(v_a_6449_);
lean_dec_ref(v_a_6448_);
lean_dec(v_a_6447_);
lean_dec_ref(v_a_6446_);
lean_dec(v_a_6445_);
lean_dec_ref(v_a_6444_);
lean_dec(v_a_6443_);
lean_dec_ref(v_a_6442_);
lean_dec(v_a_6441_);
lean_dec(v_a_6440_);
lean_dec_ref(v_e_6439_);
return v_res_6451_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8(void){
_start:
{
uint8_t v___x_6476_; lean_object* v___x_6477_; lean_object* v___x_6478_; 
v___x_6476_ = 0;
v___x_6477_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_6478_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6478_, 0, v___x_6477_);
lean_ctor_set_uint8(v___x_6478_, sizeof(void*)*1, v___x_6476_);
return v___x_6478_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10(void){
_start:
{
lean_object* v___x_6480_; lean_object* v___x_6481_; 
v___x_6480_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__9));
v___x_6481_ = l_Lean_stringToMessageData(v___x_6480_);
return v___x_6481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(lean_object* v_a_6482_, lean_object* v_b_6483_, lean_object* v_h_6484_, lean_object* v_a_6485_, lean_object* v_a_6486_, lean_object* v_a_6487_, lean_object* v_a_6488_, lean_object* v_a_6489_, lean_object* v_a_6490_, lean_object* v_a_6491_, lean_object* v_a_6492_, lean_object* v_a_6493_, lean_object* v_a_6494_){
_start:
{
lean_object* v___y_6497_; lean_object* v___y_6498_; lean_object* v___y_6499_; lean_object* v___y_6500_; lean_object* v___y_6501_; lean_object* v___y_6502_; lean_object* v___y_6503_; lean_object* v___y_6504_; lean_object* v___y_6505_; lean_object* v___y_6506_; lean_object* v___y_6507_; lean_object* v___x_6595_; 
v___x_6595_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_a_6482_, v_a_6485_, v_a_6493_);
if (lean_ptr_tag(v___x_6595_) == 0)
{
lean_object* v_a_6596_; lean_object* v___x_6598_; uint8_t v_isShared_6599_; uint8_t v_isSharedCheck_6642_; 
v_a_6596_ = lean_ctor_get(v___x_6595_, 0);
v_isSharedCheck_6642_ = !lean_is_exclusive(v___x_6595_);
if (v_isSharedCheck_6642_ == 0)
{
v___x_6598_ = v___x_6595_;
v_isShared_6599_ = v_isSharedCheck_6642_;
goto v_resetjp_6597_;
}
else
{
lean_inc(v_a_6596_);
lean_dec(v___x_6595_);
v___x_6598_ = lean_box(0);
v_isShared_6599_ = v_isSharedCheck_6642_;
goto v_resetjp_6597_;
}
v_resetjp_6597_:
{
if (lean_obj_tag(v_a_6596_) == 1)
{
lean_object* v_val_6600_; lean_object* v___x_6601_; 
lean_del_object(v___x_6598_);
v_val_6600_ = lean_ctor_get(v_a_6596_, 0);
lean_inc(v_val_6600_);
lean_dec_ref_known(v_a_6596_, 1);
v___x_6601_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_b_6483_, v_a_6485_, v_a_6493_);
if (lean_ptr_tag(v___x_6601_) == 0)
{
lean_object* v_a_6602_; lean_object* v___x_6604_; uint8_t v_isShared_6605_; uint8_t v_isSharedCheck_6629_; 
v_a_6602_ = lean_ctor_get(v___x_6601_, 0);
v_isSharedCheck_6629_ = !lean_is_exclusive(v___x_6601_);
if (v_isSharedCheck_6629_ == 0)
{
v___x_6604_ = v___x_6601_;
v_isShared_6605_ = v_isSharedCheck_6629_;
goto v_resetjp_6603_;
}
else
{
lean_inc(v_a_6602_);
lean_dec(v___x_6601_);
v___x_6604_ = lean_box(0);
v_isShared_6605_ = v_isSharedCheck_6629_;
goto v_resetjp_6603_;
}
v_resetjp_6603_:
{
if (lean_obj_tag(v_a_6602_) == 1)
{
lean_object* v_val_6606_; uint8_t v___x_6607_; 
v_val_6606_ = lean_ctor_get(v_a_6602_, 0);
lean_inc(v_val_6606_);
lean_dec_ref_known(v_a_6602_, 1);
v___x_6607_ = lean_nat_dec_eq(v_val_6600_, v_val_6606_);
lean_dec(v_val_6606_);
if (v___x_6607_ == 0)
{
lean_object* v___x_6608_; lean_object* v___x_6610_; 
lean_dec(v_val_6600_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v___x_6608_ = lean_box(0);
if (v_isShared_6605_ == 0)
{
lean_ctor_set(v___x_6604_, 0, v___x_6608_);
v___x_6610_ = v___x_6604_;
goto v_reusejp_6609_;
}
else
{
lean_object* v_reuseFailAlloc_6611_; 
v_reuseFailAlloc_6611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6611_, 0, v___x_6608_);
v___x_6610_ = v_reuseFailAlloc_6611_;
goto v_reusejp_6609_;
}
v_reusejp_6609_:
{
return v___x_6610_;
}
}
else
{
lean_object* v_toCold_6612_; lean_object* v_options_6613_; uint8_t v_hasTrace_6614_; 
lean_del_object(v___x_6604_);
v_toCold_6612_ = lean_ctor_get(v_a_6493_, 0);
v_options_6613_ = lean_ctor_get(v_toCold_6612_, 2);
v_hasTrace_6614_ = lean_ctor_get_uint8(v_options_6613_, sizeof(void*)*1);
if (v_hasTrace_6614_ == 0)
{
v___y_6497_ = v_val_6600_;
v___y_6498_ = v_a_6485_;
v___y_6499_ = v_a_6486_;
v___y_6500_ = v_a_6487_;
v___y_6501_ = v_a_6488_;
v___y_6502_ = v_a_6489_;
v___y_6503_ = v_a_6490_;
v___y_6504_ = v_a_6491_;
v___y_6505_ = v_a_6492_;
v___y_6506_ = v_a_6493_;
v___y_6507_ = v_a_6494_;
goto v___jp_6496_;
}
else
{
lean_object* v_inheritedTraceOptions_6615_; lean_object* v___x_6616_; lean_object* v___x_6617_; uint8_t v___x_6618_; 
v_inheritedTraceOptions_6615_ = lean_ctor_get(v_toCold_6612_, 11);
v___x_6616_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_6617_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_6618_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6615_, v_options_6613_, v___x_6617_);
if (v___x_6618_ == 0)
{
v___y_6497_ = v_val_6600_;
v___y_6498_ = v_a_6485_;
v___y_6499_ = v_a_6486_;
v___y_6500_ = v_a_6487_;
v___y_6501_ = v_a_6488_;
v___y_6502_ = v_a_6489_;
v___y_6503_ = v_a_6490_;
v___y_6504_ = v_a_6491_;
v___y_6505_ = v_a_6492_;
v___y_6506_ = v_a_6493_;
v___y_6507_ = v_a_6494_;
goto v___jp_6496_;
}
else
{
lean_object* v___x_6619_; lean_object* v___x_6620_; lean_object* v___x_6621_; lean_object* v___x_6622_; lean_object* v___x_6623_; lean_object* v___x_6624_; 
lean_inc_ref(v_a_6482_);
v___x_6619_ = l_Lean_MessageData_ofExpr(v_a_6482_);
v___x_6620_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10);
v___x_6621_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6621_, 0, v___x_6619_);
lean_ctor_set(v___x_6621_, 1, v___x_6620_);
lean_inc_ref(v_b_6483_);
v___x_6622_ = l_Lean_MessageData_ofExpr(v_b_6483_);
v___x_6623_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6623_, 0, v___x_6621_);
lean_ctor_set(v___x_6623_, 1, v___x_6622_);
v___x_6624_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_6616_, v___x_6623_, v_a_6491_, v_a_6492_, v_a_6493_, v_a_6494_);
if (lean_ptr_tag(v___x_6624_) == 0)
{
lean_dec_ref_known(v___x_6624_, 1);
v___y_6497_ = v_val_6600_;
v___y_6498_ = v_a_6485_;
v___y_6499_ = v_a_6486_;
v___y_6500_ = v_a_6487_;
v___y_6501_ = v_a_6488_;
v___y_6502_ = v_a_6489_;
v___y_6503_ = v_a_6490_;
v___y_6504_ = v_a_6491_;
v___y_6505_ = v_a_6492_;
v___y_6506_ = v_a_6493_;
v___y_6507_ = v_a_6494_;
goto v___jp_6496_;
}
else
{
lean_dec(v_val_6600_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
return v___x_6624_;
}
}
}
}
}
else
{
lean_object* v___x_6625_; lean_object* v___x_6627_; 
lean_dec(v_a_6602_);
lean_dec(v_val_6600_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v___x_6625_ = lean_box(0);
if (v_isShared_6605_ == 0)
{
lean_ctor_set(v___x_6604_, 0, v___x_6625_);
v___x_6627_ = v___x_6604_;
goto v_reusejp_6626_;
}
else
{
lean_object* v_reuseFailAlloc_6628_; 
v_reuseFailAlloc_6628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6628_, 0, v___x_6625_);
v___x_6627_ = v_reuseFailAlloc_6628_;
goto v_reusejp_6626_;
}
v_reusejp_6626_:
{
return v___x_6627_;
}
}
}
}
else
{
lean_object* v_a_6630_; lean_object* v___x_6632_; uint8_t v_isShared_6633_; uint8_t v_isSharedCheck_6637_; 
lean_dec(v_val_6600_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6630_ = lean_ctor_get(v___x_6601_, 0);
v_isSharedCheck_6637_ = !lean_is_exclusive(v___x_6601_);
if (v_isSharedCheck_6637_ == 0)
{
v___x_6632_ = v___x_6601_;
v_isShared_6633_ = v_isSharedCheck_6637_;
goto v_resetjp_6631_;
}
else
{
lean_inc(v_a_6630_);
lean_dec(v___x_6601_);
v___x_6632_ = lean_box(0);
v_isShared_6633_ = v_isSharedCheck_6637_;
goto v_resetjp_6631_;
}
v_resetjp_6631_:
{
lean_object* v___x_6635_; 
if (v_isShared_6633_ == 0)
{
v___x_6635_ = v___x_6632_;
goto v_reusejp_6634_;
}
else
{
lean_object* v_reuseFailAlloc_6636_; 
v_reuseFailAlloc_6636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6636_, 0, v_a_6630_);
v___x_6635_ = v_reuseFailAlloc_6636_;
goto v_reusejp_6634_;
}
v_reusejp_6634_:
{
return v___x_6635_;
}
}
}
}
else
{
lean_object* v___x_6638_; lean_object* v___x_6640_; 
lean_dec(v_a_6596_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v___x_6638_ = lean_box(0);
if (v_isShared_6599_ == 0)
{
lean_ctor_set(v___x_6598_, 0, v___x_6638_);
v___x_6640_ = v___x_6598_;
goto v_reusejp_6639_;
}
else
{
lean_object* v_reuseFailAlloc_6641_; 
v_reuseFailAlloc_6641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6641_, 0, v___x_6638_);
v___x_6640_ = v_reuseFailAlloc_6641_;
goto v_reusejp_6639_;
}
v_reusejp_6639_:
{
return v___x_6640_;
}
}
}
}
else
{
lean_object* v_a_6643_; lean_object* v___x_6645_; uint8_t v_isShared_6646_; uint8_t v_isSharedCheck_6650_; 
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6643_ = lean_ctor_get(v___x_6595_, 0);
v_isSharedCheck_6650_ = !lean_is_exclusive(v___x_6595_);
if (v_isSharedCheck_6650_ == 0)
{
v___x_6645_ = v___x_6595_;
v_isShared_6646_ = v_isSharedCheck_6650_;
goto v_resetjp_6644_;
}
else
{
lean_inc(v_a_6643_);
lean_dec(v___x_6595_);
v___x_6645_ = lean_box(0);
v_isShared_6646_ = v_isSharedCheck_6650_;
goto v_resetjp_6644_;
}
v_resetjp_6644_:
{
lean_object* v___x_6648_; 
if (v_isShared_6646_ == 0)
{
v___x_6648_ = v___x_6645_;
goto v_reusejp_6647_;
}
else
{
lean_object* v_reuseFailAlloc_6649_; 
v_reuseFailAlloc_6649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6649_, 0, v_a_6643_);
v___x_6648_ = v_reuseFailAlloc_6649_;
goto v_reusejp_6647_;
}
v_reusejp_6647_:
{
return v___x_6648_;
}
}
}
v___jp_6496_:
{
lean_object* v___x_6508_; 
lean_inc_ref(v_a_6482_);
v___x_6508_ = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_a_6482_, v___y_6497_, v___y_6498_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6508_) == 0)
{
lean_object* v_a_6509_; lean_object* v___x_6510_; 
v_a_6509_ = lean_ctor_get(v___x_6508_, 0);
lean_inc(v_a_6509_);
lean_dec_ref_known(v___x_6508_, 1);
lean_inc_ref(v_b_6483_);
v___x_6510_ = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_b_6483_, v___y_6497_, v___y_6498_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6510_) == 0)
{
lean_object* v_a_6511_; lean_object* v___x_6512_; 
v_a_6511_ = lean_ctor_get(v___x_6510_, 0);
lean_inc(v_a_6511_);
lean_dec_ref_known(v___x_6510_, 1);
v___x_6512_ = l_Lean_Meta_Grind_Order_isRing(v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6512_) == 0)
{
lean_object* v_a_6513_; uint8_t v___x_6514_; 
v_a_6513_ = lean_ctor_get(v___x_6512_, 0);
lean_inc(v_a_6513_);
lean_dec_ref_known(v___x_6512_, 1);
v___x_6514_ = lean_unbox(v_a_6513_);
if (v___x_6514_ == 0)
{
lean_object* v___x_6515_; lean_object* v___x_6516_; 
v___x_6515_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1));
v___x_6516_ = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_6515_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6516_) == 0)
{
lean_object* v_a_6517_; lean_object* v___x_6518_; lean_object* v___x_6519_; lean_object* v___x_6520_; 
v_a_6517_ = lean_ctor_get(v___x_6516_, 0);
lean_inc(v_a_6517_);
lean_dec_ref_known(v___x_6516_, 1);
lean_inc_ref(v_h_6484_);
lean_inc_ref(v_b_6483_);
lean_inc_ref(v_a_6482_);
v___x_6518_ = l_Lean_mkApp3(v_a_6517_, v_a_6482_, v_b_6483_, v_h_6484_);
v___x_6519_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3));
v___x_6520_ = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_6519_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6520_) == 0)
{
lean_object* v_a_6521_; lean_object* v___x_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; uint8_t v___x_6525_; lean_object* v___x_6526_; 
v_a_6521_ = lean_ctor_get(v___x_6520_, 0);
lean_inc(v_a_6521_);
lean_dec_ref_known(v___x_6520_, 1);
v___x_6522_ = l_Lean_mkApp3(v_a_6521_, v_a_6482_, v_b_6483_, v_h_6484_);
v___x_6523_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_6524_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6524_, 0, v___x_6523_);
v___x_6525_ = lean_unbox(v_a_6513_);
lean_dec(v_a_6513_);
lean_ctor_set_uint8(v___x_6524_, sizeof(void*)*1, v___x_6525_);
lean_inc_ref(v___x_6524_);
lean_inc(v_a_6511_);
lean_inc(v_a_6509_);
v___x_6526_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6509_, v_a_6511_, v___x_6524_, v___x_6518_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6526_) == 0)
{
lean_object* v___x_6527_; 
lean_dec_ref_known(v___x_6526_, 1);
v___x_6527_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6511_, v_a_6509_, v___x_6524_, v___x_6522_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
lean_dec(v___y_6497_);
return v___x_6527_;
}
else
{
lean_dec_ref_known(v___x_6524_, 1);
lean_dec_ref(v___x_6522_);
lean_dec(v_a_6511_);
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
return v___x_6526_;
}
}
else
{
lean_object* v_a_6528_; lean_object* v___x_6530_; uint8_t v_isShared_6531_; uint8_t v_isSharedCheck_6535_; 
lean_dec_ref(v___x_6518_);
lean_dec(v_a_6513_);
lean_dec(v_a_6511_);
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6528_ = lean_ctor_get(v___x_6520_, 0);
v_isSharedCheck_6535_ = !lean_is_exclusive(v___x_6520_);
if (v_isSharedCheck_6535_ == 0)
{
v___x_6530_ = v___x_6520_;
v_isShared_6531_ = v_isSharedCheck_6535_;
goto v_resetjp_6529_;
}
else
{
lean_inc(v_a_6528_);
lean_dec(v___x_6520_);
v___x_6530_ = lean_box(0);
v_isShared_6531_ = v_isSharedCheck_6535_;
goto v_resetjp_6529_;
}
v_resetjp_6529_:
{
lean_object* v___x_6533_; 
if (v_isShared_6531_ == 0)
{
v___x_6533_ = v___x_6530_;
goto v_reusejp_6532_;
}
else
{
lean_object* v_reuseFailAlloc_6534_; 
v_reuseFailAlloc_6534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6534_, 0, v_a_6528_);
v___x_6533_ = v_reuseFailAlloc_6534_;
goto v_reusejp_6532_;
}
v_reusejp_6532_:
{
return v___x_6533_;
}
}
}
}
else
{
lean_object* v_a_6536_; lean_object* v___x_6538_; uint8_t v_isShared_6539_; uint8_t v_isSharedCheck_6543_; 
lean_dec(v_a_6513_);
lean_dec(v_a_6511_);
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6536_ = lean_ctor_get(v___x_6516_, 0);
v_isSharedCheck_6543_ = !lean_is_exclusive(v___x_6516_);
if (v_isSharedCheck_6543_ == 0)
{
v___x_6538_ = v___x_6516_;
v_isShared_6539_ = v_isSharedCheck_6543_;
goto v_resetjp_6537_;
}
else
{
lean_inc(v_a_6536_);
lean_dec(v___x_6516_);
v___x_6538_ = lean_box(0);
v_isShared_6539_ = v_isSharedCheck_6543_;
goto v_resetjp_6537_;
}
v_resetjp_6537_:
{
lean_object* v___x_6541_; 
if (v_isShared_6539_ == 0)
{
v___x_6541_ = v___x_6538_;
goto v_reusejp_6540_;
}
else
{
lean_object* v_reuseFailAlloc_6542_; 
v_reuseFailAlloc_6542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6542_, 0, v_a_6536_);
v___x_6541_ = v_reuseFailAlloc_6542_;
goto v_reusejp_6540_;
}
v_reusejp_6540_:
{
return v___x_6541_;
}
}
}
}
else
{
lean_object* v___x_6544_; lean_object* v___x_6545_; 
lean_dec(v_a_6513_);
v___x_6544_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5));
v___x_6545_ = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_6544_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6545_) == 0)
{
lean_object* v_a_6546_; lean_object* v___x_6547_; lean_object* v___x_6548_; lean_object* v___x_6549_; 
v_a_6546_ = lean_ctor_get(v___x_6545_, 0);
lean_inc(v_a_6546_);
lean_dec_ref_known(v___x_6545_, 1);
lean_inc_ref(v_h_6484_);
lean_inc_ref(v_b_6483_);
lean_inc_ref(v_a_6482_);
v___x_6547_ = l_Lean_mkApp3(v_a_6546_, v_a_6482_, v_b_6483_, v_h_6484_);
v___x_6548_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7));
v___x_6549_ = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_6548_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6549_) == 0)
{
lean_object* v_a_6550_; lean_object* v___x_6551_; lean_object* v___x_6552_; lean_object* v___x_6553_; 
v_a_6550_ = lean_ctor_get(v___x_6549_, 0);
lean_inc(v_a_6550_);
lean_dec_ref_known(v___x_6549_, 1);
v___x_6551_ = l_Lean_mkApp3(v_a_6550_, v_a_6482_, v_b_6483_, v_h_6484_);
v___x_6552_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8);
lean_inc(v_a_6511_);
lean_inc(v_a_6509_);
v___x_6553_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6509_, v_a_6511_, v___x_6552_, v___x_6547_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
if (lean_ptr_tag(v___x_6553_) == 0)
{
lean_object* v___x_6554_; 
lean_dec_ref_known(v___x_6553_, 1);
v___x_6554_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6511_, v_a_6509_, v___x_6552_, v___x_6551_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
lean_dec(v___y_6497_);
return v___x_6554_;
}
else
{
lean_dec_ref(v___x_6551_);
lean_dec(v_a_6511_);
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
return v___x_6553_;
}
}
else
{
lean_object* v_a_6555_; lean_object* v___x_6557_; uint8_t v_isShared_6558_; uint8_t v_isSharedCheck_6562_; 
lean_dec_ref(v___x_6547_);
lean_dec(v_a_6511_);
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6555_ = lean_ctor_get(v___x_6549_, 0);
v_isSharedCheck_6562_ = !lean_is_exclusive(v___x_6549_);
if (v_isSharedCheck_6562_ == 0)
{
v___x_6557_ = v___x_6549_;
v_isShared_6558_ = v_isSharedCheck_6562_;
goto v_resetjp_6556_;
}
else
{
lean_inc(v_a_6555_);
lean_dec(v___x_6549_);
v___x_6557_ = lean_box(0);
v_isShared_6558_ = v_isSharedCheck_6562_;
goto v_resetjp_6556_;
}
v_resetjp_6556_:
{
lean_object* v___x_6560_; 
if (v_isShared_6558_ == 0)
{
v___x_6560_ = v___x_6557_;
goto v_reusejp_6559_;
}
else
{
lean_object* v_reuseFailAlloc_6561_; 
v_reuseFailAlloc_6561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6561_, 0, v_a_6555_);
v___x_6560_ = v_reuseFailAlloc_6561_;
goto v_reusejp_6559_;
}
v_reusejp_6559_:
{
return v___x_6560_;
}
}
}
}
else
{
lean_object* v_a_6563_; lean_object* v___x_6565_; uint8_t v_isShared_6566_; uint8_t v_isSharedCheck_6570_; 
lean_dec(v_a_6511_);
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6563_ = lean_ctor_get(v___x_6545_, 0);
v_isSharedCheck_6570_ = !lean_is_exclusive(v___x_6545_);
if (v_isSharedCheck_6570_ == 0)
{
v___x_6565_ = v___x_6545_;
v_isShared_6566_ = v_isSharedCheck_6570_;
goto v_resetjp_6564_;
}
else
{
lean_inc(v_a_6563_);
lean_dec(v___x_6545_);
v___x_6565_ = lean_box(0);
v_isShared_6566_ = v_isSharedCheck_6570_;
goto v_resetjp_6564_;
}
v_resetjp_6564_:
{
lean_object* v___x_6568_; 
if (v_isShared_6566_ == 0)
{
v___x_6568_ = v___x_6565_;
goto v_reusejp_6567_;
}
else
{
lean_object* v_reuseFailAlloc_6569_; 
v_reuseFailAlloc_6569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6569_, 0, v_a_6563_);
v___x_6568_ = v_reuseFailAlloc_6569_;
goto v_reusejp_6567_;
}
v_reusejp_6567_:
{
return v___x_6568_;
}
}
}
}
}
else
{
lean_object* v_a_6571_; lean_object* v___x_6573_; uint8_t v_isShared_6574_; uint8_t v_isSharedCheck_6578_; 
lean_dec(v_a_6511_);
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6571_ = lean_ctor_get(v___x_6512_, 0);
v_isSharedCheck_6578_ = !lean_is_exclusive(v___x_6512_);
if (v_isSharedCheck_6578_ == 0)
{
v___x_6573_ = v___x_6512_;
v_isShared_6574_ = v_isSharedCheck_6578_;
goto v_resetjp_6572_;
}
else
{
lean_inc(v_a_6571_);
lean_dec(v___x_6512_);
v___x_6573_ = lean_box(0);
v_isShared_6574_ = v_isSharedCheck_6578_;
goto v_resetjp_6572_;
}
v_resetjp_6572_:
{
lean_object* v___x_6576_; 
if (v_isShared_6574_ == 0)
{
v___x_6576_ = v___x_6573_;
goto v_reusejp_6575_;
}
else
{
lean_object* v_reuseFailAlloc_6577_; 
v_reuseFailAlloc_6577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6577_, 0, v_a_6571_);
v___x_6576_ = v_reuseFailAlloc_6577_;
goto v_reusejp_6575_;
}
v_reusejp_6575_:
{
return v___x_6576_;
}
}
}
}
else
{
lean_object* v_a_6579_; lean_object* v___x_6581_; uint8_t v_isShared_6582_; uint8_t v_isSharedCheck_6586_; 
lean_dec(v_a_6509_);
lean_dec(v___y_6497_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6579_ = lean_ctor_get(v___x_6510_, 0);
v_isSharedCheck_6586_ = !lean_is_exclusive(v___x_6510_);
if (v_isSharedCheck_6586_ == 0)
{
v___x_6581_ = v___x_6510_;
v_isShared_6582_ = v_isSharedCheck_6586_;
goto v_resetjp_6580_;
}
else
{
lean_inc(v_a_6579_);
lean_dec(v___x_6510_);
v___x_6581_ = lean_box(0);
v_isShared_6582_ = v_isSharedCheck_6586_;
goto v_resetjp_6580_;
}
v_resetjp_6580_:
{
lean_object* v___x_6584_; 
if (v_isShared_6582_ == 0)
{
v___x_6584_ = v___x_6581_;
goto v_reusejp_6583_;
}
else
{
lean_object* v_reuseFailAlloc_6585_; 
v_reuseFailAlloc_6585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6585_, 0, v_a_6579_);
v___x_6584_ = v_reuseFailAlloc_6585_;
goto v_reusejp_6583_;
}
v_reusejp_6583_:
{
return v___x_6584_;
}
}
}
}
else
{
lean_object* v_a_6587_; lean_object* v___x_6589_; uint8_t v_isShared_6590_; uint8_t v_isSharedCheck_6594_; 
lean_dec(v___y_6497_);
lean_dec_ref(v_h_6484_);
lean_dec_ref(v_b_6483_);
lean_dec_ref(v_a_6482_);
v_a_6587_ = lean_ctor_get(v___x_6508_, 0);
v_isSharedCheck_6594_ = !lean_is_exclusive(v___x_6508_);
if (v_isSharedCheck_6594_ == 0)
{
v___x_6589_ = v___x_6508_;
v_isShared_6590_ = v_isSharedCheck_6594_;
goto v_resetjp_6588_;
}
else
{
lean_inc(v_a_6587_);
lean_dec(v___x_6508_);
v___x_6589_ = lean_box(0);
v_isShared_6590_ = v_isSharedCheck_6594_;
goto v_resetjp_6588_;
}
v_resetjp_6588_:
{
lean_object* v___x_6592_; 
if (v_isShared_6590_ == 0)
{
v___x_6592_ = v___x_6589_;
goto v_reusejp_6591_;
}
else
{
lean_object* v_reuseFailAlloc_6593_; 
v_reuseFailAlloc_6593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6593_, 0, v_a_6587_);
v___x_6592_ = v_reuseFailAlloc_6593_;
goto v_reusejp_6591_;
}
v_reusejp_6591_:
{
return v___x_6592_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___boxed(lean_object* v_a_6651_, lean_object* v_b_6652_, lean_object* v_h_6653_, lean_object* v_a_6654_, lean_object* v_a_6655_, lean_object* v_a_6656_, lean_object* v_a_6657_, lean_object* v_a_6658_, lean_object* v_a_6659_, lean_object* v_a_6660_, lean_object* v_a_6661_, lean_object* v_a_6662_, lean_object* v_a_6663_, lean_object* v_a_6664_){
_start:
{
lean_object* v_res_6665_; 
v_res_6665_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_6651_, v_b_6652_, v_h_6653_, v_a_6654_, v_a_6655_, v_a_6656_, v_a_6657_, v_a_6658_, v_a_6659_, v_a_6660_, v_a_6661_, v_a_6662_, v_a_6663_);
lean_dec(v_a_6663_);
lean_dec_ref(v_a_6662_);
lean_dec(v_a_6661_);
lean_dec_ref(v_a_6660_);
lean_dec(v_a_6659_);
lean_dec_ref(v_a_6658_);
lean_dec(v_a_6657_);
lean_dec_ref(v_a_6656_);
lean_dec(v_a_6655_);
lean_dec(v_a_6654_);
return v_res_6665_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6(void){
_start:
{
lean_object* v___x_6681_; lean_object* v___x_6682_; lean_object* v___x_6683_; 
v___x_6681_ = lean_box(0);
v___x_6682_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__5));
v___x_6683_ = l_Lean_mkConst(v___x_6682_, v___x_6681_);
return v___x_6683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq(lean_object* v_a_6684_, lean_object* v_b_6685_, lean_object* v_a_6686_, lean_object* v_a_6687_, lean_object* v_a_6688_, lean_object* v_a_6689_, lean_object* v_a_6690_, lean_object* v_a_6691_, lean_object* v_a_6692_, lean_object* v_a_6693_, lean_object* v_a_6694_, lean_object* v_a_6695_){
_start:
{
size_t v___x_6697_; size_t v___x_6698_; uint8_t v___x_6699_; 
v___x_6697_ = lean_ptr_addr(v_a_6684_);
v___x_6698_ = lean_ptr_addr(v_b_6685_);
v___x_6699_ = lean_usize_dec_eq(v___x_6697_, v___x_6698_);
if (v___x_6699_ == 0)
{
lean_object* v___x_6700_; 
lean_inc_ref(v_b_6685_);
lean_inc_ref(v_a_6684_);
v___x_6700_ = lean_grind_mk_eq_proof(v_a_6684_, v_b_6685_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_, v_a_6690_, v_a_6691_, v_a_6692_, v_a_6693_, v_a_6694_, v_a_6695_);
if (lean_ptr_tag(v___x_6700_) == 0)
{
lean_object* v_a_6701_; lean_object* v___x_6702_; 
v_a_6701_ = lean_ctor_get(v___x_6700_, 0);
lean_inc(v_a_6701_);
lean_dec_ref_known(v___x_6700_, 1);
v___x_6702_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_a_6684_, v_a_6686_, v_a_6694_);
if (lean_ptr_tag(v___x_6702_) == 0)
{
lean_object* v_a_6703_; 
v_a_6703_ = lean_ctor_get(v___x_6702_, 0);
lean_inc(v_a_6703_);
lean_dec_ref_known(v___x_6702_, 1);
if (lean_obj_tag(v_a_6703_) == 1)
{
lean_object* v_val_6704_; lean_object* v_e_6705_; lean_object* v_h_6706_; lean_object* v_00_u03b1_6707_; lean_object* v___x_6708_; 
v_val_6704_ = lean_ctor_get(v_a_6703_, 0);
lean_inc(v_val_6704_);
lean_dec_ref_known(v_a_6703_, 1);
v_e_6705_ = lean_ctor_get(v_val_6704_, 0);
lean_inc_ref(v_e_6705_);
v_h_6706_ = lean_ctor_get(v_val_6704_, 1);
lean_inc_ref(v_h_6706_);
v_00_u03b1_6707_ = lean_ctor_get(v_val_6704_, 2);
lean_inc_ref(v_00_u03b1_6707_);
lean_dec(v_val_6704_);
v___x_6708_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_b_6685_, v_a_6686_, v_a_6694_);
if (lean_ptr_tag(v___x_6708_) == 0)
{
lean_object* v_a_6709_; lean_object* v___x_6711_; uint8_t v_isShared_6712_; uint8_t v_isSharedCheck_6754_; 
v_a_6709_ = lean_ctor_get(v___x_6708_, 0);
v_isSharedCheck_6754_ = !lean_is_exclusive(v___x_6708_);
if (v_isSharedCheck_6754_ == 0)
{
v___x_6711_ = v___x_6708_;
v_isShared_6712_ = v_isSharedCheck_6754_;
goto v_resetjp_6710_;
}
else
{
lean_inc(v_a_6709_);
lean_dec(v___x_6708_);
v___x_6711_ = lean_box(0);
v_isShared_6712_ = v_isSharedCheck_6754_;
goto v_resetjp_6710_;
}
v_resetjp_6710_:
{
if (lean_obj_tag(v_a_6709_) == 1)
{
lean_object* v_val_6713_; lean_object* v_e_6714_; lean_object* v_h_6715_; lean_object* v___x_6716_; uint8_t v___x_6717_; 
lean_del_object(v___x_6711_);
v_val_6713_ = lean_ctor_get(v_a_6709_, 0);
lean_inc(v_val_6713_);
lean_dec_ref_known(v_a_6709_, 1);
v_e_6714_ = lean_ctor_get(v_val_6713_, 0);
lean_inc_ref(v_e_6714_);
v_h_6715_ = lean_ctor_get(v_val_6713_, 1);
lean_inc_ref(v_h_6715_);
lean_dec(v_val_6713_);
v___x_6716_ = l_Lean_Int_mkType;
v___x_6717_ = lean_expr_eqv(v_00_u03b1_6707_, v___x_6716_);
if (v___x_6717_ == 0)
{
lean_object* v___x_6718_; 
lean_inc_ref(v_00_u03b1_6707_);
v___x_6718_ = l_Lean_Meta_getDecLevel(v_00_u03b1_6707_, v_a_6692_, v_a_6693_, v_a_6694_, v_a_6695_);
if (lean_ptr_tag(v___x_6718_) == 0)
{
lean_object* v_a_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; lean_object* v___x_6725_; 
v_a_6719_ = lean_ctor_get(v___x_6718_, 0);
lean_inc(v_a_6719_);
lean_dec_ref_known(v___x_6718_, 1);
v___x_6720_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__1));
v___x_6721_ = lean_box(0);
v___x_6722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6722_, 0, v_a_6719_);
lean_ctor_set(v___x_6722_, 1, v___x_6721_);
lean_inc_ref(v___x_6722_);
v___x_6723_ = l_Lean_mkConst(v___x_6720_, v___x_6722_);
lean_inc_ref(v_00_u03b1_6707_);
v___x_6724_ = l_Lean_Expr_app___override(v___x_6723_, v_00_u03b1_6707_);
v___x_6725_ = l_Lean_Meta_Sym_synthInstance(v___x_6724_, v_a_6690_, v_a_6691_, v_a_6692_, v_a_6693_, v_a_6694_, v_a_6695_);
if (lean_ptr_tag(v___x_6725_) == 0)
{
lean_object* v_a_6726_; lean_object* v___x_6727_; lean_object* v___x_6728_; lean_object* v___x_6729_; lean_object* v___x_6730_; 
v_a_6726_ = lean_ctor_get(v___x_6725_, 0);
lean_inc(v_a_6726_);
lean_dec_ref_known(v___x_6725_, 1);
v___x_6727_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__3));
v___x_6728_ = l_Lean_mkConst(v___x_6727_, v___x_6722_);
lean_inc_ref(v_e_6714_);
lean_inc_ref(v_e_6705_);
v___x_6729_ = l_Lean_mkApp9(v___x_6728_, v_00_u03b1_6707_, v_a_6726_, v_a_6684_, v_b_6685_, v_e_6705_, v_e_6714_, v_h_6706_, v_h_6715_, v_a_6701_);
v___x_6730_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_6705_, v_e_6714_, v___x_6729_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_, v_a_6690_, v_a_6691_, v_a_6692_, v_a_6693_, v_a_6694_, v_a_6695_);
return v___x_6730_;
}
else
{
lean_object* v_a_6731_; lean_object* v___x_6733_; uint8_t v_isShared_6734_; uint8_t v_isSharedCheck_6738_; 
lean_dec_ref_known(v___x_6722_, 2);
lean_dec_ref(v_h_6715_);
lean_dec_ref(v_e_6714_);
lean_dec_ref(v_00_u03b1_6707_);
lean_dec_ref(v_h_6706_);
lean_dec_ref(v_e_6705_);
lean_dec(v_a_6701_);
lean_dec_ref(v_b_6685_);
lean_dec_ref(v_a_6684_);
v_a_6731_ = lean_ctor_get(v___x_6725_, 0);
v_isSharedCheck_6738_ = !lean_is_exclusive(v___x_6725_);
if (v_isSharedCheck_6738_ == 0)
{
v___x_6733_ = v___x_6725_;
v_isShared_6734_ = v_isSharedCheck_6738_;
goto v_resetjp_6732_;
}
else
{
lean_inc(v_a_6731_);
lean_dec(v___x_6725_);
v___x_6733_ = lean_box(0);
v_isShared_6734_ = v_isSharedCheck_6738_;
goto v_resetjp_6732_;
}
v_resetjp_6732_:
{
lean_object* v___x_6736_; 
if (v_isShared_6734_ == 0)
{
v___x_6736_ = v___x_6733_;
goto v_reusejp_6735_;
}
else
{
lean_object* v_reuseFailAlloc_6737_; 
v_reuseFailAlloc_6737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6737_, 0, v_a_6731_);
v___x_6736_ = v_reuseFailAlloc_6737_;
goto v_reusejp_6735_;
}
v_reusejp_6735_:
{
return v___x_6736_;
}
}
}
}
else
{
lean_object* v_a_6739_; lean_object* v___x_6741_; uint8_t v_isShared_6742_; uint8_t v_isSharedCheck_6746_; 
lean_dec_ref(v_h_6715_);
lean_dec_ref(v_e_6714_);
lean_dec_ref(v_00_u03b1_6707_);
lean_dec_ref(v_h_6706_);
lean_dec_ref(v_e_6705_);
lean_dec(v_a_6701_);
lean_dec_ref(v_b_6685_);
lean_dec_ref(v_a_6684_);
v_a_6739_ = lean_ctor_get(v___x_6718_, 0);
v_isSharedCheck_6746_ = !lean_is_exclusive(v___x_6718_);
if (v_isSharedCheck_6746_ == 0)
{
v___x_6741_ = v___x_6718_;
v_isShared_6742_ = v_isSharedCheck_6746_;
goto v_resetjp_6740_;
}
else
{
lean_inc(v_a_6739_);
lean_dec(v___x_6718_);
v___x_6741_ = lean_box(0);
v_isShared_6742_ = v_isSharedCheck_6746_;
goto v_resetjp_6740_;
}
v_resetjp_6740_:
{
lean_object* v___x_6744_; 
if (v_isShared_6742_ == 0)
{
v___x_6744_ = v___x_6741_;
goto v_reusejp_6743_;
}
else
{
lean_object* v_reuseFailAlloc_6745_; 
v_reuseFailAlloc_6745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6745_, 0, v_a_6739_);
v___x_6744_ = v_reuseFailAlloc_6745_;
goto v_reusejp_6743_;
}
v_reusejp_6743_:
{
return v___x_6744_;
}
}
}
}
else
{
lean_object* v___x_6747_; lean_object* v___x_6748_; lean_object* v___x_6749_; 
lean_dec_ref(v_00_u03b1_6707_);
v___x_6747_ = lean_obj_once(&l_Lean_Meta_Grind_Order_processNewEq___closed__6, &l_Lean_Meta_Grind_Order_processNewEq___closed__6_once, _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6);
lean_inc_ref(v_e_6714_);
lean_inc_ref(v_e_6705_);
v___x_6748_ = l_Lean_mkApp7(v___x_6747_, v_a_6684_, v_b_6685_, v_e_6705_, v_e_6714_, v_h_6706_, v_h_6715_, v_a_6701_);
v___x_6749_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_6705_, v_e_6714_, v___x_6748_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_, v_a_6690_, v_a_6691_, v_a_6692_, v_a_6693_, v_a_6694_, v_a_6695_);
return v___x_6749_;
}
}
else
{
lean_object* v___x_6750_; lean_object* v___x_6752_; 
lean_dec(v_a_6709_);
lean_dec_ref(v_00_u03b1_6707_);
lean_dec_ref(v_h_6706_);
lean_dec_ref(v_e_6705_);
lean_dec(v_a_6701_);
lean_dec_ref(v_b_6685_);
lean_dec_ref(v_a_6684_);
v___x_6750_ = lean_box(0);
if (v_isShared_6712_ == 0)
{
lean_ctor_set(v___x_6711_, 0, v___x_6750_);
v___x_6752_ = v___x_6711_;
goto v_reusejp_6751_;
}
else
{
lean_object* v_reuseFailAlloc_6753_; 
v_reuseFailAlloc_6753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6753_, 0, v___x_6750_);
v___x_6752_ = v_reuseFailAlloc_6753_;
goto v_reusejp_6751_;
}
v_reusejp_6751_:
{
return v___x_6752_;
}
}
}
}
else
{
lean_object* v_a_6755_; lean_object* v___x_6757_; uint8_t v_isShared_6758_; uint8_t v_isSharedCheck_6762_; 
lean_dec_ref(v_00_u03b1_6707_);
lean_dec_ref(v_h_6706_);
lean_dec_ref(v_e_6705_);
lean_dec(v_a_6701_);
lean_dec_ref(v_b_6685_);
lean_dec_ref(v_a_6684_);
v_a_6755_ = lean_ctor_get(v___x_6708_, 0);
v_isSharedCheck_6762_ = !lean_is_exclusive(v___x_6708_);
if (v_isSharedCheck_6762_ == 0)
{
v___x_6757_ = v___x_6708_;
v_isShared_6758_ = v_isSharedCheck_6762_;
goto v_resetjp_6756_;
}
else
{
lean_inc(v_a_6755_);
lean_dec(v___x_6708_);
v___x_6757_ = lean_box(0);
v_isShared_6758_ = v_isSharedCheck_6762_;
goto v_resetjp_6756_;
}
v_resetjp_6756_:
{
lean_object* v___x_6760_; 
if (v_isShared_6758_ == 0)
{
v___x_6760_ = v___x_6757_;
goto v_reusejp_6759_;
}
else
{
lean_object* v_reuseFailAlloc_6761_; 
v_reuseFailAlloc_6761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6761_, 0, v_a_6755_);
v___x_6760_ = v_reuseFailAlloc_6761_;
goto v_reusejp_6759_;
}
v_reusejp_6759_:
{
return v___x_6760_;
}
}
}
}
else
{
lean_object* v___x_6763_; 
lean_dec(v_a_6703_);
v___x_6763_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_6684_, v_b_6685_, v_a_6701_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_, v_a_6690_, v_a_6691_, v_a_6692_, v_a_6693_, v_a_6694_, v_a_6695_);
return v___x_6763_;
}
}
else
{
lean_object* v_a_6764_; lean_object* v___x_6766_; uint8_t v_isShared_6767_; uint8_t v_isSharedCheck_6771_; 
lean_dec(v_a_6701_);
lean_dec_ref(v_b_6685_);
lean_dec_ref(v_a_6684_);
v_a_6764_ = lean_ctor_get(v___x_6702_, 0);
v_isSharedCheck_6771_ = !lean_is_exclusive(v___x_6702_);
if (v_isSharedCheck_6771_ == 0)
{
v___x_6766_ = v___x_6702_;
v_isShared_6767_ = v_isSharedCheck_6771_;
goto v_resetjp_6765_;
}
else
{
lean_inc(v_a_6764_);
lean_dec(v___x_6702_);
v___x_6766_ = lean_box(0);
v_isShared_6767_ = v_isSharedCheck_6771_;
goto v_resetjp_6765_;
}
v_resetjp_6765_:
{
lean_object* v___x_6769_; 
if (v_isShared_6767_ == 0)
{
v___x_6769_ = v___x_6766_;
goto v_reusejp_6768_;
}
else
{
lean_object* v_reuseFailAlloc_6770_; 
v_reuseFailAlloc_6770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6770_, 0, v_a_6764_);
v___x_6769_ = v_reuseFailAlloc_6770_;
goto v_reusejp_6768_;
}
v_reusejp_6768_:
{
return v___x_6769_;
}
}
}
}
else
{
lean_object* v_a_6772_; lean_object* v___x_6774_; uint8_t v_isShared_6775_; uint8_t v_isSharedCheck_6779_; 
lean_dec_ref(v_b_6685_);
lean_dec_ref(v_a_6684_);
v_a_6772_ = lean_ctor_get(v___x_6700_, 0);
v_isSharedCheck_6779_ = !lean_is_exclusive(v___x_6700_);
if (v_isSharedCheck_6779_ == 0)
{
v___x_6774_ = v___x_6700_;
v_isShared_6775_ = v_isSharedCheck_6779_;
goto v_resetjp_6773_;
}
else
{
lean_inc(v_a_6772_);
lean_dec(v___x_6700_);
v___x_6774_ = lean_box(0);
v_isShared_6775_ = v_isSharedCheck_6779_;
goto v_resetjp_6773_;
}
v_resetjp_6773_:
{
lean_object* v___x_6777_; 
if (v_isShared_6775_ == 0)
{
v___x_6777_ = v___x_6774_;
goto v_reusejp_6776_;
}
else
{
lean_object* v_reuseFailAlloc_6778_; 
v_reuseFailAlloc_6778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6778_, 0, v_a_6772_);
v___x_6777_ = v_reuseFailAlloc_6778_;
goto v_reusejp_6776_;
}
v_reusejp_6776_:
{
return v___x_6777_;
}
}
}
}
else
{
lean_object* v___x_6780_; lean_object* v___x_6781_; 
lean_dec_ref(v_b_6685_);
lean_dec_ref(v_a_6684_);
v___x_6780_ = lean_box(0);
v___x_6781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6781_, 0, v___x_6780_);
return v___x_6781_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq___boxed(lean_object* v_a_6782_, lean_object* v_b_6783_, lean_object* v_a_6784_, lean_object* v_a_6785_, lean_object* v_a_6786_, lean_object* v_a_6787_, lean_object* v_a_6788_, lean_object* v_a_6789_, lean_object* v_a_6790_, lean_object* v_a_6791_, lean_object* v_a_6792_, lean_object* v_a_6793_, lean_object* v_a_6794_){
_start:
{
lean_object* v_res_6795_; 
v_res_6795_ = l_Lean_Meta_Grind_Order_processNewEq(v_a_6782_, v_b_6783_, v_a_6784_, v_a_6785_, v_a_6786_, v_a_6787_, v_a_6788_, v_a_6789_, v_a_6790_, v_a_6791_, v_a_6792_, v_a_6793_);
lean_dec(v_a_6793_);
lean_dec_ref(v_a_6792_);
lean_dec(v_a_6791_);
lean_dec_ref(v_a_6790_);
lean_dec(v_a_6789_);
lean_dec_ref(v_a_6788_);
lean_dec(v_a_6787_);
lean_dec_ref(v_a_6786_);
lean_dec(v_a_6785_);
lean_dec(v_a_6784_);
return v_res_6795_;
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
