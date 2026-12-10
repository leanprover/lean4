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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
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
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__2_value;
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
if (lean_obj_tag(v___x_18_) == 0)
{
lean_object* v_a_19_; lean_object* v___x_20_; 
v_a_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_19_);
lean_dec_ref_known(v___x_18_, 1);
v___x_20_ = l_Lean_Meta_Grind_Order_mkTrans(v_a_19_, v_p_3_, v_v_2_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_);
if (lean_obj_tag(v___x_20_) == 0)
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
lean_object* v___x_54_; lean_object* v___f_55_; lean_object* v___x_10317__overap_56_; lean_object* v___x_57_; 
v___x_54_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0);
v___f_55_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_55_, 0, v___x_54_);
v___x_10317__overap_56_ = lean_panic_fn_borrowed(v___f_55_, v_msg_41_);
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
v___x_57_ = lean_apply_12(v___x_10317__overap_56_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, lean_box(0));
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
if (lean_obj_tag(v___x_95_) == 0)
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
if (lean_obj_tag(v___x_98_) == 0)
{
lean_object* v_a_99_; lean_object* v___x_100_; 
v_a_99_ = lean_ctor_get(v___x_98_, 0);
lean_inc(v_a_99_);
lean_dec_ref_known(v___x_98_, 1);
v___x_100_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_81_, v_v_82_, v_a_99_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_obj_tag(v___x_100_) == 0)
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
if (lean_obj_tag(v___x_126_) == 0)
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
if (lean_obj_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; lean_object* v___x_132_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc(v_a_131_);
lean_dec_ref_known(v___x_130_, 1);
v___x_132_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_u_81_, v_val_129_, v_a_131_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_obj_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; lean_object* v___x_134_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
lean_dec_ref_known(v___x_132_, 1);
v___x_134_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_val_129_, v_v_82_, v_a_83_, v_a_84_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_obj_tag(v___x_134_) == 0)
{
lean_object* v_a_135_; lean_object* v___x_136_; 
v_a_135_ = lean_ctor_get(v___x_134_, 0);
lean_inc(v_a_135_);
lean_dec_ref_known(v___x_134_, 1);
v___x_136_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_go(v_val_129_, v_v_82_, v_a_135_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
lean_dec(v_val_129_);
if (lean_obj_tag(v___x_136_) == 0)
{
lean_object* v_a_137_; lean_object* v___x_138_; 
v_a_137_ = lean_ctor_get(v___x_136_, 0);
lean_inc(v_a_137_);
lean_dec_ref_known(v___x_136_, 1);
v___x_138_ = l_Lean_Meta_Grind_Order_mkTrans(v_a_133_, v_a_137_, v_v_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
if (lean_obj_tag(v___x_138_) == 0)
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
if (lean_obj_tag(v___x_290_) == 0)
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
if (lean_obj_tag(v___x_299_) == 0)
{
lean_object* v_a_300_; lean_object* v___x_301_; 
v_a_300_ = lean_ctor_get(v___x_299_, 0);
lean_inc(v_a_300_);
lean_dec_ref_known(v___x_299_, 1);
v___x_301_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_277_, v_a_278_, v_a_279_, v_a_287_);
if (lean_obj_tag(v___x_301_) == 0)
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
if (lean_obj_tag(v___x_398_) == 0)
{
lean_object* v_a_399_; lean_object* v___x_400_; 
v_a_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v___x_398_, 1);
v___x_400_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_381_, v_a_386_, v_a_387_, v_a_395_);
if (lean_obj_tag(v___x_400_) == 0)
{
lean_object* v_a_401_; lean_object* v___x_402_; 
v_a_401_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_a_401_);
lean_dec_ref_known(v___x_400_, 1);
v___x_402_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_382_, v_a_386_, v_a_387_, v_a_395_);
if (lean_obj_tag(v___x_402_) == 0)
{
lean_object* v_a_403_; lean_object* v___x_404_; 
v_a_403_ = lean_ctor_get(v___x_402_, 0);
lean_inc(v_a_403_);
lean_dec_ref_known(v___x_402_, 1);
v___x_404_ = l_Lean_Meta_Grind_Order_mkUnsatProof(v_a_401_, v_a_403_, v_kuv_383_, v_huv_384_, v_kvu_385_, v_a_399_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_);
if (lean_obj_tag(v___x_404_) == 0)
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
if (lean_obj_tag(v_x_493_) == 0)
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
lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_542_; 
lean_inc_ref(v_es_498_);
v_isSharedCheck_542_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_542_ == 0)
{
lean_object* v_unused_543_; 
v_unused_543_ = lean_ctor_get(v_x_493_, 0);
lean_dec(v_unused_543_);
v___x_505_ = v_x_493_;
v_isShared_506_ = v_isSharedCheck_542_;
goto v_resetjp_504_;
}
else
{
lean_dec(v_x_493_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_542_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
lean_object* v_v_507_; lean_object* v___x_508_; lean_object* v_xs_x27_509_; lean_object* v___y_511_; 
v_v_507_ = lean_array_fget(v_es_498_, v_j_501_);
v___x_508_ = lean_box(0);
v_xs_x27_509_ = lean_array_fset(v_es_498_, v_j_501_, v___x_508_);
switch(lean_obj_tag(v_v_507_))
{
case 0:
{
lean_object* v_key_516_; lean_object* v_val_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_527_; 
v_key_516_ = lean_ctor_get(v_v_507_, 0);
v_val_517_ = lean_ctor_get(v_v_507_, 1);
v_isSharedCheck_527_ = !lean_is_exclusive(v_v_507_);
if (v_isSharedCheck_527_ == 0)
{
v___x_519_ = v_v_507_;
v_isShared_520_ = v_isSharedCheck_527_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_val_517_);
lean_inc(v_key_516_);
lean_dec(v_v_507_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_527_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
uint8_t v___x_521_; 
v___x_521_ = lean_nat_dec_eq(v_x_496_, v_key_516_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; lean_object* v___x_523_; 
lean_del_object(v___x_519_);
v___x_522_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_516_, v_val_517_, v_x_496_, v_x_497_);
v___x_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
v___y_511_ = v___x_523_;
goto v___jp_510_;
}
else
{
lean_object* v___x_525_; 
lean_dec(v_val_517_);
lean_dec(v_key_516_);
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 1, v_x_497_);
lean_ctor_set(v___x_519_, 0, v_x_496_);
v___x_525_ = v___x_519_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_x_496_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_x_497_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
v___y_511_ = v___x_525_;
goto v___jp_510_;
}
}
}
}
case 1:
{
lean_object* v_node_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_540_; 
v_node_528_ = lean_ctor_get(v_v_507_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v_v_507_);
if (v_isSharedCheck_540_ == 0)
{
v___x_530_ = v_v_507_;
v_isShared_531_ = v_isSharedCheck_540_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_node_528_);
lean_dec(v_v_507_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_540_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
size_t v___x_532_; size_t v___x_533_; size_t v___x_534_; size_t v___x_535_; lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_532_ = ((size_t)5ULL);
v___x_533_ = lean_usize_shift_right(v_x_494_, v___x_532_);
v___x_534_ = ((size_t)1ULL);
v___x_535_ = lean_usize_add(v_x_495_, v___x_534_);
v___x_536_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_node_528_, v___x_533_, v___x_535_, v_x_496_, v_x_497_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 0, v___x_536_);
v___x_538_ = v___x_530_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_536_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
v___y_511_ = v___x_538_;
goto v___jp_510_;
}
}
}
default: 
{
lean_object* v___x_541_; 
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v_x_496_);
lean_ctor_set(v___x_541_, 1, v_x_497_);
v___y_511_ = v___x_541_;
goto v___jp_510_;
}
}
v___jp_510_:
{
lean_object* v___x_512_; lean_object* v___x_514_; 
v___x_512_ = lean_array_fset(v_xs_x27_509_, v_j_501_, v___y_511_);
lean_dec(v_j_501_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v___x_512_);
v___x_514_ = v___x_505_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v___x_512_);
v___x_514_ = v_reuseFailAlloc_515_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
return v___x_514_;
}
}
}
}
}
else
{
lean_object* v_ks_544_; lean_object* v_vs_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_563_; 
v_ks_544_ = lean_ctor_get(v_x_493_, 0);
v_vs_545_ = lean_ctor_get(v_x_493_, 1);
v_isSharedCheck_563_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_563_ == 0)
{
v___x_547_ = v_x_493_;
v_isShared_548_ = v_isSharedCheck_563_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_vs_545_);
lean_inc(v_ks_544_);
lean_dec(v_x_493_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_563_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_550_; 
if (v_isShared_548_ == 0)
{
v___x_550_ = v___x_547_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v_ks_544_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v_vs_545_);
v___x_550_ = v_reuseFailAlloc_562_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v_newNode_551_; size_t v___x_552_; uint8_t v___x_553_; 
v_newNode_551_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(v___x_550_, v_x_496_, v_x_497_);
v___x_552_ = ((size_t)7ULL);
v___x_553_ = lean_usize_dec_le(v___x_552_, v_x_495_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_554_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_551_);
v___x_555_ = lean_unsigned_to_nat(4u);
v___x_556_ = lean_nat_dec_lt(v___x_554_, v___x_555_);
lean_dec(v___x_554_);
if (v___x_556_ == 0)
{
lean_object* v_ks_557_; lean_object* v_vs_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_ks_557_ = lean_ctor_get(v_newNode_551_, 0);
lean_inc_ref(v_ks_557_);
v_vs_558_ = lean_ctor_get(v_newNode_551_, 1);
lean_inc_ref(v_vs_558_);
lean_dec_ref(v_newNode_551_);
v___x_559_ = lean_unsigned_to_nat(0u);
v___x_560_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0);
v___x_561_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_x_495_, v_ks_557_, v_vs_558_, v___x_559_, v___x_560_);
lean_dec_ref(v_vs_558_);
lean_dec_ref(v_ks_557_);
return v___x_561_;
}
else
{
return v_newNode_551_;
}
}
else
{
return v_newNode_551_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(size_t v_depth_564_, lean_object* v_keys_565_, lean_object* v_vals_566_, lean_object* v_i_567_, lean_object* v_entries_568_){
_start:
{
lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_569_ = lean_array_get_size(v_keys_565_);
v___x_570_ = lean_nat_dec_lt(v_i_567_, v___x_569_);
if (v___x_570_ == 0)
{
lean_dec(v_i_567_);
return v_entries_568_;
}
else
{
lean_object* v_k_571_; lean_object* v_v_572_; uint64_t v___x_573_; size_t v_h_574_; size_t v___x_575_; lean_object* v___x_576_; size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v_h_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v_k_571_ = lean_array_fget_borrowed(v_keys_565_, v_i_567_);
v_v_572_ = lean_array_fget_borrowed(v_vals_566_, v_i_567_);
v___x_573_ = lean_uint64_of_nat(v_k_571_);
v_h_574_ = lean_uint64_to_usize(v___x_573_);
v___x_575_ = ((size_t)5ULL);
v___x_576_ = lean_unsigned_to_nat(1u);
v___x_577_ = ((size_t)1ULL);
v___x_578_ = lean_usize_sub(v_depth_564_, v___x_577_);
v___x_579_ = lean_usize_mul(v___x_575_, v___x_578_);
v_h_580_ = lean_usize_shift_right(v_h_574_, v___x_579_);
v___x_581_ = lean_nat_add(v_i_567_, v___x_576_);
lean_dec(v_i_567_);
lean_inc(v_v_572_);
lean_inc(v_k_571_);
v___x_582_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_entries_568_, v_h_580_, v_depth_564_, v_k_571_, v_v_572_);
v_i_567_ = v___x_581_;
v_entries_568_ = v___x_582_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_584_, lean_object* v_keys_585_, lean_object* v_vals_586_, lean_object* v_i_587_, lean_object* v_entries_588_){
_start:
{
size_t v_depth_boxed_589_; lean_object* v_res_590_; 
v_depth_boxed_589_ = lean_unbox_usize(v_depth_584_);
lean_dec(v_depth_584_);
v_res_590_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_depth_boxed_589_, v_keys_585_, v_vals_586_, v_i_587_, v_entries_588_);
lean_dec_ref(v_vals_586_);
lean_dec_ref(v_keys_585_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___boxed(lean_object* v_x_591_, lean_object* v_x_592_, lean_object* v_x_593_, lean_object* v_x_594_, lean_object* v_x_595_){
_start:
{
size_t v_x_525__boxed_596_; size_t v_x_526__boxed_597_; lean_object* v_res_598_; 
v_x_525__boxed_596_ = lean_unbox_usize(v_x_592_);
lean_dec(v_x_592_);
v_x_526__boxed_597_ = lean_unbox_usize(v_x_593_);
lean_dec(v_x_593_);
v_res_598_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_591_, v_x_525__boxed_596_, v_x_526__boxed_597_, v_x_594_, v_x_595_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(lean_object* v_x_599_, lean_object* v_x_600_, lean_object* v_x_601_){
_start:
{
uint64_t v___x_602_; size_t v___x_603_; size_t v___x_604_; lean_object* v___x_605_; 
v___x_602_ = lean_uint64_of_nat(v_x_600_);
v___x_603_ = lean_uint64_to_usize(v___x_602_);
v___x_604_ = ((size_t)1ULL);
v___x_605_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_599_, v___x_603_, v___x_604_, v_x_600_, v_x_601_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(lean_object* v_u_606_, lean_object* v_k_607_, lean_object* v_x_608_, size_t v_x_609_, size_t v_x_610_){
_start:
{
if (lean_obj_tag(v_x_608_) == 0)
{
lean_object* v_cs_611_; size_t v_j_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v_cs_611_ = lean_ctor_get(v_x_608_, 0);
v_j_612_ = lean_usize_shift_right(v_x_609_, v_x_610_);
v___x_613_ = lean_usize_to_nat(v_j_612_);
v___x_614_ = lean_array_get_size(v_cs_611_);
v___x_615_ = lean_nat_dec_lt(v___x_613_, v___x_614_);
if (v___x_615_ == 0)
{
lean_dec(v___x_613_);
lean_dec_ref(v_k_607_);
lean_dec(v_u_606_);
return v_x_608_;
}
else
{
lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_633_; 
lean_inc_ref(v_cs_611_);
v_isSharedCheck_633_ = !lean_is_exclusive(v_x_608_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; 
v_unused_634_ = lean_ctor_get(v_x_608_, 0);
lean_dec(v_unused_634_);
v___x_617_ = v_x_608_;
v_isShared_618_ = v_isSharedCheck_633_;
goto v_resetjp_616_;
}
else
{
lean_dec(v_x_608_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_633_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
size_t v___x_619_; size_t v___x_620_; size_t v___x_621_; size_t v_i_622_; size_t v___x_623_; size_t v_shift_624_; lean_object* v_v_625_; lean_object* v___x_626_; lean_object* v_xs_x27_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_631_; 
v___x_619_ = ((size_t)1ULL);
v___x_620_ = lean_usize_shift_left(v___x_619_, v_x_610_);
v___x_621_ = lean_usize_sub(v___x_620_, v___x_619_);
v_i_622_ = lean_usize_land(v_x_609_, v___x_621_);
v___x_623_ = ((size_t)5ULL);
v_shift_624_ = lean_usize_sub(v_x_610_, v___x_623_);
v_v_625_ = lean_array_fget(v_cs_611_, v___x_613_);
v___x_626_ = lean_box(0);
v_xs_x27_627_ = lean_array_fset(v_cs_611_, v___x_613_, v___x_626_);
v___x_628_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_606_, v_k_607_, v_v_625_, v_i_622_, v_shift_624_);
v___x_629_ = lean_array_fset(v_xs_x27_627_, v___x_613_, v___x_628_);
lean_dec(v___x_613_);
if (v_isShared_618_ == 0)
{
lean_ctor_set(v___x_617_, 0, v___x_629_);
v___x_631_ = v___x_617_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_629_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
}
}
else
{
lean_object* v_vs_635_; lean_object* v___x_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v_vs_635_ = lean_ctor_get(v_x_608_, 0);
v___x_636_ = lean_usize_to_nat(v_x_609_);
v___x_637_ = lean_array_get_size(v_vs_635_);
v___x_638_ = lean_nat_dec_lt(v___x_636_, v___x_637_);
if (v___x_638_ == 0)
{
lean_dec(v___x_636_);
lean_dec_ref(v_k_607_);
lean_dec(v_u_606_);
return v_x_608_;
}
else
{
lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_650_; 
lean_inc_ref(v_vs_635_);
v_isSharedCheck_650_ = !lean_is_exclusive(v_x_608_);
if (v_isSharedCheck_650_ == 0)
{
lean_object* v_unused_651_; 
v_unused_651_ = lean_ctor_get(v_x_608_, 0);
lean_dec(v_unused_651_);
v___x_640_ = v_x_608_;
v_isShared_641_ = v_isSharedCheck_650_;
goto v_resetjp_639_;
}
else
{
lean_dec(v_x_608_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_650_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v_v_642_; lean_object* v___x_643_; lean_object* v_xs_x27_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_648_; 
v_v_642_ = lean_array_fget(v_vs_635_, v___x_636_);
v___x_643_ = lean_box(0);
v_xs_x27_644_ = lean_array_fset(v_vs_635_, v___x_636_, v___x_643_);
v___x_645_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_642_, v_u_606_, v_k_607_);
v___x_646_ = lean_array_fset(v_xs_x27_644_, v___x_636_, v___x_645_);
lean_dec(v___x_636_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 0, v___x_646_);
v___x_648_ = v___x_640_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_646_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2___boxed(lean_object* v_u_652_, lean_object* v_k_653_, lean_object* v_x_654_, lean_object* v_x_655_, lean_object* v_x_656_){
_start:
{
size_t v_x_691__boxed_657_; size_t v_x_692__boxed_658_; lean_object* v_res_659_; 
v_x_691__boxed_657_ = lean_unbox_usize(v_x_655_);
lean_dec(v_x_655_);
v_x_692__boxed_658_ = lean_unbox_usize(v_x_656_);
lean_dec(v_x_656_);
v_res_659_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_652_, v_k_653_, v_x_654_, v_x_691__boxed_657_, v_x_692__boxed_658_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(lean_object* v_u_660_, lean_object* v_k_661_, lean_object* v_t_662_, lean_object* v_i_663_){
_start:
{
lean_object* v_root_664_; lean_object* v_tail_665_; lean_object* v_size_666_; size_t v_shift_667_; lean_object* v_tailOff_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_692_; 
v_root_664_ = lean_ctor_get(v_t_662_, 0);
v_tail_665_ = lean_ctor_get(v_t_662_, 1);
v_size_666_ = lean_ctor_get(v_t_662_, 2);
v_shift_667_ = lean_ctor_get_usize(v_t_662_, 4);
v_tailOff_668_ = lean_ctor_get(v_t_662_, 3);
v_isSharedCheck_692_ = !lean_is_exclusive(v_t_662_);
if (v_isSharedCheck_692_ == 0)
{
v___x_670_ = v_t_662_;
v_isShared_671_ = v_isSharedCheck_692_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_tailOff_668_);
lean_inc(v_size_666_);
lean_inc(v_tail_665_);
lean_inc(v_root_664_);
lean_dec(v_t_662_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_692_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
uint8_t v___x_672_; 
v___x_672_ = lean_nat_dec_le(v_tailOff_668_, v_i_663_);
if (v___x_672_ == 0)
{
size_t v___x_673_; lean_object* v___x_674_; lean_object* v___x_676_; 
v___x_673_ = lean_usize_of_nat(v_i_663_);
v___x_674_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1_spec__2(v_u_660_, v_k_661_, v_root_664_, v___x_673_, v_shift_667_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 0, v___x_674_);
v___x_676_ = v___x_670_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_674_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_tail_665_);
lean_ctor_set(v_reuseFailAlloc_677_, 2, v_size_666_);
lean_ctor_set(v_reuseFailAlloc_677_, 3, v_tailOff_668_);
lean_ctor_set_usize(v_reuseFailAlloc_677_, 4, v_shift_667_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; uint8_t v___x_680_; 
v___x_678_ = lean_nat_sub(v_i_663_, v_tailOff_668_);
v___x_679_ = lean_array_get_size(v_tail_665_);
v___x_680_ = lean_nat_dec_lt(v___x_678_, v___x_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_682_; 
lean_dec(v___x_678_);
lean_dec_ref(v_k_661_);
lean_dec(v_u_660_);
if (v_isShared_671_ == 0)
{
v___x_682_ = v___x_670_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_root_664_);
lean_ctor_set(v_reuseFailAlloc_683_, 1, v_tail_665_);
lean_ctor_set(v_reuseFailAlloc_683_, 2, v_size_666_);
lean_ctor_set(v_reuseFailAlloc_683_, 3, v_tailOff_668_);
lean_ctor_set_usize(v_reuseFailAlloc_683_, 4, v_shift_667_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
else
{
lean_object* v_v_684_; lean_object* v___x_685_; lean_object* v_xs_x27_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_690_; 
v_v_684_ = lean_array_fget(v_tail_665_, v___x_678_);
v___x_685_ = lean_box(0);
v_xs_x27_686_ = lean_array_fset(v_tail_665_, v___x_678_, v___x_685_);
v___x_687_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_684_, v_u_660_, v_k_661_);
v___x_688_ = lean_array_fset(v_xs_x27_686_, v___x_678_, v___x_687_);
lean_dec(v___x_678_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 1, v___x_688_);
v___x_690_ = v___x_670_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_root_664_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_size_666_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_tailOff_668_);
lean_ctor_set_usize(v_reuseFailAlloc_691_, 4, v_shift_667_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1___boxed(lean_object* v_u_693_, lean_object* v_k_694_, lean_object* v_t_695_, lean_object* v_i_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_u_693_, v_k_694_, v_t_695_, v_i_696_);
lean_dec(v_i_696_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___lam__0(lean_object* v_u_698_, lean_object* v_k_699_, lean_object* v_v_700_, lean_object* v_s_701_){
_start:
{
lean_object* v_id_702_; lean_object* v_nodes_703_; lean_object* v_nodeMap_704_; lean_object* v_cnstrs_705_; lean_object* v_cnstrsOf_706_; lean_object* v_cnstrPeers_707_; lean_object* v_zero_x3f_708_; lean_object* v_fixed_709_; lean_object* v_sources_710_; lean_object* v_targets_711_; lean_object* v_proofs_712_; lean_object* v_propagate_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_722_; 
v_id_702_ = lean_ctor_get(v_s_701_, 0);
v_nodes_703_ = lean_ctor_get(v_s_701_, 1);
v_nodeMap_704_ = lean_ctor_get(v_s_701_, 2);
v_cnstrs_705_ = lean_ctor_get(v_s_701_, 3);
v_cnstrsOf_706_ = lean_ctor_get(v_s_701_, 4);
v_cnstrPeers_707_ = lean_ctor_get(v_s_701_, 5);
v_zero_x3f_708_ = lean_ctor_get(v_s_701_, 6);
v_fixed_709_ = lean_ctor_get(v_s_701_, 7);
v_sources_710_ = lean_ctor_get(v_s_701_, 8);
v_targets_711_ = lean_ctor_get(v_s_701_, 9);
v_proofs_712_ = lean_ctor_get(v_s_701_, 10);
v_propagate_713_ = lean_ctor_get(v_s_701_, 11);
v_isSharedCheck_722_ = !lean_is_exclusive(v_s_701_);
if (v_isSharedCheck_722_ == 0)
{
v___x_715_ = v_s_701_;
v_isShared_716_ = v_isSharedCheck_722_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_propagate_713_);
lean_inc(v_proofs_712_);
lean_inc(v_targets_711_);
lean_inc(v_sources_710_);
lean_inc(v_fixed_709_);
lean_inc(v_zero_x3f_708_);
lean_inc(v_cnstrPeers_707_);
lean_inc(v_cnstrsOf_706_);
lean_inc(v_cnstrs_705_);
lean_inc(v_nodeMap_704_);
lean_inc(v_nodes_703_);
lean_inc(v_id_702_);
lean_dec(v_s_701_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_722_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
lean_inc_ref(v_k_699_);
lean_inc(v_u_698_);
v___x_717_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_u_698_, v_k_699_, v_sources_710_, v_v_700_);
v___x_718_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__1(v_v_700_, v_k_699_, v_targets_711_, v_u_698_);
lean_dec(v_u_698_);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 9, v___x_718_);
lean_ctor_set(v___x_715_, 8, v___x_717_);
v___x_720_ = v___x_715_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_id_702_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v_nodes_703_);
lean_ctor_set(v_reuseFailAlloc_721_, 2, v_nodeMap_704_);
lean_ctor_set(v_reuseFailAlloc_721_, 3, v_cnstrs_705_);
lean_ctor_set(v_reuseFailAlloc_721_, 4, v_cnstrsOf_706_);
lean_ctor_set(v_reuseFailAlloc_721_, 5, v_cnstrPeers_707_);
lean_ctor_set(v_reuseFailAlloc_721_, 6, v_zero_x3f_708_);
lean_ctor_set(v_reuseFailAlloc_721_, 7, v_fixed_709_);
lean_ctor_set(v_reuseFailAlloc_721_, 8, v___x_717_);
lean_ctor_set(v_reuseFailAlloc_721_, 9, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_721_, 10, v_proofs_712_);
lean_ctor_set(v_reuseFailAlloc_721_, 11, v_propagate_713_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(lean_object* v_u_723_, lean_object* v_v_724_, lean_object* v_k_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v___f_729_; lean_object* v___x_730_; 
v___f_729_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___lam__0), 4, 3);
lean_closure_set(v___f_729_, 0, v_u_723_);
lean_closure_set(v___f_729_, 1, v_k_725_);
lean_closure_set(v___f_729_, 2, v_v_724_);
v___x_730_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_729_, v_a_726_, v_a_727_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg___boxed(lean_object* v_u_731_, lean_object* v_v_732_, lean_object* v_k_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_731_, v_v_732_, v_k_733_, v_a_734_, v_a_735_);
lean_dec(v_a_735_);
lean_dec(v_a_734_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(lean_object* v_u_738_, lean_object* v_v_739_, lean_object* v_k_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v___x_753_; 
v___x_753_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_738_, v_v_739_, v_k_740_, v_a_741_, v_a_742_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___boxed(lean_object* v_u_754_, lean_object* v_v_755_, lean_object* v_k_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist(v_u_754_, v_v_755_, v_k_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_);
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec_ref(v_a_762_);
lean_dec(v_a_761_);
lean_dec_ref(v_a_760_);
lean_dec(v_a_759_);
lean_dec(v_a_758_);
lean_dec(v_a_757_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0(lean_object* v_00_u03b2_770_, lean_object* v_x_771_, lean_object* v_x_772_, lean_object* v_x_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_x_771_, v_x_772_, v_x_773_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0(lean_object* v_00_u03b2_775_, lean_object* v_x_776_, size_t v_x_777_, size_t v_x_778_, lean_object* v_x_779_, lean_object* v_x_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg(v_x_776_, v_x_777_, v_x_778_, v_x_779_, v_x_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___boxed(lean_object* v_00_u03b2_782_, lean_object* v_x_783_, lean_object* v_x_784_, lean_object* v_x_785_, lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
size_t v_x_850__boxed_788_; size_t v_x_851__boxed_789_; lean_object* v_res_790_; 
v_x_850__boxed_788_ = lean_unbox_usize(v_x_784_);
lean_dec(v_x_784_);
v_x_851__boxed_789_ = lean_unbox_usize(v_x_785_);
lean_dec(v_x_785_);
v_res_790_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0(v_00_u03b2_782_, v_x_783_, v_x_850__boxed_788_, v_x_851__boxed_789_, v_x_786_, v_x_787_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_791_, lean_object* v_n_792_, lean_object* v_k_793_, lean_object* v_v_794_){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1___redArg(v_n_792_, v_k_793_, v_v_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_796_, size_t v_depth_797_, lean_object* v_keys_798_, lean_object* v_vals_799_, lean_object* v_heq_800_, lean_object* v_i_801_, lean_object* v_entries_802_){
_start:
{
lean_object* v___x_803_; 
v___x_803_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___redArg(v_depth_797_, v_keys_798_, v_vals_799_, v_i_801_, v_entries_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_804_, lean_object* v_depth_805_, lean_object* v_keys_806_, lean_object* v_vals_807_, lean_object* v_heq_808_, lean_object* v_i_809_, lean_object* v_entries_810_){
_start:
{
size_t v_depth_boxed_811_; lean_object* v_res_812_; 
v_depth_boxed_811_ = lean_unbox_usize(v_depth_805_);
lean_dec(v_depth_805_);
v_res_812_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__2(v_00_u03b2_804_, v_depth_boxed_811_, v_keys_806_, v_vals_807_, v_heq_808_, v_i_809_, v_entries_810_);
lean_dec_ref(v_vals_807_);
lean_dec_ref(v_keys_806_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_813_, lean_object* v_x_814_, lean_object* v_x_815_, lean_object* v_x_816_, lean_object* v_x_817_){
_start:
{
lean_object* v___x_818_; 
v___x_818_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0_spec__1_spec__3___redArg(v_x_814_, v_x_815_, v_x_816_, v_x_817_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(lean_object* v_v_819_, lean_object* v_p_820_, lean_object* v_x_821_, size_t v_x_822_, size_t v_x_823_){
_start:
{
if (lean_obj_tag(v_x_821_) == 0)
{
lean_object* v_cs_824_; size_t v_j_825_; lean_object* v___x_826_; lean_object* v___x_827_; uint8_t v___x_828_; 
v_cs_824_ = lean_ctor_get(v_x_821_, 0);
v_j_825_ = lean_usize_shift_right(v_x_822_, v_x_823_);
v___x_826_ = lean_usize_to_nat(v_j_825_);
v___x_827_ = lean_array_get_size(v_cs_824_);
v___x_828_ = lean_nat_dec_lt(v___x_826_, v___x_827_);
if (v___x_828_ == 0)
{
lean_dec(v___x_826_);
lean_dec_ref(v_p_820_);
lean_dec(v_v_819_);
return v_x_821_;
}
else
{
lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_846_; 
lean_inc_ref(v_cs_824_);
v_isSharedCheck_846_ = !lean_is_exclusive(v_x_821_);
if (v_isSharedCheck_846_ == 0)
{
lean_object* v_unused_847_; 
v_unused_847_ = lean_ctor_get(v_x_821_, 0);
lean_dec(v_unused_847_);
v___x_830_ = v_x_821_;
v_isShared_831_ = v_isSharedCheck_846_;
goto v_resetjp_829_;
}
else
{
lean_dec(v_x_821_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_846_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
size_t v___x_832_; size_t v___x_833_; size_t v___x_834_; size_t v_i_835_; size_t v___x_836_; size_t v_shift_837_; lean_object* v_v_838_; lean_object* v___x_839_; lean_object* v_xs_x27_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_832_ = ((size_t)1ULL);
v___x_833_ = lean_usize_shift_left(v___x_832_, v_x_823_);
v___x_834_ = lean_usize_sub(v___x_833_, v___x_832_);
v_i_835_ = lean_usize_land(v_x_822_, v___x_834_);
v___x_836_ = ((size_t)5ULL);
v_shift_837_ = lean_usize_sub(v_x_823_, v___x_836_);
v_v_838_ = lean_array_fget(v_cs_824_, v___x_826_);
v___x_839_ = lean_box(0);
v_xs_x27_840_ = lean_array_fset(v_cs_824_, v___x_826_, v___x_839_);
v___x_841_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_819_, v_p_820_, v_v_838_, v_i_835_, v_shift_837_);
v___x_842_ = lean_array_fset(v_xs_x27_840_, v___x_826_, v___x_841_);
lean_dec(v___x_826_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 0, v___x_842_);
v___x_844_ = v___x_830_;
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
}
}
else
{
lean_object* v_vs_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v_vs_848_ = lean_ctor_get(v_x_821_, 0);
v___x_849_ = lean_usize_to_nat(v_x_822_);
v___x_850_ = lean_array_get_size(v_vs_848_);
v___x_851_ = lean_nat_dec_lt(v___x_849_, v___x_850_);
if (v___x_851_ == 0)
{
lean_dec(v___x_849_);
lean_dec_ref(v_p_820_);
lean_dec(v_v_819_);
return v_x_821_;
}
else
{
lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_863_; 
lean_inc_ref(v_vs_848_);
v_isSharedCheck_863_ = !lean_is_exclusive(v_x_821_);
if (v_isSharedCheck_863_ == 0)
{
lean_object* v_unused_864_; 
v_unused_864_ = lean_ctor_get(v_x_821_, 0);
lean_dec(v_unused_864_);
v___x_853_ = v_x_821_;
v_isShared_854_ = v_isSharedCheck_863_;
goto v_resetjp_852_;
}
else
{
lean_dec(v_x_821_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_863_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v_v_855_; lean_object* v___x_856_; lean_object* v_xs_x27_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_861_; 
v_v_855_ = lean_array_fget(v_vs_848_, v___x_849_);
v___x_856_ = lean_box(0);
v_xs_x27_857_ = lean_array_fset(v_vs_848_, v___x_849_, v___x_856_);
v___x_858_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_855_, v_v_819_, v_p_820_);
v___x_859_ = lean_array_fset(v_xs_x27_857_, v___x_849_, v___x_858_);
lean_dec(v___x_849_);
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 0, v___x_859_);
v___x_861_ = v___x_853_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v___x_859_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0___boxed(lean_object* v_v_865_, lean_object* v_p_866_, lean_object* v_x_867_, lean_object* v_x_868_, lean_object* v_x_869_){
_start:
{
size_t v_x_149__boxed_870_; size_t v_x_150__boxed_871_; lean_object* v_res_872_; 
v_x_149__boxed_870_ = lean_unbox_usize(v_x_868_);
lean_dec(v_x_868_);
v_x_150__boxed_871_ = lean_unbox_usize(v_x_869_);
lean_dec(v_x_869_);
v_res_872_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_865_, v_p_866_, v_x_867_, v_x_149__boxed_870_, v_x_150__boxed_871_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(lean_object* v_v_873_, lean_object* v_p_874_, lean_object* v_t_875_, lean_object* v_i_876_){
_start:
{
lean_object* v_root_877_; lean_object* v_tail_878_; lean_object* v_size_879_; size_t v_shift_880_; lean_object* v_tailOff_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_905_; 
v_root_877_ = lean_ctor_get(v_t_875_, 0);
v_tail_878_ = lean_ctor_get(v_t_875_, 1);
v_size_879_ = lean_ctor_get(v_t_875_, 2);
v_shift_880_ = lean_ctor_get_usize(v_t_875_, 4);
v_tailOff_881_ = lean_ctor_get(v_t_875_, 3);
v_isSharedCheck_905_ = !lean_is_exclusive(v_t_875_);
if (v_isSharedCheck_905_ == 0)
{
v___x_883_ = v_t_875_;
v_isShared_884_ = v_isSharedCheck_905_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_tailOff_881_);
lean_inc(v_size_879_);
lean_inc(v_tail_878_);
lean_inc(v_root_877_);
lean_dec(v_t_875_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_905_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
uint8_t v___x_885_; 
v___x_885_ = lean_nat_dec_le(v_tailOff_881_, v_i_876_);
if (v___x_885_ == 0)
{
size_t v___x_886_; lean_object* v___x_887_; lean_object* v___x_889_; 
v___x_886_ = lean_usize_of_nat(v_i_876_);
v___x_887_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0_spec__0(v_v_873_, v_p_874_, v_root_877_, v___x_886_, v_shift_880_);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 0, v___x_887_);
v___x_889_ = v___x_883_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_887_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_tail_878_);
lean_ctor_set(v_reuseFailAlloc_890_, 2, v_size_879_);
lean_ctor_set(v_reuseFailAlloc_890_, 3, v_tailOff_881_);
lean_ctor_set_usize(v_reuseFailAlloc_890_, 4, v_shift_880_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
return v___x_889_;
}
}
else
{
lean_object* v___x_891_; lean_object* v___x_892_; uint8_t v___x_893_; 
v___x_891_ = lean_nat_sub(v_i_876_, v_tailOff_881_);
v___x_892_ = lean_array_get_size(v_tail_878_);
v___x_893_ = lean_nat_dec_lt(v___x_891_, v___x_892_);
if (v___x_893_ == 0)
{
lean_object* v___x_895_; 
lean_dec(v___x_891_);
lean_dec_ref(v_p_874_);
lean_dec(v_v_873_);
if (v_isShared_884_ == 0)
{
v___x_895_ = v___x_883_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_root_877_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_tail_878_);
lean_ctor_set(v_reuseFailAlloc_896_, 2, v_size_879_);
lean_ctor_set(v_reuseFailAlloc_896_, 3, v_tailOff_881_);
lean_ctor_set_usize(v_reuseFailAlloc_896_, 4, v_shift_880_);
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
lean_object* v_v_897_; lean_object* v___x_898_; lean_object* v_xs_x27_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_903_; 
v_v_897_ = lean_array_fget(v_tail_878_, v___x_891_);
v___x_898_ = lean_box(0);
v_xs_x27_899_ = lean_array_fset(v_tail_878_, v___x_891_, v___x_898_);
v___x_900_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0___redArg(v_v_897_, v_v_873_, v_p_874_);
v___x_901_ = lean_array_fset(v_xs_x27_899_, v___x_891_, v___x_900_);
lean_dec(v___x_891_);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 1, v___x_901_);
v___x_903_ = v___x_883_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_root_877_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v___x_901_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v_size_879_);
lean_ctor_set(v_reuseFailAlloc_904_, 3, v_tailOff_881_);
lean_ctor_set_usize(v_reuseFailAlloc_904_, 4, v_shift_880_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0___boxed(lean_object* v_v_906_, lean_object* v_p_907_, lean_object* v_t_908_, lean_object* v_i_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(v_v_906_, v_p_907_, v_t_908_, v_i_909_);
lean_dec(v_i_909_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0(lean_object* v_v_911_, lean_object* v_p_912_, lean_object* v_u_913_, lean_object* v_s_914_){
_start:
{
lean_object* v_id_915_; lean_object* v_nodes_916_; lean_object* v_nodeMap_917_; lean_object* v_cnstrs_918_; lean_object* v_cnstrsOf_919_; lean_object* v_cnstrPeers_920_; lean_object* v_zero_x3f_921_; lean_object* v_fixed_922_; lean_object* v_sources_923_; lean_object* v_targets_924_; lean_object* v_proofs_925_; lean_object* v_propagate_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_934_; 
v_id_915_ = lean_ctor_get(v_s_914_, 0);
v_nodes_916_ = lean_ctor_get(v_s_914_, 1);
v_nodeMap_917_ = lean_ctor_get(v_s_914_, 2);
v_cnstrs_918_ = lean_ctor_get(v_s_914_, 3);
v_cnstrsOf_919_ = lean_ctor_get(v_s_914_, 4);
v_cnstrPeers_920_ = lean_ctor_get(v_s_914_, 5);
v_zero_x3f_921_ = lean_ctor_get(v_s_914_, 6);
v_fixed_922_ = lean_ctor_get(v_s_914_, 7);
v_sources_923_ = lean_ctor_get(v_s_914_, 8);
v_targets_924_ = lean_ctor_get(v_s_914_, 9);
v_proofs_925_ = lean_ctor_get(v_s_914_, 10);
v_propagate_926_ = lean_ctor_get(v_s_914_, 11);
v_isSharedCheck_934_ = !lean_is_exclusive(v_s_914_);
if (v_isSharedCheck_934_ == 0)
{
v___x_928_ = v_s_914_;
v_isShared_929_ = v_isSharedCheck_934_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_propagate_926_);
lean_inc(v_proofs_925_);
lean_inc(v_targets_924_);
lean_inc(v_sources_923_);
lean_inc(v_fixed_922_);
lean_inc(v_zero_x3f_921_);
lean_inc(v_cnstrPeers_920_);
lean_inc(v_cnstrsOf_919_);
lean_inc(v_cnstrs_918_);
lean_inc(v_nodeMap_917_);
lean_inc(v_nodes_916_);
lean_inc(v_id_915_);
lean_dec(v_s_914_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_934_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_930_; lean_object* v___x_932_; 
v___x_930_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof_spec__0(v_v_911_, v_p_912_, v_proofs_925_, v_u_913_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 10, v___x_930_);
v___x_932_ = v___x_928_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_id_915_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_nodes_916_);
lean_ctor_set(v_reuseFailAlloc_933_, 2, v_nodeMap_917_);
lean_ctor_set(v_reuseFailAlloc_933_, 3, v_cnstrs_918_);
lean_ctor_set(v_reuseFailAlloc_933_, 4, v_cnstrsOf_919_);
lean_ctor_set(v_reuseFailAlloc_933_, 5, v_cnstrPeers_920_);
lean_ctor_set(v_reuseFailAlloc_933_, 6, v_zero_x3f_921_);
lean_ctor_set(v_reuseFailAlloc_933_, 7, v_fixed_922_);
lean_ctor_set(v_reuseFailAlloc_933_, 8, v_sources_923_);
lean_ctor_set(v_reuseFailAlloc_933_, 9, v_targets_924_);
lean_ctor_set(v_reuseFailAlloc_933_, 10, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_933_, 11, v_propagate_926_);
v___x_932_ = v_reuseFailAlloc_933_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
return v___x_932_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0___boxed(lean_object* v_v_935_, lean_object* v_p_936_, lean_object* v_u_937_, lean_object* v_s_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0(v_v_935_, v_p_936_, v_u_937_, v_s_938_);
lean_dec(v_u_937_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(lean_object* v_u_940_, lean_object* v_v_941_, lean_object* v_p_942_, lean_object* v_a_943_, lean_object* v_a_944_){
_start:
{
lean_object* v___f_946_; lean_object* v___x_947_; 
v___f_946_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_946_, 0, v_v_941_);
lean_closure_set(v___f_946_, 1, v_p_942_);
lean_closure_set(v___f_946_, 2, v_u_940_);
v___x_947_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_946_, v_a_943_, v_a_944_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg___boxed(lean_object* v_u_948_, lean_object* v_v_949_, lean_object* v_p_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_948_, v_v_949_, v_p_950_, v_a_951_, v_a_952_);
lean_dec(v_a_952_);
lean_dec(v_a_951_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(lean_object* v_u_955_, lean_object* v_v_956_, lean_object* v_p_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_955_, v_v_956_, v_p_957_, v_a_958_, v_a_959_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___boxed(lean_object* v_u_971_, lean_object* v_v_972_, lean_object* v_p_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof(v_u_971_, v_v_972_, v_p_973_, v_a_974_, v_a_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_);
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_a_980_);
lean_dec_ref(v_a_979_);
lean_dec(v_a_978_);
lean_dec_ref(v_a_977_);
lean_dec(v_a_976_);
lean_dec(v_a_975_);
lean_dec(v_a_974_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(lean_object* v_u_987_, lean_object* v_v_988_, lean_object* v_k_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_){
_start:
{
lean_object* v___x_994_; 
v___x_994_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_987_, v_v_988_, v_a_990_, v_a_991_, v_a_992_);
if (lean_obj_tag(v___x_994_) == 0)
{
lean_object* v_a_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1014_; 
v_a_995_ = lean_ctor_get(v___x_994_, 0);
v_isSharedCheck_1014_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_997_ = v___x_994_;
v_isShared_998_ = v_isSharedCheck_1014_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_a_995_);
lean_dec(v___x_994_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1014_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
if (lean_obj_tag(v_a_995_) == 1)
{
lean_object* v_val_999_; uint8_t v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1007_; 
v_val_999_ = lean_ctor_get(v_a_995_, 0);
lean_inc(v_val_999_);
lean_dec_ref_known(v_a_995_, 1);
v___x_1000_ = l_Lean_Meta_Grind_Order_Weight_compare(v_k_989_, v_val_999_);
lean_dec(v_val_999_);
v___x_1001_ = lean_box(v___x_1000_);
v___x_1002_ = lean_obj_tag_nat(v___x_1001_);
lean_dec(v___x_1001_);
v___x_1003_ = lean_unsigned_to_nat(0u);
v___x_1004_ = lean_nat_dec_eq(v___x_1002_, v___x_1003_);
v___x_1005_ = lean_box(v___x_1004_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 0, v___x_1005_);
v___x_1007_ = v___x_997_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_1005_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
else
{
uint8_t v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1012_; 
lean_dec(v_a_995_);
v___x_1009_ = 1;
v___x_1010_ = lean_box(v___x_1009_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 0, v___x_1010_);
v___x_1012_ = v___x_997_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v___x_1010_);
v___x_1012_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
return v___x_1012_;
}
}
}
}
else
{
lean_object* v_a_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1022_; 
v_a_1015_ = lean_ctor_get(v___x_994_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_1017_ = v___x_994_;
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_a_1015_);
lean_dec(v___x_994_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1020_; 
if (v_isShared_1018_ == 0)
{
v___x_1020_ = v___x_1017_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v_a_1015_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
return v___x_1020_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg___boxed(lean_object* v_u_1023_, lean_object* v_v_1024_, lean_object* v_k_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_){
_start:
{
lean_object* v_res_1030_; 
v_res_1030_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_1023_, v_v_1024_, v_k_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
lean_dec_ref(v_a_1028_);
lean_dec(v_a_1027_);
lean_dec(v_a_1026_);
lean_dec_ref(v_k_1025_);
lean_dec(v_v_1024_);
lean_dec(v_u_1023_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(lean_object* v_u_1031_, lean_object* v_v_1032_, lean_object* v_k_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
lean_object* v___x_1046_; 
v___x_1046_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_1031_, v_v_1032_, v_k_1033_, v_a_1034_, v_a_1035_, v_a_1043_);
return v___x_1046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___boxed(lean_object* v_u_1047_, lean_object* v_v_1048_, lean_object* v_k_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter(v_u_1047_, v_v_1048_, v_k_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_);
lean_dec(v_a_1060_);
lean_dec_ref(v_a_1059_);
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
lean_dec(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec_ref(v_k_1049_);
lean_dec(v_v_1048_);
lean_dec(v_u_1047_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0(lean_object* v_p_1063_, lean_object* v_s_1064_){
_start:
{
lean_object* v_id_1065_; lean_object* v_nodes_1066_; lean_object* v_nodeMap_1067_; lean_object* v_cnstrs_1068_; lean_object* v_cnstrsOf_1069_; lean_object* v_cnstrPeers_1070_; lean_object* v_zero_x3f_1071_; lean_object* v_fixed_1072_; lean_object* v_sources_1073_; lean_object* v_targets_1074_; lean_object* v_proofs_1075_; lean_object* v_propagate_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1084_; 
v_id_1065_ = lean_ctor_get(v_s_1064_, 0);
v_nodes_1066_ = lean_ctor_get(v_s_1064_, 1);
v_nodeMap_1067_ = lean_ctor_get(v_s_1064_, 2);
v_cnstrs_1068_ = lean_ctor_get(v_s_1064_, 3);
v_cnstrsOf_1069_ = lean_ctor_get(v_s_1064_, 4);
v_cnstrPeers_1070_ = lean_ctor_get(v_s_1064_, 5);
v_zero_x3f_1071_ = lean_ctor_get(v_s_1064_, 6);
v_fixed_1072_ = lean_ctor_get(v_s_1064_, 7);
v_sources_1073_ = lean_ctor_get(v_s_1064_, 8);
v_targets_1074_ = lean_ctor_get(v_s_1064_, 9);
v_proofs_1075_ = lean_ctor_get(v_s_1064_, 10);
v_propagate_1076_ = lean_ctor_get(v_s_1064_, 11);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_s_1064_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1078_ = v_s_1064_;
v_isShared_1079_ = v_isSharedCheck_1084_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_propagate_1076_);
lean_inc(v_proofs_1075_);
lean_inc(v_targets_1074_);
lean_inc(v_sources_1073_);
lean_inc(v_fixed_1072_);
lean_inc(v_zero_x3f_1071_);
lean_inc(v_cnstrPeers_1070_);
lean_inc(v_cnstrsOf_1069_);
lean_inc(v_cnstrs_1068_);
lean_inc(v_nodeMap_1067_);
lean_inc(v_nodes_1066_);
lean_inc(v_id_1065_);
lean_dec(v_s_1064_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1084_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1080_; lean_object* v___x_1082_; 
v___x_1080_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1080_, 0, v_p_1063_);
lean_ctor_set(v___x_1080_, 1, v_propagate_1076_);
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 11, v___x_1080_);
v___x_1082_ = v___x_1078_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v_id_1065_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v_nodes_1066_);
lean_ctor_set(v_reuseFailAlloc_1083_, 2, v_nodeMap_1067_);
lean_ctor_set(v_reuseFailAlloc_1083_, 3, v_cnstrs_1068_);
lean_ctor_set(v_reuseFailAlloc_1083_, 4, v_cnstrsOf_1069_);
lean_ctor_set(v_reuseFailAlloc_1083_, 5, v_cnstrPeers_1070_);
lean_ctor_set(v_reuseFailAlloc_1083_, 6, v_zero_x3f_1071_);
lean_ctor_set(v_reuseFailAlloc_1083_, 7, v_fixed_1072_);
lean_ctor_set(v_reuseFailAlloc_1083_, 8, v_sources_1073_);
lean_ctor_set(v_reuseFailAlloc_1083_, 9, v_targets_1074_);
lean_ctor_set(v_reuseFailAlloc_1083_, 10, v_proofs_1075_);
lean_ctor_set(v_reuseFailAlloc_1083_, 11, v___x_1080_);
v___x_1082_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
return v___x_1082_;
}
}
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1085_; double v___x_1086_; 
v___x_1085_ = lean_unsigned_to_nat(0u);
v___x_1086_ = lean_float_of_nat(v___x_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(lean_object* v_cls_1090_, lean_object* v_msg_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_ref_1097_; lean_object* v___x_1098_; lean_object* v_a_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1144_; 
v_ref_1097_ = lean_ctor_get(v___y_1094_, 2);
v___x_1098_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist_spec__0_spec__0(v_msg_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
v_a_1099_ = lean_ctor_get(v___x_1098_, 0);
v_isSharedCheck_1144_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1144_ == 0)
{
v___x_1101_ = v___x_1098_;
v_isShared_1102_ = v_isSharedCheck_1144_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_a_1099_);
lean_dec(v___x_1098_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1144_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1103_; lean_object* v_traceState_1104_; lean_object* v_env_1105_; lean_object* v_nextMacroScope_1106_; lean_object* v_ngen_1107_; lean_object* v_auxDeclNGen_1108_; lean_object* v_cache_1109_; lean_object* v_recordedDeps_1110_; lean_object* v_messages_1111_; lean_object* v_infoState_1112_; lean_object* v_snapshotTasks_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1143_; 
v___x_1103_ = lean_st_ref_take(v___y_1095_);
v_traceState_1104_ = lean_ctor_get(v___x_1103_, 4);
v_env_1105_ = lean_ctor_get(v___x_1103_, 0);
v_nextMacroScope_1106_ = lean_ctor_get(v___x_1103_, 1);
v_ngen_1107_ = lean_ctor_get(v___x_1103_, 2);
v_auxDeclNGen_1108_ = lean_ctor_get(v___x_1103_, 3);
v_cache_1109_ = lean_ctor_get(v___x_1103_, 5);
v_recordedDeps_1110_ = lean_ctor_get(v___x_1103_, 6);
v_messages_1111_ = lean_ctor_get(v___x_1103_, 7);
v_infoState_1112_ = lean_ctor_get(v___x_1103_, 8);
v_snapshotTasks_1113_ = lean_ctor_get(v___x_1103_, 9);
v_isSharedCheck_1143_ = !lean_is_exclusive(v___x_1103_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1115_ = v___x_1103_;
v_isShared_1116_ = v_isSharedCheck_1143_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_snapshotTasks_1113_);
lean_inc(v_infoState_1112_);
lean_inc(v_messages_1111_);
lean_inc(v_recordedDeps_1110_);
lean_inc(v_cache_1109_);
lean_inc(v_traceState_1104_);
lean_inc(v_auxDeclNGen_1108_);
lean_inc(v_ngen_1107_);
lean_inc(v_nextMacroScope_1106_);
lean_inc(v_env_1105_);
lean_dec(v___x_1103_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1143_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
uint64_t v_tid_1117_; lean_object* v_traces_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1142_; 
v_tid_1117_ = lean_ctor_get_uint64(v_traceState_1104_, sizeof(void*)*1);
v_traces_1118_ = lean_ctor_get(v_traceState_1104_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_traceState_1104_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1120_ = v_traceState_1104_;
v_isShared_1121_ = v_isSharedCheck_1142_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_traces_1118_);
lean_dec(v_traceState_1104_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1142_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; double v___x_1124_; uint8_t v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1133_; 
v___x_1122_ = lean_box(0);
v___x_1123_ = lean_box(0);
v___x_1124_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__0);
v___x_1125_ = 0;
v___x_1126_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__1));
v___x_1127_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1127_, 0, v_cls_1090_);
lean_ctor_set(v___x_1127_, 1, v___x_1123_);
lean_ctor_set(v___x_1127_, 2, v___x_1126_);
lean_ctor_set_float(v___x_1127_, sizeof(void*)*3, v___x_1124_);
lean_ctor_set_float(v___x_1127_, sizeof(void*)*3 + 8, v___x_1124_);
lean_ctor_set_uint8(v___x_1127_, sizeof(void*)*3 + 16, v___x_1125_);
v___x_1128_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___closed__2));
v___x_1129_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1127_);
lean_ctor_set(v___x_1129_, 1, v_a_1099_);
lean_ctor_set(v___x_1129_, 2, v___x_1128_);
lean_inc(v_ref_1097_);
v___x_1130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1130_, 0, v_ref_1097_);
lean_ctor_set(v___x_1130_, 1, v___x_1129_);
v___x_1131_ = l_Lean_PersistentArray_push___redArg(v_traces_1118_, v___x_1130_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 0, v___x_1131_);
v___x_1133_ = v___x_1120_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v___x_1131_);
lean_ctor_set_uint64(v_reuseFailAlloc_1141_, sizeof(void*)*1, v_tid_1117_);
v___x_1133_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
lean_object* v___x_1135_; 
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 4, v___x_1133_);
v___x_1135_ = v___x_1115_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_env_1105_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v_nextMacroScope_1106_);
lean_ctor_set(v_reuseFailAlloc_1140_, 2, v_ngen_1107_);
lean_ctor_set(v_reuseFailAlloc_1140_, 3, v_auxDeclNGen_1108_);
lean_ctor_set(v_reuseFailAlloc_1140_, 4, v___x_1133_);
lean_ctor_set(v_reuseFailAlloc_1140_, 5, v_cache_1109_);
lean_ctor_set(v_reuseFailAlloc_1140_, 6, v_recordedDeps_1110_);
lean_ctor_set(v_reuseFailAlloc_1140_, 7, v_messages_1111_);
lean_ctor_set(v_reuseFailAlloc_1140_, 8, v_infoState_1112_);
lean_ctor_set(v_reuseFailAlloc_1140_, 9, v_snapshotTasks_1113_);
v___x_1135_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
lean_object* v___x_1136_; lean_object* v___x_1138_; 
v___x_1136_ = lean_st_ref_put(v___y_1095_, v___x_1135_);
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 0, v___x_1122_);
v___x_1138_ = v___x_1101_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1122_);
v___x_1138_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
return v___x_1138_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg___boxed(lean_object* v_cls_1145_, lean_object* v_msg_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1145_, v_msg_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec_ref(v___y_1147_);
return v_res_1152_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7(void){
_start:
{
lean_object* v_cls_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v_cls_1165_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4));
v___x_1166_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_1167_ = l_Lean_Name_append(v___x_1166_, v_cls_1165_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(lean_object* v_p_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_){
_start:
{
lean_object* v_toCold_1181_; lean_object* v_options_1182_; lean_object* v_inheritedTraceOptions_1183_; uint8_t v_hasTrace_1184_; lean_object* v___f_1185_; 
v_toCold_1181_ = lean_ctor_get(v_a_1178_, 0);
v_options_1182_ = lean_ctor_get(v_toCold_1181_, 2);
v_inheritedTraceOptions_1183_ = lean_ctor_get(v_toCold_1181_, 11);
v_hasTrace_1184_ = lean_ctor_get_uint8(v_options_1182_, sizeof(void*)*1);
lean_inc_ref(v_p_1168_);
v___f_1185_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___lam__0), 2, 1);
lean_closure_set(v___f_1185_, 0, v_p_1168_);
if (v_hasTrace_1184_ == 0)
{
lean_object* v___x_1186_; 
lean_dec_ref(v_p_1168_);
v___x_1186_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1185_, v_a_1169_, v_a_1170_);
return v___x_1186_;
}
else
{
lean_object* v_cls_1187_; lean_object* v___x_1188_; uint8_t v___x_1189_; 
v_cls_1187_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__4));
v___x_1188_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__7);
v___x_1189_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1183_, v_options_1182_, v___x_1188_);
if (v___x_1189_ == 0)
{
lean_object* v___x_1190_; 
lean_dec_ref(v_p_1168_);
v___x_1190_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1185_, v_a_1169_, v_a_1170_);
return v___x_1190_;
}
else
{
lean_object* v___x_1191_; 
v___x_1191_ = l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(v_p_1168_, v_a_1169_, v_a_1170_, v_a_1178_);
if (lean_obj_tag(v___x_1191_) == 0)
{
lean_object* v_a_1192_; lean_object* v___x_1193_; 
v_a_1192_ = lean_ctor_get(v___x_1191_, 0);
lean_inc(v_a_1192_);
lean_dec_ref_known(v___x_1191_, 1);
v___x_1193_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1187_, v_a_1192_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_);
if (lean_obj_tag(v___x_1193_) == 0)
{
lean_object* v___x_1194_; 
lean_dec_ref_known(v___x_1193_, 1);
v___x_1194_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_1185_, v_a_1169_, v_a_1170_);
return v___x_1194_;
}
else
{
lean_dec_ref(v___f_1185_);
return v___x_1193_;
}
}
else
{
lean_object* v_a_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1202_; 
lean_dec_ref(v___f_1185_);
v_a_1195_ = lean_ctor_get(v___x_1191_, 0);
v_isSharedCheck_1202_ = !lean_is_exclusive(v___x_1191_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1197_ = v___x_1191_;
v_isShared_1198_ = v_isSharedCheck_1202_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_a_1195_);
lean_dec(v___x_1191_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1202_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1200_; 
if (v_isShared_1198_ == 0)
{
v___x_1200_ = v___x_1197_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v_a_1195_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___boxed(lean_object* v_p_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v_p_1203_, v_a_1204_, v_a_1205_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_);
lean_dec(v_a_1214_);
lean_dec_ref(v_a_1213_);
lean_dec(v_a_1212_);
lean_dec_ref(v_a_1211_);
lean_dec(v_a_1210_);
lean_dec_ref(v_a_1209_);
lean_dec(v_a_1208_);
lean_dec_ref(v_a_1207_);
lean_dec(v_a_1206_);
lean_dec(v_a_1205_);
lean_dec(v_a_1204_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(lean_object* v_cls_1217_, lean_object* v_msg_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_1217_, v_msg_1218_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___boxed(lean_object* v_cls_1232_, lean_object* v_msg_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0(v_cls_1232_, v_msg_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_);
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec_ref(v___y_1239_);
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec(v___y_1234_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1247_, lean_object* v_vals_1248_, lean_object* v_i_1249_, lean_object* v_k_1250_){
_start:
{
lean_object* v___x_1251_; uint8_t v___x_1252_; 
v___x_1251_ = lean_array_get_size(v_keys_1247_);
v___x_1252_ = lean_nat_dec_lt(v_i_1249_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; 
lean_dec(v_i_1249_);
v___x_1253_ = lean_box(0);
return v___x_1253_;
}
else
{
lean_object* v_k_x27_1254_; size_t v___x_1255_; size_t v___x_1256_; uint8_t v___x_1257_; 
v_k_x27_1254_ = lean_array_fget_borrowed(v_keys_1247_, v_i_1249_);
v___x_1255_ = lean_ptr_addr(v_k_1250_);
v___x_1256_ = lean_ptr_addr(v_k_x27_1254_);
v___x_1257_ = lean_usize_dec_eq(v___x_1255_, v___x_1256_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = lean_unsigned_to_nat(1u);
v___x_1259_ = lean_nat_add(v_i_1249_, v___x_1258_);
lean_dec(v_i_1249_);
v_i_1249_ = v___x_1259_;
goto _start;
}
else
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1261_ = lean_array_fget_borrowed(v_vals_1248_, v_i_1249_);
lean_dec(v_i_1249_);
lean_inc(v___x_1261_);
v___x_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
return v___x_1262_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1263_, lean_object* v_vals_1264_, lean_object* v_i_1265_, lean_object* v_k_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1263_, v_vals_1264_, v_i_1265_, v_k_1266_);
lean_dec_ref(v_k_1266_);
lean_dec_ref(v_vals_1264_);
lean_dec_ref(v_keys_1263_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(lean_object* v_x_1268_, size_t v_x_1269_, lean_object* v_x_1270_){
_start:
{
if (lean_obj_tag(v_x_1268_) == 0)
{
lean_object* v_es_1271_; lean_object* v___x_1272_; size_t v___x_1273_; size_t v___x_1274_; lean_object* v_j_1275_; lean_object* v___x_1276_; 
v_es_1271_ = lean_ctor_get(v_x_1268_, 0);
v___x_1272_ = lean_box(2);
v___x_1273_ = ((size_t)31ULL);
v___x_1274_ = lean_usize_land(v_x_1269_, v___x_1273_);
v_j_1275_ = lean_usize_to_nat(v___x_1274_);
v___x_1276_ = lean_array_get_borrowed(v___x_1272_, v_es_1271_, v_j_1275_);
lean_dec(v_j_1275_);
switch(lean_obj_tag(v___x_1276_))
{
case 0:
{
lean_object* v_key_1277_; lean_object* v_val_1278_; size_t v___x_1279_; size_t v___x_1280_; uint8_t v___x_1281_; 
v_key_1277_ = lean_ctor_get(v___x_1276_, 0);
v_val_1278_ = lean_ctor_get(v___x_1276_, 1);
v___x_1279_ = lean_ptr_addr(v_x_1270_);
v___x_1280_ = lean_ptr_addr(v_key_1277_);
v___x_1281_ = lean_usize_dec_eq(v___x_1279_, v___x_1280_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; 
v___x_1282_ = lean_box(0);
return v___x_1282_;
}
else
{
lean_object* v___x_1283_; 
lean_inc(v_val_1278_);
v___x_1283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1283_, 0, v_val_1278_);
return v___x_1283_;
}
}
case 1:
{
lean_object* v_node_1284_; size_t v___x_1285_; size_t v___x_1286_; 
v_node_1284_ = lean_ctor_get(v___x_1276_, 0);
v___x_1285_ = ((size_t)5ULL);
v___x_1286_ = lean_usize_shift_right(v_x_1269_, v___x_1285_);
v_x_1268_ = v_node_1284_;
v_x_1269_ = v___x_1286_;
goto _start;
}
default: 
{
lean_object* v___x_1288_; 
v___x_1288_ = lean_box(0);
return v___x_1288_;
}
}
}
else
{
lean_object* v_ks_1289_; lean_object* v_vs_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v_ks_1289_ = lean_ctor_get(v_x_1268_, 0);
v_vs_1290_ = lean_ctor_get(v_x_1268_, 1);
v___x_1291_ = lean_unsigned_to_nat(0u);
v___x_1292_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_ks_1289_, v_vs_1290_, v___x_1291_, v_x_1270_);
return v___x_1292_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg___boxed(lean_object* v_x_1293_, lean_object* v_x_1294_, lean_object* v_x_1295_){
_start:
{
size_t v_x_12478__boxed_1296_; lean_object* v_res_1297_; 
v_x_12478__boxed_1296_ = lean_unbox_usize(v_x_1294_);
lean_dec(v_x_1294_);
v_res_1297_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1293_, v_x_12478__boxed_1296_, v_x_1295_);
lean_dec_ref(v_x_1295_);
lean_dec_ref(v_x_1293_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(lean_object* v_x_1298_, lean_object* v_x_1299_){
_start:
{
size_t v___x_1300_; size_t v___x_1301_; size_t v___x_1302_; uint64_t v___x_1303_; size_t v___x_1304_; lean_object* v___x_1305_; 
v___x_1300_ = lean_ptr_addr(v_x_1299_);
v___x_1301_ = ((size_t)3ULL);
v___x_1302_ = lean_usize_shift_right(v___x_1300_, v___x_1301_);
v___x_1303_ = lean_usize_to_uint64(v___x_1302_);
v___x_1304_ = lean_uint64_to_usize(v___x_1303_);
v___x_1305_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1298_, v___x_1304_, v_x_1299_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg___boxed(lean_object* v_x_1306_, lean_object* v_x_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1306_, v_x_1307_);
lean_dec_ref(v_x_1307_);
lean_dec_ref(v_x_1306_);
return v_res_1308_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5(void){
_start:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1318_ = lean_box(0);
v___x_1319_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqTrue___closed__4));
v___x_1320_ = l_Lean_mkConst(v___x_1319_, v___x_1318_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue(lean_object* v_c_1321_, lean_object* v_e_1322_, lean_object* v_u_1323_, lean_object* v_v_1324_, lean_object* v_k_x27_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v_h_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___x_1366_; 
v___x_1366_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1323_, v_v_1324_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
if (lean_obj_tag(v___x_1366_) == 0)
{
lean_object* v_a_1367_; lean_object* v___x_1368_; 
v_a_1367_ = lean_ctor_get(v___x_1366_, 0);
lean_inc(v_a_1367_);
lean_dec_ref_known(v___x_1366_, 1);
v___x_1368_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1323_, v_v_1324_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
if (lean_obj_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; lean_object* v___x_1370_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1368_, 1);
v___x_1370_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1323_, v_a_1326_, v_a_1327_, v_a_1335_);
if (lean_obj_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; lean_object* v___x_1372_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_a_1371_);
lean_dec_ref_known(v___x_1370_, 1);
v___x_1372_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1324_, v_a_1326_, v_a_1327_, v_a_1335_);
if (lean_obj_tag(v___x_1372_) == 0)
{
lean_object* v_a_1373_; lean_object* v___x_1374_; 
v_a_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc(v_a_1373_);
lean_dec_ref_known(v___x_1372_, 1);
v___x_1374_ = l_Lean_Meta_Grind_Order_mkPropagateEqTrueProof(v_a_1371_, v_a_1373_, v_a_1367_, v_a_1369_, v_k_x27_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
lean_dec(v_a_1367_);
if (lean_obj_tag(v___x_1374_) == 0)
{
lean_object* v_h_x3f_1375_; 
v_h_x3f_1375_ = lean_ctor_get(v_c_1321_, 4);
lean_inc(v_h_x3f_1375_);
if (lean_obj_tag(v_h_x3f_1375_) == 1)
{
lean_object* v_a_1376_; lean_object* v_e_1377_; lean_object* v_val_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v_a_1376_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_a_1376_);
lean_dec_ref_known(v___x_1374_, 1);
v_e_1377_ = lean_ctor_get(v_c_1321_, 3);
lean_inc_ref(v_e_1377_);
lean_dec_ref(v_c_1321_);
v_val_1378_ = lean_ctor_get(v_h_x3f_1375_, 0);
lean_inc(v_val_1378_);
lean_dec_ref_known(v_h_x3f_1375_, 1);
v___x_1379_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1322_);
v___x_1380_ = l_Lean_mkApp4(v___x_1379_, v_e_1322_, v_e_1377_, v_val_1378_, v_a_1376_);
v_h_1339_ = v___x_1380_;
v___y_1340_ = v_a_1327_;
v___y_1341_ = v_a_1329_;
v___y_1342_ = v_a_1331_;
v___y_1343_ = v_a_1333_;
v___y_1344_ = v_a_1334_;
v___y_1345_ = v_a_1335_;
v___y_1346_ = v_a_1336_;
goto v___jp_1338_;
}
else
{
lean_object* v_a_1381_; 
lean_dec(v_h_x3f_1375_);
lean_dec_ref(v_c_1321_);
v_a_1381_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_a_1381_);
lean_dec_ref_known(v___x_1374_, 1);
v_h_1339_ = v_a_1381_;
v___y_1340_ = v_a_1327_;
v___y_1341_ = v_a_1329_;
v___y_1342_ = v_a_1331_;
v___y_1343_ = v_a_1333_;
v___y_1344_ = v_a_1334_;
v___y_1345_ = v_a_1335_;
v___y_1346_ = v_a_1336_;
goto v___jp_1338_;
}
}
else
{
lean_object* v_a_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1389_; 
lean_dec_ref(v_e_1322_);
lean_dec_ref(v_c_1321_);
v_a_1382_ = lean_ctor_get(v___x_1374_, 0);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1374_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1384_ = v___x_1374_;
v_isShared_1385_ = v_isSharedCheck_1389_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_a_1382_);
lean_dec(v___x_1374_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1389_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v___x_1387_; 
if (v_isShared_1385_ == 0)
{
v___x_1387_ = v___x_1384_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v_a_1382_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
}
else
{
lean_object* v_a_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1397_; 
lean_dec(v_a_1371_);
lean_dec(v_a_1369_);
lean_dec(v_a_1367_);
lean_dec_ref(v_e_1322_);
lean_dec_ref(v_c_1321_);
v_a_1390_ = lean_ctor_get(v___x_1372_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___x_1372_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1392_ = v___x_1372_;
v_isShared_1393_ = v_isSharedCheck_1397_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_a_1390_);
lean_dec(v___x_1372_);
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
lean_dec(v_a_1369_);
lean_dec(v_a_1367_);
lean_dec_ref(v_e_1322_);
lean_dec_ref(v_c_1321_);
v_a_1398_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1405_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1400_ = v___x_1370_;
v_isShared_1401_ = v_isSharedCheck_1405_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_a_1398_);
lean_dec(v___x_1370_);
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
lean_dec(v_a_1367_);
lean_dec_ref(v_e_1322_);
lean_dec_ref(v_c_1321_);
v_a_1406_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1408_ = v___x_1368_;
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1368_);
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
lean_dec_ref(v_e_1322_);
lean_dec_ref(v_c_1321_);
v_a_1414_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1416_ = v___x_1366_;
v_isShared_1417_ = v_isSharedCheck_1421_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_a_1414_);
lean_dec(v___x_1366_);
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
v___jp_1338_:
{
lean_object* v___x_1347_; 
v___x_1347_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1340_, v___y_1345_);
if (lean_obj_tag(v___x_1347_) == 0)
{
lean_object* v_a_1348_; lean_object* v_termMapInv_1349_; lean_object* v___x_1350_; 
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
lean_inc(v_a_1348_);
lean_dec_ref_known(v___x_1347_, 1);
v_termMapInv_1349_ = lean_ctor_get(v_a_1348_, 4);
lean_inc_ref(v_termMapInv_1349_);
lean_dec(v_a_1348_);
v___x_1350_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1349_, v_e_1322_);
lean_dec_ref(v_termMapInv_1349_);
if (lean_obj_tag(v___x_1350_) == 1)
{
lean_object* v_val_1351_; lean_object* v_fst_1352_; lean_object* v_snd_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v_val_1351_ = lean_ctor_get(v___x_1350_, 0);
lean_inc(v_val_1351_);
lean_dec_ref_known(v___x_1350_, 1);
v_fst_1352_ = lean_ctor_get(v_val_1351_, 0);
lean_inc_n(v_fst_1352_, 2);
v_snd_1353_ = lean_ctor_get(v_val_1351_, 1);
lean_inc(v_snd_1353_);
lean_dec(v_val_1351_);
v___x_1354_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1355_ = l_Lean_mkApp4(v___x_1354_, v_fst_1352_, v_e_1322_, v_snd_1353_, v_h_1339_);
v___x_1356_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1352_, v___x_1355_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1356_;
}
else
{
lean_object* v___x_1357_; 
lean_dec(v___x_1350_);
v___x_1357_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1322_, v_h_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1357_;
}
}
else
{
lean_object* v_a_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1365_; 
lean_dec_ref(v_h_1339_);
lean_dec_ref(v_e_1322_);
v_a_1358_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1365_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1365_ == 0)
{
v___x_1360_ = v___x_1347_;
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_a_1358_);
lean_dec(v___x_1347_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1363_; 
if (v_isShared_1361_ == 0)
{
v___x_1363_ = v___x_1360_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_a_1358_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqTrue___boxed(lean_object** _args){
lean_object* v_c_1422_ = _args[0];
lean_object* v_e_1423_ = _args[1];
lean_object* v_u_1424_ = _args[2];
lean_object* v_v_1425_ = _args[3];
lean_object* v_k_x27_1426_ = _args[4];
lean_object* v_a_1427_ = _args[5];
lean_object* v_a_1428_ = _args[6];
lean_object* v_a_1429_ = _args[7];
lean_object* v_a_1430_ = _args[8];
lean_object* v_a_1431_ = _args[9];
lean_object* v_a_1432_ = _args[10];
lean_object* v_a_1433_ = _args[11];
lean_object* v_a_1434_ = _args[12];
lean_object* v_a_1435_ = _args[13];
lean_object* v_a_1436_ = _args[14];
lean_object* v_a_1437_ = _args[15];
lean_object* v_a_1438_ = _args[16];
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1422_, v_e_1423_, v_u_1424_, v_v_1425_, v_k_x27_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_);
lean_dec(v_a_1437_);
lean_dec_ref(v_a_1436_);
lean_dec(v_a_1435_);
lean_dec_ref(v_a_1434_);
lean_dec(v_a_1433_);
lean_dec_ref(v_a_1432_);
lean_dec(v_a_1431_);
lean_dec_ref(v_a_1430_);
lean_dec(v_a_1429_);
lean_dec(v_a_1428_);
lean_dec(v_a_1427_);
lean_dec_ref(v_k_x27_1426_);
lean_dec(v_v_1425_);
lean_dec(v_u_1424_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(lean_object* v_00_u03b2_1440_, lean_object* v_x_1441_, lean_object* v_x_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_x_1441_, v_x_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___boxed(lean_object* v_00_u03b2_1444_, lean_object* v_x_1445_, lean_object* v_x_1446_){
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0(v_00_u03b2_1444_, v_x_1445_, v_x_1446_);
lean_dec_ref(v_x_1446_);
lean_dec_ref(v_x_1445_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(lean_object* v_00_u03b2_1448_, lean_object* v_x_1449_, size_t v_x_1450_, lean_object* v_x_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___redArg(v_x_1449_, v_x_1450_, v_x_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1453_, lean_object* v_x_1454_, lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
size_t v_x_12766__boxed_1457_; lean_object* v_res_1458_; 
v_x_12766__boxed_1457_ = lean_unbox_usize(v_x_1455_);
lean_dec(v_x_1455_);
v_res_1458_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0(v_00_u03b2_1453_, v_x_1454_, v_x_12766__boxed_1457_, v_x_1456_);
lean_dec_ref(v_x_1456_);
lean_dec_ref(v_x_1454_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1459_, lean_object* v_keys_1460_, lean_object* v_vals_1461_, lean_object* v_heq_1462_, lean_object* v_i_1463_, lean_object* v_k_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___redArg(v_keys_1460_, v_vals_1461_, v_i_1463_, v_k_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1466_, lean_object* v_keys_1467_, lean_object* v_vals_1468_, lean_object* v_heq_1469_, lean_object* v_i_1470_, lean_object* v_k_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0_spec__0_spec__1(v_00_u03b2_1466_, v_keys_1467_, v_vals_1468_, v_heq_1469_, v_i_1470_, v_k_1471_);
lean_dec_ref(v_k_1471_);
lean_dec_ref(v_vals_1468_);
lean_dec_ref(v_keys_1467_);
return v_res_1472_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(lean_object* v_msg_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
lean_object* v___x_1486_; lean_object* v___f_1487_; lean_object* v___x_5398__overap_1488_; lean_object* v___x_1489_; 
v___x_1486_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath_spec__0___closed__0);
v___f_1487_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1487_, 0, v___x_1486_);
v___x_5398__overap_1488_ = lean_panic_fn_borrowed(v___f_1487_, v_msg_1473_);
lean_dec_ref(v___f_1487_);
lean_inc(v___y_1484_);
lean_inc_ref(v___y_1483_);
lean_inc(v___y_1482_);
lean_inc_ref(v___y_1481_);
lean_inc(v___y_1480_);
lean_inc_ref(v___y_1479_);
lean_inc(v___y_1478_);
lean_inc_ref(v___y_1477_);
lean_inc(v___y_1476_);
lean_inc(v___y_1475_);
lean_inc(v___y_1474_);
v___x_1489_ = lean_apply_12(v___x_5398__overap_1488_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, lean_box(0));
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0___boxed(lean_object* v_msg_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v_msg_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_);
lean_dec(v___y_1501_);
lean_dec_ref(v___y_1500_);
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec(v___y_1492_);
lean_dec(v___y_1491_);
return v_res_1503_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2(void){
_start:
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1506_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1507_ = lean_unsigned_to_nat(2u);
v___x_1508_ = lean_unsigned_to_nat(91u);
v___x_1509_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__0));
v___x_1510_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1511_ = l_mkPanicMessageWithDecl(v___x_1510_, v___x_1509_, v___x_1508_, v___x_1507_, v___x_1506_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue(lean_object* v_c_1512_, lean_object* v_e_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_){
_start:
{
lean_object* v_h_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v_u_1554_; lean_object* v_v_1555_; lean_object* v_e_1556_; lean_object* v_h_x3f_1557_; lean_object* v___x_1558_; 
v_u_1554_ = lean_ctor_get(v_c_1512_, 0);
v_v_1555_ = lean_ctor_get(v_c_1512_, 1);
v_e_1556_ = lean_ctor_get(v_c_1512_, 3);
lean_inc_ref(v_e_1556_);
v_h_x3f_1557_ = lean_ctor_get(v_c_1512_, 4);
lean_inc(v_h_x3f_1557_);
v___x_1558_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1554_, v_a_1514_, v_a_1515_, v_a_1523_);
if (lean_obj_tag(v___x_1558_) == 0)
{
lean_object* v_a_1559_; uint8_t v___x_1560_; 
v_a_1559_ = lean_ctor_get(v___x_1558_, 0);
lean_inc(v_a_1559_);
lean_dec_ref_known(v___x_1558_, 1);
v___x_1560_ = lean_nat_dec_eq(v_u_1554_, v_v_1555_);
if (v___x_1560_ == 0)
{
lean_object* v___x_1561_; lean_object* v___x_1562_; 
lean_dec(v_a_1559_);
lean_dec(v_h_x3f_1557_);
lean_dec_ref(v_e_1556_);
lean_dec_ref(v_e_1513_);
lean_dec_ref(v_c_1512_);
v___x_1561_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2, &l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__2);
v___x_1562_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1561_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_);
return v___x_1562_;
}
else
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1563_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1512_);
lean_dec_ref(v_c_1512_);
v___x_1564_ = l_Lean_Meta_Grind_Order_mkPropagateSelfEqTrueProof(v_a_1559_, v___x_1563_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_);
lean_dec_ref(v___x_1563_);
if (lean_obj_tag(v___x_1564_) == 0)
{
if (lean_obj_tag(v_h_x3f_1557_) == 1)
{
lean_object* v_a_1565_; lean_object* v_val_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v_a_1565_ = lean_ctor_get(v___x_1564_, 0);
lean_inc(v_a_1565_);
lean_dec_ref_known(v___x_1564_, 1);
v_val_1566_ = lean_ctor_get(v_h_x3f_1557_, 0);
lean_inc(v_val_1566_);
lean_dec_ref_known(v_h_x3f_1557_, 1);
v___x_1567_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
lean_inc_ref(v_e_1513_);
v___x_1568_ = l_Lean_mkApp4(v___x_1567_, v_e_1513_, v_e_1556_, v_val_1566_, v_a_1565_);
v_h_1527_ = v___x_1568_;
v___y_1528_ = v_a_1515_;
v___y_1529_ = v_a_1517_;
v___y_1530_ = v_a_1519_;
v___y_1531_ = v_a_1521_;
v___y_1532_ = v_a_1522_;
v___y_1533_ = v_a_1523_;
v___y_1534_ = v_a_1524_;
goto v___jp_1526_;
}
else
{
lean_object* v_a_1569_; 
lean_dec(v_h_x3f_1557_);
lean_dec_ref(v_e_1556_);
v_a_1569_ = lean_ctor_get(v___x_1564_, 0);
lean_inc(v_a_1569_);
lean_dec_ref_known(v___x_1564_, 1);
v_h_1527_ = v_a_1569_;
v___y_1528_ = v_a_1515_;
v___y_1529_ = v_a_1517_;
v___y_1530_ = v_a_1519_;
v___y_1531_ = v_a_1521_;
v___y_1532_ = v_a_1522_;
v___y_1533_ = v_a_1523_;
v___y_1534_ = v_a_1524_;
goto v___jp_1526_;
}
}
else
{
lean_object* v_a_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1577_; 
lean_dec(v_h_x3f_1557_);
lean_dec_ref(v_e_1556_);
lean_dec_ref(v_e_1513_);
v_a_1570_ = lean_ctor_get(v___x_1564_, 0);
v_isSharedCheck_1577_ = !lean_is_exclusive(v___x_1564_);
if (v_isSharedCheck_1577_ == 0)
{
v___x_1572_ = v___x_1564_;
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_a_1570_);
lean_dec(v___x_1564_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
if (v_isShared_1573_ == 0)
{
v___x_1575_ = v___x_1572_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_a_1570_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
}
}
else
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1585_; 
lean_dec(v_h_x3f_1557_);
lean_dec_ref(v_e_1556_);
lean_dec_ref(v_e_1513_);
lean_dec_ref(v_c_1512_);
v_a_1578_ = lean_ctor_get(v___x_1558_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1580_ = v___x_1558_;
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1558_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1583_; 
if (v_isShared_1581_ == 0)
{
v___x_1583_ = v___x_1580_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_a_1578_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
}
v___jp_1526_:
{
lean_object* v___x_1535_; 
v___x_1535_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1528_, v___y_1533_);
if (lean_obj_tag(v___x_1535_) == 0)
{
lean_object* v_a_1536_; lean_object* v_termMapInv_1537_; lean_object* v___x_1538_; 
v_a_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc(v_a_1536_);
lean_dec_ref_known(v___x_1535_, 1);
v_termMapInv_1537_ = lean_ctor_get(v_a_1536_, 4);
lean_inc_ref(v_termMapInv_1537_);
lean_dec(v_a_1536_);
v___x_1538_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1537_, v_e_1513_);
lean_dec_ref(v_termMapInv_1537_);
if (lean_obj_tag(v___x_1538_) == 1)
{
lean_object* v_val_1539_; lean_object* v_fst_1540_; lean_object* v_snd_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; 
v_val_1539_ = lean_ctor_get(v___x_1538_, 0);
lean_inc(v_val_1539_);
lean_dec_ref_known(v___x_1538_, 1);
v_fst_1540_ = lean_ctor_get(v_val_1539_, 0);
lean_inc_n(v_fst_1540_, 2);
v_snd_1541_ = lean_ctor_get(v_val_1539_, 1);
lean_inc(v_snd_1541_);
lean_dec(v_val_1539_);
v___x_1542_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5, &l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5_once, _init_l_Lean_Meta_Grind_Order_propagateEqTrue___closed__5);
v___x_1543_ = l_Lean_mkApp4(v___x_1542_, v_fst_1540_, v_e_1513_, v_snd_1541_, v_h_1527_);
v___x_1544_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_fst_1540_, v___x_1543_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
return v___x_1544_;
}
else
{
lean_object* v___x_1545_; 
lean_dec(v___x_1538_);
v___x_1545_ = l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_1513_, v_h_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
return v___x_1545_;
}
}
else
{
lean_object* v_a_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1553_; 
lean_dec_ref(v_h_1527_);
lean_dec_ref(v_e_1513_);
v_a_1546_ = lean_ctor_get(v___x_1535_, 0);
v_isSharedCheck_1553_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1548_ = v___x_1535_;
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_a_1546_);
lean_dec(v___x_1535_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1551_; 
if (v_isShared_1549_ == 0)
{
v___x_1551_ = v___x_1548_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_a_1546_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqTrue___boxed(lean_object* v_c_1586_, lean_object* v_e_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Lean_Meta_Grind_Order_propagateSelfEqTrue(v_c_1586_, v_e_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_);
lean_dec(v_a_1598_);
lean_dec_ref(v_a_1597_);
lean_dec(v_a_1596_);
lean_dec_ref(v_a_1595_);
lean_dec(v_a_1594_);
lean_dec_ref(v_a_1593_);
lean_dec(v_a_1592_);
lean_dec_ref(v_a_1591_);
lean_dec(v_a_1590_);
lean_dec(v_a_1589_);
lean_dec(v_a_1588_);
return v_res_1600_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2(void){
_start:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1607_ = lean_box(0);
v___x_1608_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateEqFalse___closed__1));
v___x_1609_ = l_Lean_mkConst(v___x_1608_, v___x_1607_);
return v___x_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse(lean_object* v_c_1610_, lean_object* v_e_1611_, lean_object* v_u_1612_, lean_object* v_v_1613_, lean_object* v_k_x27_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_){
_start:
{
lean_object* v_h_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___x_1655_; 
v___x_1655_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getDist(v_u_1612_, v_v_1613_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
if (lean_obj_tag(v___x_1655_) == 0)
{
lean_object* v_a_1656_; lean_object* v___x_1657_; 
v_a_1656_ = lean_ctor_get(v___x_1655_, 0);
lean_inc(v_a_1656_);
lean_dec_ref_known(v___x_1655_, 1);
v___x_1657_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1612_, v_v_1613_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
if (lean_obj_tag(v___x_1657_) == 0)
{
lean_object* v_a_1658_; lean_object* v___x_1659_; 
v_a_1658_ = lean_ctor_get(v___x_1657_, 0);
lean_inc(v_a_1658_);
lean_dec_ref_known(v___x_1657_, 1);
v___x_1659_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1612_, v_a_1615_, v_a_1616_, v_a_1624_);
if (lean_obj_tag(v___x_1659_) == 0)
{
lean_object* v_a_1660_; lean_object* v___x_1661_; 
v_a_1660_ = lean_ctor_get(v___x_1659_, 0);
lean_inc(v_a_1660_);
lean_dec_ref_known(v___x_1659_, 1);
v___x_1661_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1613_, v_a_1615_, v_a_1616_, v_a_1624_);
if (lean_obj_tag(v___x_1661_) == 0)
{
lean_object* v_a_1662_; lean_object* v___x_1663_; 
v_a_1662_ = lean_ctor_get(v___x_1661_, 0);
lean_inc(v_a_1662_);
lean_dec_ref_known(v___x_1661_, 1);
v___x_1663_ = l_Lean_Meta_Grind_Order_mkPropagateEqFalseProof(v_a_1660_, v_a_1662_, v_a_1656_, v_a_1658_, v_k_x27_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
lean_dec(v_a_1656_);
if (lean_obj_tag(v___x_1663_) == 0)
{
lean_object* v_h_x3f_1664_; 
v_h_x3f_1664_ = lean_ctor_get(v_c_1610_, 4);
lean_inc(v_h_x3f_1664_);
if (lean_obj_tag(v_h_x3f_1664_) == 1)
{
lean_object* v_a_1665_; lean_object* v_e_1666_; lean_object* v_val_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v_a_1665_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_a_1665_);
lean_dec_ref_known(v___x_1663_, 1);
v_e_1666_ = lean_ctor_get(v_c_1610_, 3);
lean_inc_ref(v_e_1666_);
lean_dec_ref(v_c_1610_);
v_val_1667_ = lean_ctor_get(v_h_x3f_1664_, 0);
lean_inc(v_val_1667_);
lean_dec_ref_known(v_h_x3f_1664_, 1);
v___x_1668_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1611_);
v___x_1669_ = l_Lean_mkApp4(v___x_1668_, v_e_1611_, v_e_1666_, v_val_1667_, v_a_1665_);
v_h_1628_ = v___x_1669_;
v___y_1629_ = v_a_1616_;
v___y_1630_ = v_a_1618_;
v___y_1631_ = v_a_1620_;
v___y_1632_ = v_a_1622_;
v___y_1633_ = v_a_1623_;
v___y_1634_ = v_a_1624_;
v___y_1635_ = v_a_1625_;
goto v___jp_1627_;
}
else
{
lean_object* v_a_1670_; 
lean_dec(v_h_x3f_1664_);
lean_dec_ref(v_c_1610_);
v_a_1670_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_a_1670_);
lean_dec_ref_known(v___x_1663_, 1);
v_h_1628_ = v_a_1670_;
v___y_1629_ = v_a_1616_;
v___y_1630_ = v_a_1618_;
v___y_1631_ = v_a_1620_;
v___y_1632_ = v_a_1622_;
v___y_1633_ = v_a_1623_;
v___y_1634_ = v_a_1624_;
v___y_1635_ = v_a_1625_;
goto v___jp_1627_;
}
}
else
{
lean_object* v_a_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1678_; 
lean_dec_ref(v_e_1611_);
lean_dec_ref(v_c_1610_);
v_a_1671_ = lean_ctor_get(v___x_1663_, 0);
v_isSharedCheck_1678_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1678_ == 0)
{
v___x_1673_ = v___x_1663_;
v_isShared_1674_ = v_isSharedCheck_1678_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_a_1671_);
lean_dec(v___x_1663_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1678_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1676_; 
if (v_isShared_1674_ == 0)
{
v___x_1676_ = v___x_1673_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v_a_1671_);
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
lean_object* v_a_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1686_; 
lean_dec(v_a_1660_);
lean_dec(v_a_1658_);
lean_dec(v_a_1656_);
lean_dec_ref(v_e_1611_);
lean_dec_ref(v_c_1610_);
v_a_1679_ = lean_ctor_get(v___x_1661_, 0);
v_isSharedCheck_1686_ = !lean_is_exclusive(v___x_1661_);
if (v_isSharedCheck_1686_ == 0)
{
v___x_1681_ = v___x_1661_;
v_isShared_1682_ = v_isSharedCheck_1686_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_a_1679_);
lean_dec(v___x_1661_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1686_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v___x_1684_; 
if (v_isShared_1682_ == 0)
{
v___x_1684_ = v___x_1681_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v_a_1679_);
v___x_1684_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
return v___x_1684_;
}
}
}
}
else
{
lean_object* v_a_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1694_; 
lean_dec(v_a_1658_);
lean_dec(v_a_1656_);
lean_dec_ref(v_e_1611_);
lean_dec_ref(v_c_1610_);
v_a_1687_ = lean_ctor_get(v___x_1659_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1659_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1689_ = v___x_1659_;
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_a_1687_);
lean_dec(v___x_1659_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1692_; 
if (v_isShared_1690_ == 0)
{
v___x_1692_ = v___x_1689_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_a_1687_);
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
else
{
lean_object* v_a_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1702_; 
lean_dec(v_a_1656_);
lean_dec_ref(v_e_1611_);
lean_dec_ref(v_c_1610_);
v_a_1695_ = lean_ctor_get(v___x_1657_, 0);
v_isSharedCheck_1702_ = !lean_is_exclusive(v___x_1657_);
if (v_isSharedCheck_1702_ == 0)
{
v___x_1697_ = v___x_1657_;
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_a_1695_);
lean_dec(v___x_1657_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1700_; 
if (v_isShared_1698_ == 0)
{
v___x_1700_ = v___x_1697_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_a_1695_);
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
else
{
lean_object* v_a_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1710_; 
lean_dec_ref(v_e_1611_);
lean_dec_ref(v_c_1610_);
v_a_1703_ = lean_ctor_get(v___x_1655_, 0);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___x_1655_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1705_ = v___x_1655_;
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_a_1703_);
lean_dec(v___x_1655_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v___x_1708_; 
if (v_isShared_1706_ == 0)
{
v___x_1708_ = v___x_1705_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_a_1703_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
v___jp_1627_:
{
lean_object* v___x_1636_; 
v___x_1636_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1629_, v___y_1634_);
if (lean_obj_tag(v___x_1636_) == 0)
{
lean_object* v_a_1637_; lean_object* v_termMapInv_1638_; lean_object* v___x_1639_; 
v_a_1637_ = lean_ctor_get(v___x_1636_, 0);
lean_inc(v_a_1637_);
lean_dec_ref_known(v___x_1636_, 1);
v_termMapInv_1638_ = lean_ctor_get(v_a_1637_, 4);
lean_inc_ref(v_termMapInv_1638_);
lean_dec(v_a_1637_);
v___x_1639_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1638_, v_e_1611_);
lean_dec_ref(v_termMapInv_1638_);
if (lean_obj_tag(v___x_1639_) == 1)
{
lean_object* v_val_1640_; lean_object* v_fst_1641_; lean_object* v_snd_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
v_val_1640_ = lean_ctor_get(v___x_1639_, 0);
lean_inc(v_val_1640_);
lean_dec_ref_known(v___x_1639_, 1);
v_fst_1641_ = lean_ctor_get(v_val_1640_, 0);
lean_inc_n(v_fst_1641_, 2);
v_snd_1642_ = lean_ctor_get(v_val_1640_, 1);
lean_inc(v_snd_1642_);
lean_dec(v_val_1640_);
v___x_1643_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1644_ = l_Lean_mkApp4(v___x_1643_, v_fst_1641_, v_e_1611_, v_snd_1642_, v_h_1628_);
v___x_1645_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1641_, v___x_1644_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_);
return v___x_1645_;
}
else
{
lean_object* v___x_1646_; 
lean_dec(v___x_1639_);
v___x_1646_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1611_, v_h_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_);
return v___x_1646_;
}
}
else
{
lean_object* v_a_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1654_; 
lean_dec_ref(v_h_1628_);
lean_dec_ref(v_e_1611_);
v_a_1647_ = lean_ctor_get(v___x_1636_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v___x_1636_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1649_ = v___x_1636_;
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_a_1647_);
lean_dec(v___x_1636_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1652_; 
if (v_isShared_1650_ == 0)
{
v___x_1652_ = v___x_1649_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v_a_1647_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
return v___x_1652_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateEqFalse___boxed(lean_object** _args){
lean_object* v_c_1711_ = _args[0];
lean_object* v_e_1712_ = _args[1];
lean_object* v_u_1713_ = _args[2];
lean_object* v_v_1714_ = _args[3];
lean_object* v_k_x27_1715_ = _args[4];
lean_object* v_a_1716_ = _args[5];
lean_object* v_a_1717_ = _args[6];
lean_object* v_a_1718_ = _args[7];
lean_object* v_a_1719_ = _args[8];
lean_object* v_a_1720_ = _args[9];
lean_object* v_a_1721_ = _args[10];
lean_object* v_a_1722_ = _args[11];
lean_object* v_a_1723_ = _args[12];
lean_object* v_a_1724_ = _args[13];
lean_object* v_a_1725_ = _args[14];
lean_object* v_a_1726_ = _args[15];
lean_object* v_a_1727_ = _args[16];
_start:
{
lean_object* v_res_1728_; 
v_res_1728_ = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1711_, v_e_1712_, v_u_1713_, v_v_1714_, v_k_x27_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_);
lean_dec(v_a_1726_);
lean_dec_ref(v_a_1725_);
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
lean_dec(v_a_1722_);
lean_dec_ref(v_a_1721_);
lean_dec(v_a_1720_);
lean_dec_ref(v_a_1719_);
lean_dec(v_a_1718_);
lean_dec(v_a_1717_);
lean_dec(v_a_1716_);
lean_dec_ref(v_k_x27_1715_);
lean_dec(v_v_1714_);
lean_dec(v_u_1713_);
return v_res_1728_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1(void){
_start:
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v___x_1730_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqTrue___closed__1));
v___x_1731_ = lean_unsigned_to_nat(2u);
v___x_1732_ = lean_unsigned_to_nat(117u);
v___x_1733_ = ((lean_object*)(l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__0));
v___x_1734_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath___closed__0));
v___x_1735_ = l_mkPanicMessageWithDecl(v___x_1734_, v___x_1733_, v___x_1732_, v___x_1731_, v___x_1730_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse(lean_object* v_c_1736_, lean_object* v_e_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_){
_start:
{
lean_object* v_h_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v_u_1778_; lean_object* v_v_1779_; lean_object* v_e_1780_; lean_object* v_h_x3f_1781_; lean_object* v___x_1782_; 
v_u_1778_ = lean_ctor_get(v_c_1736_, 0);
v_v_1779_ = lean_ctor_get(v_c_1736_, 1);
v_e_1780_ = lean_ctor_get(v_c_1736_, 3);
lean_inc_ref(v_e_1780_);
v_h_x3f_1781_ = lean_ctor_get(v_c_1736_, 4);
lean_inc(v_h_x3f_1781_);
v___x_1782_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1778_, v_a_1738_, v_a_1739_, v_a_1747_);
if (lean_obj_tag(v___x_1782_) == 0)
{
lean_object* v_a_1783_; uint8_t v___x_1784_; 
v_a_1783_ = lean_ctor_get(v___x_1782_, 0);
lean_inc(v_a_1783_);
lean_dec_ref_known(v___x_1782_, 1);
v___x_1784_ = lean_nat_dec_eq(v_u_1778_, v_v_1779_);
if (v___x_1784_ == 0)
{
lean_object* v___x_1785_; lean_object* v___x_1786_; 
lean_dec(v_a_1783_);
lean_dec(v_h_x3f_1781_);
lean_dec_ref(v_e_1780_);
lean_dec_ref(v_e_1737_);
lean_dec_ref(v_c_1736_);
v___x_1785_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1, &l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1_once, _init_l_Lean_Meta_Grind_Order_propagateSelfEqFalse___closed__1);
v___x_1786_ = l_panic___at___00Lean_Meta_Grind_Order_propagateSelfEqTrue_spec__0(v___x_1785_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
return v___x_1786_;
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1787_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_1736_);
lean_dec_ref(v_c_1736_);
v___x_1788_ = l_Lean_Meta_Grind_Order_mkPropagateSelfEqFalseProof(v_a_1783_, v___x_1787_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
lean_dec_ref(v___x_1787_);
if (lean_obj_tag(v___x_1788_) == 0)
{
if (lean_obj_tag(v_h_x3f_1781_) == 1)
{
lean_object* v_a_1789_; lean_object* v_val_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
v_a_1789_ = lean_ctor_get(v___x_1788_, 0);
lean_inc(v_a_1789_);
lean_dec_ref_known(v___x_1788_, 1);
v_val_1790_ = lean_ctor_get(v_h_x3f_1781_, 0);
lean_inc(v_val_1790_);
lean_dec_ref_known(v_h_x3f_1781_, 1);
v___x_1791_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
lean_inc_ref(v_e_1737_);
v___x_1792_ = l_Lean_mkApp4(v___x_1791_, v_e_1737_, v_e_1780_, v_val_1790_, v_a_1789_);
v_h_1751_ = v___x_1792_;
v___y_1752_ = v_a_1739_;
v___y_1753_ = v_a_1741_;
v___y_1754_ = v_a_1743_;
v___y_1755_ = v_a_1745_;
v___y_1756_ = v_a_1746_;
v___y_1757_ = v_a_1747_;
v___y_1758_ = v_a_1748_;
goto v___jp_1750_;
}
else
{
lean_object* v_a_1793_; 
lean_dec(v_h_x3f_1781_);
lean_dec_ref(v_e_1780_);
v_a_1793_ = lean_ctor_get(v___x_1788_, 0);
lean_inc(v_a_1793_);
lean_dec_ref_known(v___x_1788_, 1);
v_h_1751_ = v_a_1793_;
v___y_1752_ = v_a_1739_;
v___y_1753_ = v_a_1741_;
v___y_1754_ = v_a_1743_;
v___y_1755_ = v_a_1745_;
v___y_1756_ = v_a_1746_;
v___y_1757_ = v_a_1747_;
v___y_1758_ = v_a_1748_;
goto v___jp_1750_;
}
}
else
{
lean_object* v_a_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1801_; 
lean_dec(v_h_x3f_1781_);
lean_dec_ref(v_e_1780_);
lean_dec_ref(v_e_1737_);
v_a_1794_ = lean_ctor_get(v___x_1788_, 0);
v_isSharedCheck_1801_ = !lean_is_exclusive(v___x_1788_);
if (v_isSharedCheck_1801_ == 0)
{
v___x_1796_ = v___x_1788_;
v_isShared_1797_ = v_isSharedCheck_1801_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_a_1794_);
lean_dec(v___x_1788_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1801_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
lean_object* v___x_1799_; 
if (v_isShared_1797_ == 0)
{
v___x_1799_ = v___x_1796_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v_a_1794_);
v___x_1799_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
return v___x_1799_;
}
}
}
}
}
else
{
lean_object* v_a_1802_; lean_object* v___x_1804_; uint8_t v_isShared_1805_; uint8_t v_isSharedCheck_1809_; 
lean_dec(v_h_x3f_1781_);
lean_dec_ref(v_e_1780_);
lean_dec_ref(v_e_1737_);
lean_dec_ref(v_c_1736_);
v_a_1802_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1804_ = v___x_1782_;
v_isShared_1805_ = v_isSharedCheck_1809_;
goto v_resetjp_1803_;
}
else
{
lean_inc(v_a_1802_);
lean_dec(v___x_1782_);
v___x_1804_ = lean_box(0);
v_isShared_1805_ = v_isSharedCheck_1809_;
goto v_resetjp_1803_;
}
v_resetjp_1803_:
{
lean_object* v___x_1807_; 
if (v_isShared_1805_ == 0)
{
v___x_1807_ = v___x_1804_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v_a_1802_);
v___x_1807_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
return v___x_1807_;
}
}
}
v___jp_1750_:
{
lean_object* v___x_1759_; 
v___x_1759_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v___y_1752_, v___y_1757_);
if (lean_obj_tag(v___x_1759_) == 0)
{
lean_object* v_a_1760_; lean_object* v_termMapInv_1761_; lean_object* v___x_1762_; 
v_a_1760_ = lean_ctor_get(v___x_1759_, 0);
lean_inc(v_a_1760_);
lean_dec_ref_known(v___x_1759_, 1);
v_termMapInv_1761_ = lean_ctor_get(v_a_1760_, 4);
lean_inc_ref(v_termMapInv_1761_);
lean_dec(v_a_1760_);
v___x_1762_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1761_, v_e_1737_);
lean_dec_ref(v_termMapInv_1761_);
if (lean_obj_tag(v___x_1762_) == 1)
{
lean_object* v_val_1763_; lean_object* v_fst_1764_; lean_object* v_snd_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
v_val_1763_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_val_1763_);
lean_dec_ref_known(v___x_1762_, 1);
v_fst_1764_ = lean_ctor_get(v_val_1763_, 0);
lean_inc_n(v_fst_1764_, 2);
v_snd_1765_ = lean_ctor_get(v_val_1763_, 1);
lean_inc(v_snd_1765_);
lean_dec(v_val_1763_);
v___x_1766_ = lean_obj_once(&l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2, &l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2_once, _init_l_Lean_Meta_Grind_Order_propagateEqFalse___closed__2);
v___x_1767_ = l_Lean_mkApp4(v___x_1766_, v_fst_1764_, v_e_1737_, v_snd_1765_, v_h_1751_);
v___x_1768_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_fst_1764_, v___x_1767_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1768_;
}
else
{
lean_object* v___x_1769_; 
lean_dec(v___x_1762_);
v___x_1769_ = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1737_, v_h_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1769_;
}
}
else
{
lean_object* v_a_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1777_; 
lean_dec_ref(v_h_1751_);
lean_dec_ref(v_e_1737_);
v_a_1770_ = lean_ctor_get(v___x_1759_, 0);
v_isSharedCheck_1777_ = !lean_is_exclusive(v___x_1759_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1772_ = v___x_1759_;
v_isShared_1773_ = v_isSharedCheck_1777_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_a_1770_);
lean_dec(v___x_1759_);
v___x_1772_ = lean_box(0);
v_isShared_1773_ = v_isSharedCheck_1777_;
goto v_resetjp_1771_;
}
v_resetjp_1771_:
{
lean_object* v___x_1775_; 
if (v_isShared_1773_ == 0)
{
v___x_1775_ = v___x_1772_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v_a_1770_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_propagateSelfEqFalse___boxed(lean_object* v_c_1810_, lean_object* v_e_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = l_Lean_Meta_Grind_Order_propagateSelfEqFalse(v_c_1810_, v_e_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_);
lean_dec(v_a_1822_);
lean_dec_ref(v_a_1821_);
lean_dec(v_a_1820_);
lean_dec_ref(v_a_1819_);
lean_dec(v_a_1818_);
lean_dec_ref(v_a_1817_);
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
lean_dec(v_a_1814_);
lean_dec(v_a_1813_);
lean_dec(v_a_1812_);
return v_res_1824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(lean_object* v_e_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_1826_, v_a_1827_);
if (lean_obj_tag(v___x_1829_) == 0)
{
lean_object* v_a_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1839_; 
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1839_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1839_ == 0)
{
v___x_1832_ = v___x_1829_;
v_isShared_1833_ = v_isSharedCheck_1839_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_a_1830_);
lean_dec(v___x_1829_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1839_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v_termMapInv_1834_; lean_object* v___x_1835_; lean_object* v___x_1837_; 
v_termMapInv_1834_ = lean_ctor_get(v_a_1830_, 4);
lean_inc_ref(v_termMapInv_1834_);
lean_dec(v_a_1830_);
v___x_1835_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_1834_, v_e_1825_);
lean_dec_ref(v_termMapInv_1834_);
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 0, v___x_1835_);
v___x_1837_ = v___x_1832_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1838_; 
v_reuseFailAlloc_1838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1838_, 0, v___x_1835_);
v___x_1837_ = v_reuseFailAlloc_1838_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
return v___x_1837_;
}
}
}
else
{
lean_object* v_a_1840_; lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1847_; 
v_a_1840_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1847_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1847_ == 0)
{
v___x_1842_ = v___x_1829_;
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
else
{
lean_inc(v_a_1840_);
lean_dec(v___x_1829_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1847_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v___x_1845_; 
if (v_isShared_1843_ == 0)
{
v___x_1845_ = v___x_1842_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_a_1840_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
return v___x_1845_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg___boxed(lean_object* v_e_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1848_, v_a_1849_, v_a_1850_);
lean_dec_ref(v_a_1850_);
lean_dec(v_a_1849_);
lean_dec_ref(v_e_1848_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(lean_object* v_e_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_e_1853_, v_a_1854_, v_a_1862_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___boxed(lean_object* v_e_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f(v_e_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_);
lean_dec(v_a_1876_);
lean_dec_ref(v_a_1875_);
lean_dec(v_a_1874_);
lean_dec_ref(v_a_1873_);
lean_dec(v_a_1872_);
lean_dec_ref(v_a_1871_);
lean_dec(v_a_1870_);
lean_dec_ref(v_a_1869_);
lean_dec(v_a_1868_);
lean_dec(v_a_1867_);
lean_dec_ref(v_e_1866_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___lam__0(lean_object* v_s_1879_){
_start:
{
lean_object* v_id_1880_; lean_object* v_nodes_1881_; lean_object* v_nodeMap_1882_; lean_object* v_cnstrs_1883_; lean_object* v_cnstrsOf_1884_; lean_object* v_cnstrPeers_1885_; lean_object* v_zero_x3f_1886_; lean_object* v_fixed_1887_; lean_object* v_sources_1888_; lean_object* v_targets_1889_; lean_object* v_proofs_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1898_; 
v_id_1880_ = lean_ctor_get(v_s_1879_, 0);
v_nodes_1881_ = lean_ctor_get(v_s_1879_, 1);
v_nodeMap_1882_ = lean_ctor_get(v_s_1879_, 2);
v_cnstrs_1883_ = lean_ctor_get(v_s_1879_, 3);
v_cnstrsOf_1884_ = lean_ctor_get(v_s_1879_, 4);
v_cnstrPeers_1885_ = lean_ctor_get(v_s_1879_, 5);
v_zero_x3f_1886_ = lean_ctor_get(v_s_1879_, 6);
v_fixed_1887_ = lean_ctor_get(v_s_1879_, 7);
v_sources_1888_ = lean_ctor_get(v_s_1879_, 8);
v_targets_1889_ = lean_ctor_get(v_s_1879_, 9);
v_proofs_1890_ = lean_ctor_get(v_s_1879_, 10);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_s_1879_);
if (v_isSharedCheck_1898_ == 0)
{
lean_object* v_unused_1899_; 
v_unused_1899_ = lean_ctor_get(v_s_1879_, 11);
lean_dec(v_unused_1899_);
v___x_1892_ = v_s_1879_;
v_isShared_1893_ = v_isSharedCheck_1898_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_proofs_1890_);
lean_inc(v_targets_1889_);
lean_inc(v_sources_1888_);
lean_inc(v_fixed_1887_);
lean_inc(v_zero_x3f_1886_);
lean_inc(v_cnstrPeers_1885_);
lean_inc(v_cnstrsOf_1884_);
lean_inc(v_cnstrs_1883_);
lean_inc(v_nodeMap_1882_);
lean_inc(v_nodes_1881_);
lean_inc(v_id_1880_);
lean_dec(v_s_1879_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1898_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1894_; lean_object* v___x_1896_; 
v___x_1894_ = lean_box(0);
if (v_isShared_1893_ == 0)
{
lean_ctor_set(v___x_1892_, 11, v___x_1894_);
v___x_1896_ = v___x_1892_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v_id_1880_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v_nodes_1881_);
lean_ctor_set(v_reuseFailAlloc_1897_, 2, v_nodeMap_1882_);
lean_ctor_set(v_reuseFailAlloc_1897_, 3, v_cnstrs_1883_);
lean_ctor_set(v_reuseFailAlloc_1897_, 4, v_cnstrsOf_1884_);
lean_ctor_set(v_reuseFailAlloc_1897_, 5, v_cnstrPeers_1885_);
lean_ctor_set(v_reuseFailAlloc_1897_, 6, v_zero_x3f_1886_);
lean_ctor_set(v_reuseFailAlloc_1897_, 7, v_fixed_1887_);
lean_ctor_set(v_reuseFailAlloc_1897_, 8, v_sources_1888_);
lean_ctor_set(v_reuseFailAlloc_1897_, 9, v_targets_1889_);
lean_ctor_set(v_reuseFailAlloc_1897_, 10, v_proofs_1890_);
lean_ctor_set(v_reuseFailAlloc_1897_, 11, v___x_1894_);
v___x_1896_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
return v___x_1896_;
}
}
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1906_ = lean_box(0);
v___x_1907_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__1));
v___x_1908_ = l_Lean_mkConst(v___x_1907_, v___x_1906_);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(lean_object* v_as_x27_1909_, lean_object* v_b_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
if (lean_obj_tag(v_as_x27_1909_) == 0)
{
lean_object* v___x_1923_; 
v___x_1923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1923_, 0, v_b_1910_);
return v___x_1923_;
}
else
{
lean_object* v_head_1924_; lean_object* v_tail_1925_; lean_object* v___x_1926_; 
v_head_1924_ = lean_ctor_get(v_as_x27_1909_, 0);
v_tail_1925_ = lean_ctor_get(v_as_x27_1909_, 1);
v___x_1926_ = lean_box(0);
switch(lean_obj_tag(v_head_1924_))
{
case 0:
{
lean_object* v_c_1927_; lean_object* v_e_1928_; lean_object* v_u_1929_; lean_object* v_v_1930_; lean_object* v_k_x27_1931_; lean_object* v___x_1932_; 
v_c_1927_ = lean_ctor_get(v_head_1924_, 0);
v_e_1928_ = lean_ctor_get(v_head_1924_, 1);
v_u_1929_ = lean_ctor_get(v_head_1924_, 2);
v_v_1930_ = lean_ctor_get(v_head_1924_, 3);
v_k_x27_1931_ = lean_ctor_get(v_head_1924_, 4);
lean_inc_ref(v_e_1928_);
lean_inc_ref(v_c_1927_);
v___x_1932_ = l_Lean_Meta_Grind_Order_propagateEqTrue(v_c_1927_, v_e_1928_, v_u_1929_, v_v_1930_, v_k_x27_1931_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
if (lean_obj_tag(v___x_1932_) == 0)
{
lean_dec_ref_known(v___x_1932_, 1);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
else
{
return v___x_1932_;
}
}
case 1:
{
lean_object* v_c_1934_; lean_object* v_e_1935_; lean_object* v_u_1936_; lean_object* v_v_1937_; lean_object* v_k_x27_1938_; lean_object* v___x_1939_; 
v_c_1934_ = lean_ctor_get(v_head_1924_, 0);
v_e_1935_ = lean_ctor_get(v_head_1924_, 1);
v_u_1936_ = lean_ctor_get(v_head_1924_, 2);
v_v_1937_ = lean_ctor_get(v_head_1924_, 3);
v_k_x27_1938_ = lean_ctor_get(v_head_1924_, 4);
lean_inc_ref(v_e_1935_);
lean_inc_ref(v_c_1934_);
v___x_1939_ = l_Lean_Meta_Grind_Order_propagateEqFalse(v_c_1934_, v_e_1935_, v_u_1936_, v_v_1937_, v_k_x27_1938_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
if (lean_obj_tag(v___x_1939_) == 0)
{
lean_dec_ref_known(v___x_1939_, 1);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
else
{
return v___x_1939_;
}
}
default: 
{
lean_object* v_u_1941_; lean_object* v_v_1942_; lean_object* v___x_1943_; 
v_u_1941_ = lean_ctor_get(v_head_1924_, 0);
v_v_1942_ = lean_ctor_get(v_head_1924_, 1);
v___x_1943_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_1941_, v___y_1911_, v___y_1912_, v___y_1920_);
if (lean_obj_tag(v___x_1943_) == 0)
{
lean_object* v_a_1944_; lean_object* v___x_1945_; 
v_a_1944_ = lean_ctor_get(v___x_1943_, 0);
lean_inc(v_a_1944_);
lean_dec_ref_known(v___x_1943_, 1);
v___x_1945_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_1942_, v___y_1911_, v___y_1912_, v___y_1920_);
if (lean_obj_tag(v___x_1945_) == 0)
{
lean_object* v_a_1946_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___x_2071_; 
v_a_1946_ = lean_ctor_get(v___x_1945_, 0);
lean_inc(v_a_1946_);
lean_dec_ref_known(v___x_1945_, 1);
v___x_2071_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_1944_, v___y_1912_);
if (lean_obj_tag(v___x_2071_) == 0)
{
lean_object* v_a_2072_; uint8_t v___x_2073_; 
v_a_2072_ = lean_ctor_get(v___x_2071_, 0);
lean_inc(v_a_2072_);
lean_dec_ref_known(v___x_2071_, 1);
v___x_2073_ = lean_unbox(v_a_2072_);
lean_dec(v_a_2072_);
if (v___x_2073_ == 0)
{
v___y_1948_ = v___y_1911_;
v___y_1949_ = v___y_1912_;
v___y_1950_ = v___y_1913_;
v___y_1951_ = v___y_1914_;
v___y_1952_ = v___y_1915_;
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
goto v___jp_1947_;
}
else
{
lean_object* v___x_2074_; 
v___x_2074_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_1946_, v___y_1912_);
if (lean_obj_tag(v___x_2074_) == 0)
{
lean_object* v_a_2075_; uint8_t v___x_2076_; 
v_a_2075_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_a_2075_);
lean_dec_ref_known(v___x_2074_, 1);
v___x_2076_ = lean_unbox(v_a_2075_);
lean_dec(v_a_2075_);
if (v___x_2076_ == 0)
{
v___y_1948_ = v___y_1911_;
v___y_1949_ = v___y_1912_;
v___y_1950_ = v___y_1913_;
v___y_1951_ = v___y_1914_;
v___y_1952_ = v___y_1915_;
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
goto v___jp_1947_;
}
else
{
lean_object* v___x_2077_; 
v___x_2077_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_1944_, v_a_1946_, v___y_1912_);
if (lean_obj_tag(v___x_2077_) == 0)
{
lean_object* v_a_2078_; uint8_t v___x_2079_; 
v_a_2078_ = lean_ctor_get(v___x_2077_, 0);
lean_inc(v_a_2078_);
lean_dec_ref_known(v___x_2077_, 1);
v___x_2079_ = lean_unbox(v_a_2078_);
if (v___x_2079_ == 0)
{
lean_object* v___x_2080_; 
v___x_2080_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1941_, v_v_1942_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
if (lean_obj_tag(v___x_2080_) == 0)
{
lean_object* v_a_2081_; lean_object* v___x_2082_; 
v_a_2081_ = lean_ctor_get(v___x_2080_, 0);
lean_inc(v_a_2081_);
lean_dec_ref_known(v___x_2080_, 1);
v___x_2082_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1942_, v_u_1941_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
if (lean_obj_tag(v___x_2082_) == 0)
{
lean_object* v_a_2083_; lean_object* v___x_2084_; 
v_a_2083_ = lean_ctor_get(v___x_2082_, 0);
lean_inc(v_a_2083_);
lean_dec_ref_known(v___x_2082_, 1);
lean_inc(v_a_1946_);
lean_inc(v_a_1944_);
v___x_2084_ = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v_a_1944_, v_a_1946_, v_a_2081_, v_a_2083_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
if (lean_obj_tag(v___x_2084_) == 0)
{
lean_object* v_a_2085_; uint8_t v___x_2086_; lean_object* v___x_2087_; 
v_a_2085_ = lean_ctor_get(v___x_2084_, 0);
lean_inc(v_a_2085_);
lean_dec_ref_known(v___x_2084_, 1);
v___x_2086_ = lean_unbox(v_a_2078_);
lean_dec(v_a_2078_);
lean_inc(v_a_1946_);
lean_inc(v_a_1944_);
v___x_2087_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_a_1944_, v_a_1946_, v_a_2085_, v___x_2086_, v___y_1912_, v___y_1914_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
if (lean_obj_tag(v___x_2087_) == 0)
{
lean_dec_ref_known(v___x_2087_, 1);
v___y_1948_ = v___y_1911_;
v___y_1949_ = v___y_1912_;
v___y_1950_ = v___y_1913_;
v___y_1951_ = v___y_1914_;
v___y_1952_ = v___y_1915_;
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
goto v___jp_1947_;
}
else
{
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
return v___x_2087_;
}
}
else
{
lean_object* v_a_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2095_; 
lean_dec(v_a_2078_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2088_ = lean_ctor_get(v___x_2084_, 0);
v_isSharedCheck_2095_ = !lean_is_exclusive(v___x_2084_);
if (v_isSharedCheck_2095_ == 0)
{
v___x_2090_ = v___x_2084_;
v_isShared_2091_ = v_isSharedCheck_2095_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_a_2088_);
lean_dec(v___x_2084_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2095_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2093_; 
if (v_isShared_2091_ == 0)
{
v___x_2093_ = v___x_2090_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v_a_2088_);
v___x_2093_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
return v___x_2093_;
}
}
}
}
else
{
lean_object* v_a_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2103_; 
lean_dec(v_a_2081_);
lean_dec(v_a_2078_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2096_ = lean_ctor_get(v___x_2082_, 0);
v_isSharedCheck_2103_ = !lean_is_exclusive(v___x_2082_);
if (v_isSharedCheck_2103_ == 0)
{
v___x_2098_ = v___x_2082_;
v_isShared_2099_ = v_isSharedCheck_2103_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_a_2096_);
lean_dec(v___x_2082_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2103_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
lean_object* v___x_2101_; 
if (v_isShared_2099_ == 0)
{
v___x_2101_ = v___x_2098_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v_a_2096_);
v___x_2101_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
return v___x_2101_;
}
}
}
}
else
{
lean_object* v_a_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2111_; 
lean_dec(v_a_2078_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2104_ = lean_ctor_get(v___x_2080_, 0);
v_isSharedCheck_2111_ = !lean_is_exclusive(v___x_2080_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2106_ = v___x_2080_;
v_isShared_2107_ = v_isSharedCheck_2111_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_a_2104_);
lean_dec(v___x_2080_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2111_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2109_; 
if (v_isShared_2107_ == 0)
{
v___x_2109_ = v___x_2106_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_a_2104_);
v___x_2109_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
return v___x_2109_;
}
}
}
}
else
{
lean_dec(v_a_2078_);
v___y_1948_ = v___y_1911_;
v___y_1949_ = v___y_1912_;
v___y_1950_ = v___y_1913_;
v___y_1951_ = v___y_1914_;
v___y_1952_ = v___y_1915_;
v___y_1953_ = v___y_1916_;
v___y_1954_ = v___y_1917_;
v___y_1955_ = v___y_1918_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1920_;
v___y_1958_ = v___y_1921_;
goto v___jp_1947_;
}
}
else
{
lean_object* v_a_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2119_; 
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2112_ = lean_ctor_get(v___x_2077_, 0);
v_isSharedCheck_2119_ = !lean_is_exclusive(v___x_2077_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2114_ = v___x_2077_;
v_isShared_2115_ = v_isSharedCheck_2119_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_a_2112_);
lean_dec(v___x_2077_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2119_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v___x_2117_; 
if (v_isShared_2115_ == 0)
{
v___x_2117_ = v___x_2114_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_a_2112_);
v___x_2117_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
return v___x_2117_;
}
}
}
}
}
else
{
lean_object* v_a_2120_; lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2127_; 
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2120_ = lean_ctor_get(v___x_2074_, 0);
v_isSharedCheck_2127_ = !lean_is_exclusive(v___x_2074_);
if (v_isSharedCheck_2127_ == 0)
{
v___x_2122_ = v___x_2074_;
v_isShared_2123_ = v_isSharedCheck_2127_;
goto v_resetjp_2121_;
}
else
{
lean_inc(v_a_2120_);
lean_dec(v___x_2074_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2127_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
lean_object* v___x_2125_; 
if (v_isShared_2123_ == 0)
{
v___x_2125_ = v___x_2122_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2126_; 
v_reuseFailAlloc_2126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2126_, 0, v_a_2120_);
v___x_2125_ = v_reuseFailAlloc_2126_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
return v___x_2125_;
}
}
}
}
}
else
{
lean_object* v_a_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2135_; 
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2128_ = lean_ctor_get(v___x_2071_, 0);
v_isSharedCheck_2135_ = !lean_is_exclusive(v___x_2071_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2130_ = v___x_2071_;
v_isShared_2131_ = v_isSharedCheck_2135_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_a_2128_);
lean_dec(v___x_2071_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2135_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v___x_2133_; 
if (v_isShared_2131_ == 0)
{
v___x_2133_ = v___x_2130_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v_a_2128_);
v___x_2133_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
return v___x_2133_;
}
}
}
v___jp_1947_:
{
lean_object* v___x_1959_; 
v___x_1959_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_a_1944_, v___y_1949_, v___y_1957_);
if (lean_obj_tag(v___x_1959_) == 0)
{
lean_object* v_a_1960_; 
v_a_1960_ = lean_ctor_get(v___x_1959_, 0);
lean_inc(v_a_1960_);
lean_dec_ref_known(v___x_1959_, 1);
if (lean_obj_tag(v_a_1960_) == 1)
{
lean_object* v_val_1961_; lean_object* v_fst_1962_; lean_object* v_snd_1963_; lean_object* v___x_1964_; 
v_val_1961_ = lean_ctor_get(v_a_1960_, 0);
lean_inc(v_val_1961_);
lean_dec_ref_known(v_a_1960_, 1);
v_fst_1962_ = lean_ctor_get(v_val_1961_, 0);
lean_inc(v_fst_1962_);
v_snd_1963_ = lean_ctor_get(v_val_1961_, 1);
lean_inc(v_snd_1963_);
lean_dec(v_val_1961_);
v___x_1964_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_getOriginal_x3f___redArg(v_a_1946_, v___y_1949_, v___y_1957_);
if (lean_obj_tag(v___x_1964_) == 0)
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
v___x_1969_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1962_, v___y_1949_);
if (lean_obj_tag(v___x_1969_) == 0)
{
lean_object* v_a_1970_; uint8_t v___x_1971_; 
v_a_1970_ = lean_ctor_get(v___x_1969_, 0);
lean_inc(v_a_1970_);
lean_dec_ref_known(v___x_1969_, 1);
v___x_1971_ = lean_unbox(v_a_1970_);
lean_dec(v_a_1970_);
if (v___x_1971_ == 0)
{
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
else
{
lean_object* v___x_1973_; 
v___x_1973_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_1967_, v___y_1949_);
if (lean_obj_tag(v___x_1973_) == 0)
{
lean_object* v_a_1974_; uint8_t v___x_1975_; 
v_a_1974_ = lean_ctor_get(v___x_1973_, 0);
lean_inc(v_a_1974_);
lean_dec_ref_known(v___x_1973_, 1);
v___x_1975_ = lean_unbox(v_a_1974_);
lean_dec(v_a_1974_);
if (v___x_1975_ == 0)
{
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
else
{
lean_object* v___x_1977_; 
v___x_1977_ = l_Lean_Meta_Grind_isEqv___redArg(v_fst_1962_, v_fst_1967_, v___y_1949_);
if (lean_obj_tag(v___x_1977_) == 0)
{
lean_object* v_a_1978_; uint8_t v___x_1979_; 
v_a_1978_ = lean_ctor_get(v___x_1977_, 0);
lean_inc(v_a_1978_);
lean_dec_ref_known(v___x_1977_, 1);
v___x_1979_ = lean_unbox(v_a_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; 
v___x_1980_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_u_1941_, v_v_1942_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
if (lean_obj_tag(v___x_1980_) == 0)
{
lean_object* v_a_1981_; lean_object* v___x_1982_; 
v_a_1981_ = lean_ctor_get(v___x_1980_, 0);
lean_inc(v_a_1981_);
lean_dec_ref_known(v___x_1980_, 1);
v___x_1982_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_mkProofForPath(v_v_1942_, v_u_1941_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
if (lean_obj_tag(v___x_1982_) == 0)
{
lean_object* v_a_1983_; lean_object* v___x_1984_; 
v_a_1983_ = lean_ctor_get(v___x_1982_, 0);
lean_inc(v_a_1983_);
lean_dec_ref_known(v___x_1982_, 1);
lean_inc(v_a_1946_);
lean_inc(v_a_1944_);
v___x_1984_ = l_Lean_Meta_Grind_Order_mkEqProofOfLeOfLe(v_a_1944_, v_a_1946_, v_a_1981_, v_a_1983_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
if (lean_obj_tag(v___x_1984_) == 0)
{
lean_object* v_a_1985_; lean_object* v___x_1986_; 
v_a_1985_ = lean_ctor_get(v___x_1984_, 0);
lean_inc(v_a_1985_);
lean_dec_ref_known(v___x_1984_, 1);
lean_inc(v___y_1958_);
lean_inc_ref(v___y_1957_);
lean_inc(v___y_1956_);
lean_inc_ref(v___y_1955_);
lean_inc(v_a_1944_);
v___x_1986_ = lean_infer_type(v_a_1944_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
if (lean_obj_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_a_1987_);
lean_dec_ref_known(v___x_1986_, 1);
v___x_1988_ = l_Lean_Int_mkType;
v___x_1989_ = lean_expr_eqv(v_a_1987_, v___x_1988_);
lean_dec(v_a_1987_);
if (v___x_1989_ == 0)
{
lean_dec(v_a_1985_);
lean_dec(v_a_1978_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
else
{
lean_object* v___x_1991_; lean_object* v___x_1992_; uint8_t v___x_1993_; lean_object* v___x_1994_; 
v___x_1991_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___closed__2);
lean_inc(v_fst_1967_);
lean_inc(v_fst_1962_);
v___x_1992_ = l_Lean_mkApp7(v___x_1991_, v_fst_1962_, v_fst_1967_, v_a_1944_, v_a_1946_, v_snd_1963_, v_snd_1968_, v_a_1985_);
v___x_1993_ = lean_unbox(v_a_1978_);
lean_dec(v_a_1978_);
v___x_1994_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_fst_1962_, v_fst_1967_, v___x_1992_, v___x_1993_, v___y_1949_, v___y_1951_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
if (lean_obj_tag(v___x_1994_) == 0)
{
lean_dec_ref_known(v___x_1994_, 1);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
else
{
return v___x_1994_;
}
}
}
else
{
lean_object* v_a_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2003_; 
lean_dec(v_a_1985_);
lean_dec(v_a_1978_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_1996_ = lean_ctor_get(v___x_1986_, 0);
v_isSharedCheck_2003_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1998_ = v___x_1986_;
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_a_1996_);
lean_dec(v___x_1986_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2001_; 
if (v_isShared_1999_ == 0)
{
v___x_2001_ = v___x_1998_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_a_1996_);
v___x_2001_ = v_reuseFailAlloc_2002_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
return v___x_2001_;
}
}
}
}
else
{
lean_object* v_a_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2011_; 
lean_dec(v_a_1978_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2004_ = lean_ctor_get(v___x_1984_, 0);
v_isSharedCheck_2011_ = !lean_is_exclusive(v___x_1984_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_2006_ = v___x_1984_;
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_a_2004_);
lean_dec(v___x_1984_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2009_; 
if (v_isShared_2007_ == 0)
{
v___x_2009_ = v___x_2006_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v_a_2004_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
return v___x_2009_;
}
}
}
}
else
{
lean_object* v_a_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2019_; 
lean_dec(v_a_1981_);
lean_dec(v_a_1978_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2012_ = lean_ctor_get(v___x_1982_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2014_ = v___x_1982_;
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_a_2012_);
lean_dec(v___x_1982_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2017_; 
if (v_isShared_2015_ == 0)
{
v___x_2017_ = v___x_2014_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_a_2012_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
else
{
lean_object* v_a_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2027_; 
lean_dec(v_a_1978_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2020_ = lean_ctor_get(v___x_1980_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v___x_1980_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2022_ = v___x_1980_;
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_a_2020_);
lean_dec(v___x_1980_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___x_2025_; 
if (v_isShared_2023_ == 0)
{
v___x_2025_ = v___x_2022_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_a_2020_);
v___x_2025_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
return v___x_2025_;
}
}
}
}
else
{
lean_dec(v_a_1978_);
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
}
else
{
lean_object* v_a_2029_; lean_object* v___x_2031_; uint8_t v_isShared_2032_; uint8_t v_isSharedCheck_2036_; 
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2029_ = lean_ctor_get(v___x_1977_, 0);
v_isSharedCheck_2036_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_2036_ == 0)
{
v___x_2031_ = v___x_1977_;
v_isShared_2032_ = v_isSharedCheck_2036_;
goto v_resetjp_2030_;
}
else
{
lean_inc(v_a_2029_);
lean_dec(v___x_1977_);
v___x_2031_ = lean_box(0);
v_isShared_2032_ = v_isSharedCheck_2036_;
goto v_resetjp_2030_;
}
v_resetjp_2030_:
{
lean_object* v___x_2034_; 
if (v_isShared_2032_ == 0)
{
v___x_2034_ = v___x_2031_;
goto v_reusejp_2033_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v_a_2029_);
v___x_2034_ = v_reuseFailAlloc_2035_;
goto v_reusejp_2033_;
}
v_reusejp_2033_:
{
return v___x_2034_;
}
}
}
}
}
else
{
lean_object* v_a_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2044_; 
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2037_ = lean_ctor_get(v___x_1973_, 0);
v_isSharedCheck_2044_ = !lean_is_exclusive(v___x_1973_);
if (v_isSharedCheck_2044_ == 0)
{
v___x_2039_ = v___x_1973_;
v_isShared_2040_ = v_isSharedCheck_2044_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_a_2037_);
lean_dec(v___x_1973_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2044_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2042_; 
if (v_isShared_2040_ == 0)
{
v___x_2042_ = v___x_2039_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v_a_2037_);
v___x_2042_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
return v___x_2042_;
}
}
}
}
}
else
{
lean_object* v_a_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2052_; 
lean_dec(v_snd_1968_);
lean_dec(v_fst_1967_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2045_ = lean_ctor_get(v___x_1969_, 0);
v_isSharedCheck_2052_ = !lean_is_exclusive(v___x_1969_);
if (v_isSharedCheck_2052_ == 0)
{
v___x_2047_ = v___x_1969_;
v_isShared_2048_ = v_isSharedCheck_2052_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_a_2045_);
lean_dec(v___x_1969_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2052_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___x_2050_; 
if (v_isShared_2048_ == 0)
{
v___x_2050_ = v___x_2047_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v_a_2045_);
v___x_2050_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
return v___x_2050_;
}
}
}
}
else
{
lean_dec(v_a_1965_);
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
}
else
{
lean_object* v_a_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2061_; 
lean_dec(v_snd_1963_);
lean_dec(v_fst_1962_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2054_ = lean_ctor_get(v___x_1964_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v___x_1964_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2056_ = v___x_1964_;
v_isShared_2057_ = v_isSharedCheck_2061_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_a_2054_);
lean_dec(v___x_1964_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2061_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v___x_2059_; 
if (v_isShared_2057_ == 0)
{
v___x_2059_ = v___x_2056_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v_a_2054_);
v___x_2059_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
return v___x_2059_;
}
}
}
}
else
{
lean_dec(v_a_1960_);
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_as_x27_1909_ = v_tail_1925_;
v_b_1910_ = v___x_1926_;
goto _start;
}
}
else
{
lean_object* v_a_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2070_; 
lean_dec(v_a_1946_);
lean_dec(v_a_1944_);
v_a_2063_ = lean_ctor_get(v___x_1959_, 0);
v_isSharedCheck_2070_ = !lean_is_exclusive(v___x_1959_);
if (v_isSharedCheck_2070_ == 0)
{
v___x_2065_ = v___x_1959_;
v_isShared_2066_ = v_isSharedCheck_2070_;
goto v_resetjp_2064_;
}
else
{
lean_inc(v_a_2063_);
lean_dec(v___x_1959_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2070_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v___x_2068_; 
if (v_isShared_2066_ == 0)
{
v___x_2068_ = v___x_2065_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v_a_2063_);
v___x_2068_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
return v___x_2068_;
}
}
}
}
}
else
{
lean_object* v_a_2136_; lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2143_; 
lean_dec(v_a_1944_);
v_a_2136_ = lean_ctor_get(v___x_1945_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_2143_ == 0)
{
v___x_2138_ = v___x_1945_;
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
else
{
lean_inc(v_a_2136_);
lean_dec(v___x_1945_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
lean_object* v___x_2141_; 
if (v_isShared_2139_ == 0)
{
v___x_2141_ = v___x_2138_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_a_2136_);
v___x_2141_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
return v___x_2141_;
}
}
}
}
else
{
lean_object* v_a_2144_; lean_object* v___x_2146_; uint8_t v_isShared_2147_; uint8_t v_isSharedCheck_2151_; 
v_a_2144_ = lean_ctor_get(v___x_1943_, 0);
v_isSharedCheck_2151_ = !lean_is_exclusive(v___x_1943_);
if (v_isSharedCheck_2151_ == 0)
{
v___x_2146_ = v___x_1943_;
v_isShared_2147_ = v_isSharedCheck_2151_;
goto v_resetjp_2145_;
}
else
{
lean_inc(v_a_2144_);
lean_dec(v___x_1943_);
v___x_2146_ = lean_box(0);
v_isShared_2147_ = v_isSharedCheck_2151_;
goto v_resetjp_2145_;
}
v_resetjp_2145_:
{
lean_object* v___x_2149_; 
if (v_isShared_2147_ == 0)
{
v___x_2149_ = v___x_2146_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v_a_2144_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg___boxed(lean_object* v_as_x27_2152_, lean_object* v_b_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_){
_start:
{
lean_object* v_res_2166_; 
v_res_2166_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_2152_, v_b_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_);
lean_dec(v___y_2164_);
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec(v_as_x27_2152_);
return v_res_2166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v___f_2180_; lean_object* v___x_2181_; 
v___f_2180_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___closed__0));
v___x_2181_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2168_, v_a_2169_, v_a_2177_);
if (lean_obj_tag(v___x_2181_) == 0)
{
lean_object* v_a_2182_; lean_object* v_propagate_2183_; lean_object* v___x_2184_; 
v_a_2182_ = lean_ctor_get(v___x_2181_, 0);
lean_inc(v_a_2182_);
lean_dec_ref_known(v___x_2181_, 1);
v_propagate_2183_ = lean_ctor_get(v_a_2182_, 11);
lean_inc(v_propagate_2183_);
lean_dec(v_a_2182_);
v___x_2184_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_2180_, v_a_2168_, v_a_2169_);
if (lean_obj_tag(v___x_2184_) == 0)
{
lean_object* v___x_2185_; lean_object* v___x_2186_; 
lean_dec_ref_known(v___x_2184_, 1);
v___x_2185_ = lean_box(0);
v___x_2186_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_propagate_2183_, v___x_2185_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v_a_2178_);
lean_dec(v_propagate_2183_);
if (lean_obj_tag(v___x_2186_) == 0)
{
lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2193_; 
v_isSharedCheck_2193_ = !lean_is_exclusive(v___x_2186_);
if (v_isSharedCheck_2193_ == 0)
{
lean_object* v_unused_2194_; 
v_unused_2194_ = lean_ctor_get(v___x_2186_, 0);
lean_dec(v_unused_2194_);
v___x_2188_ = v___x_2186_;
v_isShared_2189_ = v_isSharedCheck_2193_;
goto v_resetjp_2187_;
}
else
{
lean_dec(v___x_2186_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2193_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
lean_object* v___x_2191_; 
if (v_isShared_2189_ == 0)
{
lean_ctor_set(v___x_2188_, 0, v___x_2185_);
v___x_2191_ = v___x_2188_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2192_; 
v_reuseFailAlloc_2192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2192_, 0, v___x_2185_);
v___x_2191_ = v_reuseFailAlloc_2192_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
return v___x_2191_;
}
}
}
else
{
return v___x_2186_;
}
}
else
{
lean_dec(v_propagate_2183_);
return v___x_2184_;
}
}
else
{
lean_object* v_a_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2202_; 
v_a_2195_ = lean_ctor_get(v___x_2181_, 0);
v_isSharedCheck_2202_ = !lean_is_exclusive(v___x_2181_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2197_ = v___x_2181_;
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_a_2195_);
lean_dec(v___x_2181_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2200_; 
if (v_isShared_2198_ == 0)
{
v___x_2200_ = v___x_2197_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v_a_2195_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
return v___x_2200_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending___boxed(lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_, v_a_2212_, v_a_2213_);
lean_dec(v_a_2213_);
lean_dec_ref(v_a_2212_);
lean_dec(v_a_2211_);
lean_dec_ref(v_a_2210_);
lean_dec(v_a_2209_);
lean_dec_ref(v_a_2208_);
lean_dec(v_a_2207_);
lean_dec_ref(v_a_2206_);
lean_dec(v_a_2205_);
lean_dec(v_a_2204_);
lean_dec(v_a_2203_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(lean_object* v_as_2216_, lean_object* v_as_x27_2217_, lean_object* v_b_2218_, lean_object* v_a_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v___x_2232_; 
v___x_2232_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___redArg(v_as_x27_2217_, v_b_2218_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0___boxed(lean_object* v_as_2233_, lean_object* v_as_x27_2234_, lean_object* v_b_2235_, lean_object* v_a_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending_spec__0(v_as_2233_, v_as_x27_2234_, v_b_2235_, v_a_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
lean_dec(v___y_2247_);
lean_dec_ref(v___y_2246_);
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec_ref(v___y_2242_);
lean_dec(v___y_2241_);
lean_dec_ref(v___y_2240_);
lean_dec(v___y_2239_);
lean_dec(v___y_2238_);
lean_dec(v___y_2237_);
lean_dec(v_as_x27_2234_);
lean_dec(v_as_2233_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(lean_object* v_e_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_){
_start:
{
lean_object* v___x_2258_; 
v___x_2258_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2251_, v_a_2255_);
if (lean_obj_tag(v___x_2258_) == 0)
{
lean_object* v_a_2259_; lean_object* v_termMapInv_2260_; lean_object* v___x_2261_; 
v_a_2259_ = lean_ctor_get(v___x_2258_, 0);
lean_inc(v_a_2259_);
lean_dec_ref_known(v___x_2258_, 1);
v_termMapInv_2260_ = lean_ctor_get(v_a_2259_, 4);
lean_inc_ref(v_termMapInv_2260_);
lean_dec(v_a_2259_);
v___x_2261_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2260_, v_e_2250_);
lean_dec_ref(v_termMapInv_2260_);
if (lean_obj_tag(v___x_2261_) == 1)
{
lean_object* v_val_2262_; lean_object* v_fst_2263_; lean_object* v___x_2264_; 
lean_dec_ref(v_e_2250_);
v_val_2262_ = lean_ctor_get(v___x_2261_, 0);
lean_inc(v_val_2262_);
lean_dec_ref_known(v___x_2261_, 1);
v_fst_2263_ = lean_ctor_get(v_val_2262_, 0);
lean_inc(v_fst_2263_);
lean_dec(v_val_2262_);
v___x_2264_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_2263_, v_a_2251_);
if (lean_obj_tag(v___x_2264_) == 0)
{
lean_object* v_a_2265_; uint8_t v___x_2266_; 
v_a_2265_ = lean_ctor_get(v___x_2264_, 0);
v___x_2266_ = lean_unbox(v_a_2265_);
if (v___x_2266_ == 0)
{
lean_dec(v_fst_2263_);
return v___x_2264_;
}
else
{
lean_object* v___x_2267_; 
lean_dec_ref_known(v___x_2264_, 1);
v___x_2267_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_fst_2263_, v_a_2251_, v_a_2252_, v_a_2253_, v_a_2254_, v_a_2255_, v_a_2256_);
return v___x_2267_;
}
}
else
{
lean_dec(v_fst_2263_);
return v___x_2264_;
}
}
else
{
lean_object* v___x_2268_; 
lean_dec(v___x_2261_);
v___x_2268_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2250_, v_a_2251_);
if (lean_obj_tag(v___x_2268_) == 0)
{
lean_object* v_a_2269_; uint8_t v___x_2270_; 
v_a_2269_ = lean_ctor_get(v___x_2268_, 0);
v___x_2270_ = lean_unbox(v_a_2269_);
if (v___x_2270_ == 0)
{
lean_dec_ref(v_e_2250_);
return v___x_2268_;
}
else
{
lean_object* v___x_2271_; 
lean_dec_ref_known(v___x_2268_, 1);
v___x_2271_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_2250_, v_a_2251_, v_a_2252_, v_a_2253_, v_a_2254_, v_a_2255_, v_a_2256_);
return v___x_2271_;
}
}
else
{
lean_dec_ref(v_e_2250_);
return v___x_2268_;
}
}
}
else
{
lean_object* v_a_2272_; lean_object* v___x_2274_; uint8_t v_isShared_2275_; uint8_t v_isSharedCheck_2279_; 
lean_dec_ref(v_e_2250_);
v_a_2272_ = lean_ctor_get(v___x_2258_, 0);
v_isSharedCheck_2279_ = !lean_is_exclusive(v___x_2258_);
if (v_isSharedCheck_2279_ == 0)
{
v___x_2274_ = v___x_2258_;
v_isShared_2275_ = v_isSharedCheck_2279_;
goto v_resetjp_2273_;
}
else
{
lean_inc(v_a_2272_);
lean_dec(v___x_2258_);
v___x_2274_ = lean_box(0);
v_isShared_2275_ = v_isSharedCheck_2279_;
goto v_resetjp_2273_;
}
v_resetjp_2273_:
{
lean_object* v___x_2277_; 
if (v_isShared_2275_ == 0)
{
v___x_2277_ = v___x_2274_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v_a_2272_);
v___x_2277_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
return v___x_2277_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg___boxed(lean_object* v_e_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_){
_start:
{
lean_object* v_res_2288_; 
v_res_2288_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_);
lean_dec(v_a_2286_);
lean_dec_ref(v_a_2285_);
lean_dec(v_a_2284_);
lean_dec_ref(v_a_2283_);
lean_dec_ref(v_a_2282_);
lean_dec(v_a_2281_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(lean_object* v_e_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_){
_start:
{
lean_object* v___x_2302_; 
v___x_2302_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2289_, v_a_2291_, v_a_2295_, v_a_2297_, v_a_2298_, v_a_2299_, v_a_2300_);
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___boxed(lean_object* v_e_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_){
_start:
{
lean_object* v_res_2316_; 
v_res_2316_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue(v_e_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_);
lean_dec(v_a_2314_);
lean_dec_ref(v_a_2313_);
lean_dec(v_a_2312_);
lean_dec_ref(v_a_2311_);
lean_dec(v_a_2310_);
lean_dec_ref(v_a_2309_);
lean_dec(v_a_2308_);
lean_dec_ref(v_a_2307_);
lean_dec(v_a_2306_);
lean_dec(v_a_2305_);
lean_dec(v_a_2304_);
return v_res_2316_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2(void){
_start:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; 
v___x_2323_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_2324_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_2325_ = l_Lean_Name_append(v___x_2324_, v___x_2323_);
return v___x_2325_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4(void){
_start:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2327_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__3));
v___x_2328_ = l_Lean_stringToMessageData(v___x_2327_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(lean_object* v_u_2330_, lean_object* v_v_2331_, lean_object* v_k_2332_, lean_object* v_c_2333_, lean_object* v_e_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_){
_start:
{
lean_object* v___x_2347_; 
lean_inc_ref(v_e_2334_);
v___x_2347_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyTrue___redArg(v_e_2334_, v_a_2336_, v_a_2340_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2347_) == 0)
{
lean_object* v_a_2348_; lean_object* v___x_2350_; uint8_t v_isShared_2351_; uint8_t v_isSharedCheck_2447_; 
v_a_2348_ = lean_ctor_get(v___x_2347_, 0);
v_isSharedCheck_2447_ = !lean_is_exclusive(v___x_2347_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2350_ = v___x_2347_;
v_isShared_2351_ = v_isSharedCheck_2447_;
goto v_resetjp_2349_;
}
else
{
lean_inc(v_a_2348_);
lean_dec(v___x_2347_);
v___x_2350_ = lean_box(0);
v_isShared_2351_ = v_isSharedCheck_2447_;
goto v_resetjp_2349_;
}
v_resetjp_2349_:
{
uint8_t v___x_2352_; 
v___x_2352_ = lean_unbox(v_a_2348_);
lean_dec(v_a_2348_);
if (v___x_2352_ == 0)
{
lean_object* v_toCold_2353_; lean_object* v_options_2354_; lean_object* v_inheritedTraceOptions_2355_; uint8_t v_hasTrace_2356_; lean_object* v___x_2357_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2362_; lean_object* v___y_2363_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v___y_2369_; 
v_toCold_2353_ = lean_ctor_get(v_a_2344_, 0);
v_options_2354_ = lean_ctor_get(v_toCold_2353_, 2);
v_inheritedTraceOptions_2355_ = lean_ctor_get(v_toCold_2353_, 11);
v_hasTrace_2356_ = lean_ctor_get_uint8(v_options_2354_, sizeof(void*)*1);
v___x_2357_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_2333_);
if (v_hasTrace_2356_ == 0)
{
v___y_2359_ = v_a_2335_;
v___y_2360_ = v_a_2336_;
v___y_2361_ = v_a_2337_;
v___y_2362_ = v_a_2338_;
v___y_2363_ = v_a_2339_;
v___y_2364_ = v_a_2340_;
v___y_2365_ = v_a_2341_;
v___y_2366_ = v_a_2342_;
v___y_2367_ = v_a_2343_;
v___y_2368_ = v_a_2344_;
v___y_2369_ = v_a_2345_;
goto v___jp_2358_;
}
else
{
lean_object* v___x_2377_; lean_object* v___x_2378_; uint8_t v___x_2379_; 
v___x_2377_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__1));
v___x_2378_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__2);
v___x_2379_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2355_, v_options_2354_, v___x_2378_);
if (v___x_2379_ == 0)
{
v___y_2359_ = v_a_2335_;
v___y_2360_ = v_a_2336_;
v___y_2361_ = v_a_2337_;
v___y_2362_ = v_a_2338_;
v___y_2363_ = v_a_2339_;
v___y_2364_ = v_a_2340_;
v___y_2365_ = v_a_2341_;
v___y_2366_ = v_a_2342_;
v___y_2367_ = v_a_2343_;
v___y_2368_ = v_a_2344_;
v___y_2369_ = v_a_2345_;
goto v___jp_2358_;
}
else
{
lean_object* v___x_2380_; 
v___x_2380_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2330_, v_a_2335_, v_a_2336_, v_a_2344_);
if (lean_obj_tag(v___x_2380_) == 0)
{
lean_object* v_a_2381_; lean_object* v___x_2382_; 
v_a_2381_ = lean_ctor_get(v___x_2380_, 0);
lean_inc(v_a_2381_);
lean_dec_ref_known(v___x_2380_, 1);
v___x_2382_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2331_, v_a_2335_, v_a_2336_, v_a_2344_);
if (lean_obj_tag(v___x_2382_) == 0)
{
lean_object* v_a_2383_; lean_object* v___x_2384_; 
v_a_2383_ = lean_ctor_get(v___x_2382_, 0);
lean_inc(v_a_2383_);
lean_dec_ref_known(v___x_2382_, 1);
v___x_2384_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_2333_, v_a_2335_, v_a_2336_, v_a_2344_);
if (lean_obj_tag(v___x_2384_) == 0)
{
lean_object* v_a_2385_; lean_object* v_k_2386_; uint8_t v_strict_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___y_2404_; 
v_a_2385_ = lean_ctor_get(v___x_2384_, 0);
lean_inc(v_a_2385_);
lean_dec_ref_known(v___x_2384_, 1);
v_k_2386_ = lean_ctor_get(v_k_2332_, 0);
v_strict_2387_ = lean_ctor_get_uint8(v_k_2332_, sizeof(void*)*1);
v___x_2388_ = l_Lean_MessageData_ofExpr(v_a_2381_);
v___x_2389_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2399_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2399_, 0, v___x_2388_);
lean_ctor_set(v___x_2399_, 1, v___x_2389_);
v___x_2400_ = l_Lean_MessageData_ofExpr(v_a_2383_);
v___x_2401_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2399_);
lean_ctor_set(v___x_2401_, 1, v___x_2400_);
v___x_2402_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2401_);
lean_ctor_set(v___x_2402_, 1, v___x_2389_);
if (v_strict_2387_ == 0)
{
lean_object* v___x_2415_; 
v___x_2415_ = l_Int_repr(v_k_2386_);
v___y_2404_ = v___x_2415_;
goto v___jp_2403_;
}
else
{
lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v___x_2416_ = l_Int_repr(v_k_2386_);
v___x_2417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2418_ = lean_string_append(v___x_2416_, v___x_2417_);
v___y_2404_ = v___x_2418_;
goto v___jp_2403_;
}
v___jp_2390_:
{
lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; 
v___x_2393_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2393_, 0, v___y_2392_);
v___x_2394_ = l_Lean_MessageData_ofFormat(v___x_2393_);
v___x_2395_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2395_, 0, v___y_2391_);
lean_ctor_set(v___x_2395_, 1, v___x_2394_);
v___x_2396_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
lean_ctor_set(v___x_2396_, 1, v___x_2389_);
v___x_2397_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
lean_ctor_set(v___x_2397_, 1, v_a_2385_);
v___x_2398_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_2377_, v___x_2397_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_);
if (lean_obj_tag(v___x_2398_) == 0)
{
lean_dec_ref_known(v___x_2398_, 1);
v___y_2359_ = v_a_2335_;
v___y_2360_ = v_a_2336_;
v___y_2361_ = v_a_2337_;
v___y_2362_ = v_a_2338_;
v___y_2363_ = v_a_2339_;
v___y_2364_ = v_a_2340_;
v___y_2365_ = v_a_2341_;
v___y_2366_ = v_a_2342_;
v___y_2367_ = v_a_2343_;
v___y_2368_ = v_a_2344_;
v___y_2369_ = v_a_2345_;
goto v___jp_2358_;
}
else
{
lean_dec_ref(v___x_2357_);
lean_del_object(v___x_2350_);
lean_dec_ref(v_e_2334_);
lean_dec_ref(v_c_2333_);
lean_dec(v_v_2331_);
lean_dec(v_u_2330_);
return v___x_2398_;
}
}
v___jp_2403_:
{
lean_object* v_k_2405_; uint8_t v_strict_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; 
v_k_2405_ = lean_ctor_get(v___x_2357_, 0);
v_strict_2406_ = lean_ctor_get_uint8(v___x_2357_, sizeof(void*)*1);
v___x_2407_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2407_, 0, v___y_2404_);
v___x_2408_ = l_Lean_MessageData_ofFormat(v___x_2407_);
v___x_2409_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2402_);
lean_ctor_set(v___x_2409_, 1, v___x_2408_);
v___x_2410_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2410_, 0, v___x_2409_);
lean_ctor_set(v___x_2410_, 1, v___x_2389_);
if (v_strict_2406_ == 0)
{
lean_object* v___x_2411_; 
v___x_2411_ = l_Int_repr(v_k_2405_);
v___y_2391_ = v___x_2410_;
v___y_2392_ = v___x_2411_;
goto v___jp_2390_;
}
else
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
v___x_2412_ = l_Int_repr(v_k_2405_);
v___x_2413_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2414_ = lean_string_append(v___x_2412_, v___x_2413_);
v___y_2391_ = v___x_2410_;
v___y_2392_ = v___x_2414_;
goto v___jp_2390_;
}
}
}
else
{
lean_object* v_a_2419_; lean_object* v___x_2421_; uint8_t v_isShared_2422_; uint8_t v_isSharedCheck_2426_; 
lean_dec(v_a_2383_);
lean_dec(v_a_2381_);
lean_dec_ref(v___x_2357_);
lean_del_object(v___x_2350_);
lean_dec_ref(v_e_2334_);
lean_dec_ref(v_c_2333_);
lean_dec(v_v_2331_);
lean_dec(v_u_2330_);
v_a_2419_ = lean_ctor_get(v___x_2384_, 0);
v_isSharedCheck_2426_ = !lean_is_exclusive(v___x_2384_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2421_ = v___x_2384_;
v_isShared_2422_ = v_isSharedCheck_2426_;
goto v_resetjp_2420_;
}
else
{
lean_inc(v_a_2419_);
lean_dec(v___x_2384_);
v___x_2421_ = lean_box(0);
v_isShared_2422_ = v_isSharedCheck_2426_;
goto v_resetjp_2420_;
}
v_resetjp_2420_:
{
lean_object* v___x_2424_; 
if (v_isShared_2422_ == 0)
{
v___x_2424_ = v___x_2421_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v_a_2419_);
v___x_2424_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
return v___x_2424_;
}
}
}
}
else
{
lean_object* v_a_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2434_; 
lean_dec(v_a_2381_);
lean_dec_ref(v___x_2357_);
lean_del_object(v___x_2350_);
lean_dec_ref(v_e_2334_);
lean_dec_ref(v_c_2333_);
lean_dec(v_v_2331_);
lean_dec(v_u_2330_);
v_a_2427_ = lean_ctor_get(v___x_2382_, 0);
v_isSharedCheck_2434_ = !lean_is_exclusive(v___x_2382_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2429_ = v___x_2382_;
v_isShared_2430_ = v_isSharedCheck_2434_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_a_2427_);
lean_dec(v___x_2382_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2434_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v___x_2432_; 
if (v_isShared_2430_ == 0)
{
v___x_2432_ = v___x_2429_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v_a_2427_);
v___x_2432_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
return v___x_2432_;
}
}
}
}
else
{
lean_object* v_a_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2442_; 
lean_dec_ref(v___x_2357_);
lean_del_object(v___x_2350_);
lean_dec_ref(v_e_2334_);
lean_dec_ref(v_c_2333_);
lean_dec(v_v_2331_);
lean_dec(v_u_2330_);
v_a_2435_ = lean_ctor_get(v___x_2380_, 0);
v_isSharedCheck_2442_ = !lean_is_exclusive(v___x_2380_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2437_ = v___x_2380_;
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_a_2435_);
lean_dec(v___x_2380_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
lean_object* v___x_2440_; 
if (v_isShared_2438_ == 0)
{
v___x_2440_ = v___x_2437_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_a_2435_);
v___x_2440_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
return v___x_2440_;
}
}
}
}
}
v___jp_2358_:
{
uint8_t v___x_2370_; 
v___x_2370_ = l_Lean_Meta_Grind_Order_instDecidableLEWeight(v_k_2332_, v___x_2357_);
if (v___x_2370_ == 0)
{
lean_object* v___x_2371_; lean_object* v___x_2373_; 
lean_dec_ref(v___x_2357_);
lean_dec_ref(v_e_2334_);
lean_dec_ref(v_c_2333_);
lean_dec(v_v_2331_);
lean_dec(v_u_2330_);
v___x_2371_ = lean_box(0);
if (v_isShared_2351_ == 0)
{
lean_ctor_set(v___x_2350_, 0, v___x_2371_);
v___x_2373_ = v___x_2350_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v___x_2371_);
v___x_2373_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
return v___x_2373_;
}
}
else
{
lean_object* v___x_2375_; lean_object* v___x_2376_; 
lean_del_object(v___x_2350_);
v___x_2375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2375_, 0, v_c_2333_);
lean_ctor_set(v___x_2375_, 1, v_e_2334_);
lean_ctor_set(v___x_2375_, 2, v_u_2330_);
lean_ctor_set(v___x_2375_, 3, v_v_2331_);
lean_ctor_set(v___x_2375_, 4, v___x_2357_);
v___x_2376_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2375_, v___y_2359_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_);
return v___x_2376_;
}
}
}
else
{
lean_object* v___x_2443_; lean_object* v___x_2445_; 
lean_dec_ref(v_e_2334_);
lean_dec_ref(v_c_2333_);
lean_dec(v_v_2331_);
lean_dec(v_u_2330_);
v___x_2443_ = lean_box(0);
if (v_isShared_2351_ == 0)
{
lean_ctor_set(v___x_2350_, 0, v___x_2443_);
v___x_2445_ = v___x_2350_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2446_; 
v_reuseFailAlloc_2446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2446_, 0, v___x_2443_);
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
else
{
lean_object* v_a_2448_; lean_object* v___x_2450_; uint8_t v_isShared_2451_; uint8_t v_isSharedCheck_2455_; 
lean_dec_ref(v_e_2334_);
lean_dec_ref(v_c_2333_);
lean_dec(v_v_2331_);
lean_dec(v_u_2330_);
v_a_2448_ = lean_ctor_get(v___x_2347_, 0);
v_isSharedCheck_2455_ = !lean_is_exclusive(v___x_2347_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2450_ = v___x_2347_;
v_isShared_2451_ = v_isSharedCheck_2455_;
goto v_resetjp_2449_;
}
else
{
lean_inc(v_a_2448_);
lean_dec(v___x_2347_);
v___x_2450_ = lean_box(0);
v_isShared_2451_ = v_isSharedCheck_2455_;
goto v_resetjp_2449_;
}
v_resetjp_2449_:
{
lean_object* v___x_2453_; 
if (v_isShared_2451_ == 0)
{
v___x_2453_ = v___x_2450_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v_a_2448_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___boxed(lean_object** _args){
lean_object* v_u_2456_ = _args[0];
lean_object* v_v_2457_ = _args[1];
lean_object* v_k_2458_ = _args[2];
lean_object* v_c_2459_ = _args[3];
lean_object* v_e_2460_ = _args[4];
lean_object* v_a_2461_ = _args[5];
lean_object* v_a_2462_ = _args[6];
lean_object* v_a_2463_ = _args[7];
lean_object* v_a_2464_ = _args[8];
lean_object* v_a_2465_ = _args[9];
lean_object* v_a_2466_ = _args[10];
lean_object* v_a_2467_ = _args[11];
lean_object* v_a_2468_ = _args[12];
lean_object* v_a_2469_ = _args[13];
lean_object* v_a_2470_ = _args[14];
lean_object* v_a_2471_ = _args[15];
lean_object* v_a_2472_ = _args[16];
_start:
{
lean_object* v_res_2473_; 
v_res_2473_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_2456_, v_v_2457_, v_k_2458_, v_c_2459_, v_e_2460_, v_a_2461_, v_a_2462_, v_a_2463_, v_a_2464_, v_a_2465_, v_a_2466_, v_a_2467_, v_a_2468_, v_a_2469_, v_a_2470_, v_a_2471_);
lean_dec(v_a_2471_);
lean_dec_ref(v_a_2470_);
lean_dec(v_a_2469_);
lean_dec_ref(v_a_2468_);
lean_dec(v_a_2467_);
lean_dec_ref(v_a_2466_);
lean_dec(v_a_2465_);
lean_dec_ref(v_a_2464_);
lean_dec(v_a_2463_);
lean_dec(v_a_2462_);
lean_dec(v_a_2461_);
lean_dec_ref(v_k_2458_);
return v_res_2473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(lean_object* v_e_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_){
_start:
{
lean_object* v___x_2482_; 
v___x_2482_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2475_, v_a_2479_);
if (lean_obj_tag(v___x_2482_) == 0)
{
lean_object* v_a_2483_; lean_object* v_termMapInv_2484_; lean_object* v___x_2485_; 
v_a_2483_ = lean_ctor_get(v___x_2482_, 0);
lean_inc(v_a_2483_);
lean_dec_ref_known(v___x_2482_, 1);
v_termMapInv_2484_ = lean_ctor_get(v_a_2483_, 4);
lean_inc_ref(v_termMapInv_2484_);
lean_dec(v_a_2483_);
v___x_2485_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2484_, v_e_2474_);
lean_dec_ref(v_termMapInv_2484_);
if (lean_obj_tag(v___x_2485_) == 1)
{
lean_object* v_val_2486_; lean_object* v_fst_2487_; lean_object* v___x_2488_; 
lean_dec_ref(v_e_2474_);
v_val_2486_ = lean_ctor_get(v___x_2485_, 0);
lean_inc(v_val_2486_);
lean_dec_ref_known(v___x_2485_, 1);
v_fst_2487_ = lean_ctor_get(v_val_2486_, 0);
lean_inc(v_fst_2487_);
lean_dec(v_val_2486_);
v___x_2488_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_fst_2487_, v_a_2475_);
if (lean_obj_tag(v___x_2488_) == 0)
{
lean_object* v_a_2489_; uint8_t v___x_2490_; 
v_a_2489_ = lean_ctor_get(v___x_2488_, 0);
v___x_2490_ = lean_unbox(v_a_2489_);
if (v___x_2490_ == 0)
{
lean_dec(v_fst_2487_);
return v___x_2488_;
}
else
{
lean_object* v___x_2491_; 
lean_dec_ref_known(v___x_2488_, 1);
v___x_2491_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_fst_2487_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_);
return v___x_2491_;
}
}
else
{
lean_dec(v_fst_2487_);
return v___x_2488_;
}
}
else
{
lean_object* v___x_2492_; 
lean_dec(v___x_2485_);
v___x_2492_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_2474_, v_a_2475_);
if (lean_obj_tag(v___x_2492_) == 0)
{
lean_object* v_a_2493_; uint8_t v___x_2494_; 
v_a_2493_ = lean_ctor_get(v___x_2492_, 0);
v___x_2494_ = lean_unbox(v_a_2493_);
if (v___x_2494_ == 0)
{
lean_dec_ref(v_e_2474_);
return v___x_2492_;
}
else
{
lean_object* v___x_2495_; 
lean_dec_ref_known(v___x_2492_, 1);
v___x_2495_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_);
return v___x_2495_;
}
}
else
{
lean_dec_ref(v_e_2474_);
return v___x_2492_;
}
}
}
else
{
lean_object* v_a_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2503_; 
lean_dec_ref(v_e_2474_);
v_a_2496_ = lean_ctor_get(v___x_2482_, 0);
v_isSharedCheck_2503_ = !lean_is_exclusive(v___x_2482_);
if (v_isSharedCheck_2503_ == 0)
{
v___x_2498_ = v___x_2482_;
v_isShared_2499_ = v_isSharedCheck_2503_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_a_2496_);
lean_dec(v___x_2482_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2503_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v___x_2501_; 
if (v_isShared_2499_ == 0)
{
v___x_2501_ = v___x_2498_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v_a_2496_);
v___x_2501_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
return v___x_2501_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg___boxed(lean_object* v_e_2504_, lean_object* v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2504_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_);
lean_dec(v_a_2510_);
lean_dec_ref(v_a_2509_);
lean_dec(v_a_2508_);
lean_dec_ref(v_a_2507_);
lean_dec_ref(v_a_2506_);
lean_dec(v_a_2505_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(lean_object* v_e_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_){
_start:
{
lean_object* v___x_2526_; 
v___x_2526_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2513_, v_a_2515_, v_a_2519_, v_a_2521_, v_a_2522_, v_a_2523_, v_a_2524_);
return v___x_2526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___boxed(lean_object* v_e_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_){
_start:
{
lean_object* v_res_2540_; 
v_res_2540_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse(v_e_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_);
lean_dec(v_a_2538_);
lean_dec_ref(v_a_2537_);
lean_dec(v_a_2536_);
lean_dec_ref(v_a_2535_);
lean_dec(v_a_2534_);
lean_dec_ref(v_a_2533_);
lean_dec(v_a_2532_);
lean_dec_ref(v_a_2531_);
lean_dec(v_a_2530_);
lean_dec(v_a_2529_);
lean_dec(v_a_2528_);
return v_res_2540_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2(void){
_start:
{
lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
v___x_2547_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2548_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_2549_ = l_Lean_Name_append(v___x_2548_, v___x_2547_);
return v___x_2549_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4(void){
_start:
{
lean_object* v___x_2551_; lean_object* v___x_2552_; 
v___x_2551_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__3));
v___x_2552_ = l_Lean_stringToMessageData(v___x_2551_);
return v___x_2552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(lean_object* v_u_2553_, lean_object* v_v_2554_, lean_object* v_k_2555_, lean_object* v_c_2556_, lean_object* v_e_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_){
_start:
{
lean_object* v___x_2570_; 
lean_inc_ref(v_e_2557_);
v___x_2570_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isAlreadyFalse___redArg(v_e_2557_, v_a_2559_, v_a_2563_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
if (lean_obj_tag(v___x_2570_) == 0)
{
lean_object* v_a_2571_; lean_object* v___x_2573_; uint8_t v_isShared_2574_; uint8_t v_isSharedCheck_2672_; 
v_a_2571_ = lean_ctor_get(v___x_2570_, 0);
v_isSharedCheck_2672_ = !lean_is_exclusive(v___x_2570_);
if (v_isSharedCheck_2672_ == 0)
{
v___x_2573_ = v___x_2570_;
v_isShared_2574_ = v_isSharedCheck_2672_;
goto v_resetjp_2572_;
}
else
{
lean_inc(v_a_2571_);
lean_dec(v___x_2570_);
v___x_2573_ = lean_box(0);
v_isShared_2574_ = v_isSharedCheck_2672_;
goto v_resetjp_2572_;
}
v_resetjp_2572_:
{
uint8_t v___x_2575_; 
v___x_2575_ = lean_unbox(v_a_2571_);
lean_dec(v_a_2571_);
if (v___x_2575_ == 0)
{
lean_object* v_toCold_2576_; lean_object* v_options_2577_; lean_object* v_inheritedTraceOptions_2578_; uint8_t v_hasTrace_2579_; lean_object* v___x_2580_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; 
v_toCold_2576_ = lean_ctor_get(v_a_2567_, 0);
v_options_2577_ = lean_ctor_get(v_toCold_2576_, 2);
v_inheritedTraceOptions_2578_ = lean_ctor_get(v_toCold_2576_, 11);
v_hasTrace_2579_ = lean_ctor_get_uint8(v_options_2577_, sizeof(void*)*1);
v___x_2580_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_2556_);
if (v_hasTrace_2579_ == 0)
{
v___y_2582_ = v_a_2558_;
v___y_2583_ = v_a_2559_;
v___y_2584_ = v_a_2560_;
v___y_2585_ = v_a_2561_;
v___y_2586_ = v_a_2562_;
v___y_2587_ = v_a_2563_;
v___y_2588_ = v_a_2564_;
v___y_2589_ = v_a_2565_;
v___y_2590_ = v_a_2566_;
v___y_2591_ = v_a_2567_;
v___y_2592_ = v_a_2568_;
goto v___jp_2581_;
}
else
{
lean_object* v___x_2601_; lean_object* v___x_2602_; uint8_t v___x_2603_; 
v___x_2601_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__1));
v___x_2602_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__2);
v___x_2603_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2578_, v_options_2577_, v___x_2602_);
if (v___x_2603_ == 0)
{
v___y_2582_ = v_a_2558_;
v___y_2583_ = v_a_2559_;
v___y_2584_ = v_a_2560_;
v___y_2585_ = v_a_2561_;
v___y_2586_ = v_a_2562_;
v___y_2587_ = v_a_2563_;
v___y_2588_ = v_a_2564_;
v___y_2589_ = v_a_2565_;
v___y_2590_ = v_a_2566_;
v___y_2591_ = v_a_2567_;
v___y_2592_ = v_a_2568_;
goto v___jp_2581_;
}
else
{
lean_object* v___x_2604_; 
v___x_2604_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2553_, v_a_2558_, v_a_2559_, v_a_2567_);
if (lean_obj_tag(v___x_2604_) == 0)
{
lean_object* v_a_2605_; lean_object* v___x_2606_; 
v_a_2605_ = lean_ctor_get(v___x_2604_, 0);
lean_inc(v_a_2605_);
lean_dec_ref_known(v___x_2604_, 1);
v___x_2606_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2554_, v_a_2558_, v_a_2559_, v_a_2567_);
if (lean_obj_tag(v___x_2606_) == 0)
{
lean_object* v_a_2607_; lean_object* v___x_2608_; 
v_a_2607_ = lean_ctor_get(v___x_2606_, 0);
lean_inc(v_a_2607_);
lean_dec_ref_known(v___x_2606_, 1);
v___x_2608_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_2556_, v_a_2558_, v_a_2559_, v_a_2567_);
if (lean_obj_tag(v___x_2608_) == 0)
{
lean_object* v_a_2609_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v_k_2620_; uint8_t v_strict_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___y_2629_; 
v_a_2609_ = lean_ctor_get(v___x_2608_, 0);
lean_inc(v_a_2609_);
lean_dec_ref_known(v___x_2608_, 1);
v_k_2620_ = lean_ctor_get(v_k_2555_, 0);
v_strict_2621_ = lean_ctor_get_uint8(v_k_2555_, sizeof(void*)*1);
v___x_2622_ = l_Lean_MessageData_ofExpr(v_a_2605_);
v___x_2623_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_2624_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2622_);
lean_ctor_set(v___x_2624_, 1, v___x_2623_);
v___x_2625_ = l_Lean_MessageData_ofExpr(v_a_2607_);
v___x_2626_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2626_, 0, v___x_2624_);
lean_ctor_set(v___x_2626_, 1, v___x_2625_);
v___x_2627_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2627_, 0, v___x_2626_);
lean_ctor_set(v___x_2627_, 1, v___x_2623_);
if (v_strict_2621_ == 0)
{
lean_object* v___x_2640_; 
v___x_2640_ = l_Int_repr(v_k_2620_);
v___y_2629_ = v___x_2640_;
goto v___jp_2628_;
}
else
{
lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; 
v___x_2641_ = l_Int_repr(v_k_2620_);
v___x_2642_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2643_ = lean_string_append(v___x_2641_, v___x_2642_);
v___y_2629_ = v___x_2643_;
goto v___jp_2628_;
}
v___jp_2610_:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; 
v___x_2613_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2613_, 0, v___y_2612_);
v___x_2614_ = l_Lean_MessageData_ofFormat(v___x_2613_);
v___x_2615_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2615_, 0, v___y_2611_);
lean_ctor_set(v___x_2615_, 1, v___x_2614_);
v___x_2616_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___closed__4);
v___x_2617_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2615_);
lean_ctor_set(v___x_2617_, 1, v___x_2616_);
v___x_2618_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2617_);
lean_ctor_set(v___x_2618_, 1, v_a_2609_);
v___x_2619_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_2601_, v___x_2618_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
if (lean_obj_tag(v___x_2619_) == 0)
{
lean_dec_ref_known(v___x_2619_, 1);
v___y_2582_ = v_a_2558_;
v___y_2583_ = v_a_2559_;
v___y_2584_ = v_a_2560_;
v___y_2585_ = v_a_2561_;
v___y_2586_ = v_a_2562_;
v___y_2587_ = v_a_2563_;
v___y_2588_ = v_a_2564_;
v___y_2589_ = v_a_2565_;
v___y_2590_ = v_a_2566_;
v___y_2591_ = v_a_2567_;
v___y_2592_ = v_a_2568_;
goto v___jp_2581_;
}
else
{
lean_dec_ref(v___x_2580_);
lean_del_object(v___x_2573_);
lean_dec_ref(v_e_2557_);
lean_dec_ref(v_c_2556_);
lean_dec(v_v_2554_);
lean_dec(v_u_2553_);
return v___x_2619_;
}
}
v___jp_2628_:
{
lean_object* v_k_2630_; uint8_t v_strict_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v_k_2630_ = lean_ctor_get(v___x_2580_, 0);
v_strict_2631_ = lean_ctor_get_uint8(v___x_2580_, sizeof(void*)*1);
v___x_2632_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2632_, 0, v___y_2629_);
v___x_2633_ = l_Lean_MessageData_ofFormat(v___x_2632_);
v___x_2634_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2627_);
lean_ctor_set(v___x_2634_, 1, v___x_2633_);
v___x_2635_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2634_);
lean_ctor_set(v___x_2635_, 1, v___x_2623_);
if (v_strict_2631_ == 0)
{
lean_object* v___x_2636_; 
v___x_2636_ = l_Int_repr(v_k_2630_);
v___y_2611_ = v___x_2635_;
v___y_2612_ = v___x_2636_;
goto v___jp_2610_;
}
else
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; 
v___x_2637_ = l_Int_repr(v_k_2630_);
v___x_2638_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_2639_ = lean_string_append(v___x_2637_, v___x_2638_);
v___y_2611_ = v___x_2635_;
v___y_2612_ = v___x_2639_;
goto v___jp_2610_;
}
}
}
else
{
lean_object* v_a_2644_; lean_object* v___x_2646_; uint8_t v_isShared_2647_; uint8_t v_isSharedCheck_2651_; 
lean_dec(v_a_2607_);
lean_dec(v_a_2605_);
lean_dec_ref(v___x_2580_);
lean_del_object(v___x_2573_);
lean_dec_ref(v_e_2557_);
lean_dec_ref(v_c_2556_);
lean_dec(v_v_2554_);
lean_dec(v_u_2553_);
v_a_2644_ = lean_ctor_get(v___x_2608_, 0);
v_isSharedCheck_2651_ = !lean_is_exclusive(v___x_2608_);
if (v_isSharedCheck_2651_ == 0)
{
v___x_2646_ = v___x_2608_;
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
else
{
lean_inc(v_a_2644_);
lean_dec(v___x_2608_);
v___x_2646_ = lean_box(0);
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
v_resetjp_2645_:
{
lean_object* v___x_2649_; 
if (v_isShared_2647_ == 0)
{
v___x_2649_ = v___x_2646_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v_a_2644_);
v___x_2649_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
return v___x_2649_;
}
}
}
}
else
{
lean_object* v_a_2652_; lean_object* v___x_2654_; uint8_t v_isShared_2655_; uint8_t v_isSharedCheck_2659_; 
lean_dec(v_a_2605_);
lean_dec_ref(v___x_2580_);
lean_del_object(v___x_2573_);
lean_dec_ref(v_e_2557_);
lean_dec_ref(v_c_2556_);
lean_dec(v_v_2554_);
lean_dec(v_u_2553_);
v_a_2652_ = lean_ctor_get(v___x_2606_, 0);
v_isSharedCheck_2659_ = !lean_is_exclusive(v___x_2606_);
if (v_isSharedCheck_2659_ == 0)
{
v___x_2654_ = v___x_2606_;
v_isShared_2655_ = v_isSharedCheck_2659_;
goto v_resetjp_2653_;
}
else
{
lean_inc(v_a_2652_);
lean_dec(v___x_2606_);
v___x_2654_ = lean_box(0);
v_isShared_2655_ = v_isSharedCheck_2659_;
goto v_resetjp_2653_;
}
v_resetjp_2653_:
{
lean_object* v___x_2657_; 
if (v_isShared_2655_ == 0)
{
v___x_2657_ = v___x_2654_;
goto v_reusejp_2656_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_a_2652_);
v___x_2657_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2656_;
}
v_reusejp_2656_:
{
return v___x_2657_;
}
}
}
}
else
{
lean_object* v_a_2660_; lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2667_; 
lean_dec_ref(v___x_2580_);
lean_del_object(v___x_2573_);
lean_dec_ref(v_e_2557_);
lean_dec_ref(v_c_2556_);
lean_dec(v_v_2554_);
lean_dec(v_u_2553_);
v_a_2660_ = lean_ctor_get(v___x_2604_, 0);
v_isSharedCheck_2667_ = !lean_is_exclusive(v___x_2604_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2662_ = v___x_2604_;
v_isShared_2663_ = v_isSharedCheck_2667_;
goto v_resetjp_2661_;
}
else
{
lean_inc(v_a_2660_);
lean_dec(v___x_2604_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2667_;
goto v_resetjp_2661_;
}
v_resetjp_2661_:
{
lean_object* v___x_2665_; 
if (v_isShared_2663_ == 0)
{
v___x_2665_ = v___x_2662_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2666_; 
v_reuseFailAlloc_2666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2666_, 0, v_a_2660_);
v___x_2665_ = v_reuseFailAlloc_2666_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
return v___x_2665_;
}
}
}
}
}
v___jp_2581_:
{
lean_object* v___x_2593_; uint8_t v___x_2594_; 
lean_inc_ref(v___x_2580_);
v___x_2593_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_2555_, v___x_2580_);
v___x_2594_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_2593_);
lean_dec_ref(v___x_2593_);
if (v___x_2594_ == 0)
{
lean_object* v___x_2595_; lean_object* v___x_2597_; 
lean_dec_ref(v___x_2580_);
lean_dec_ref(v_e_2557_);
lean_dec_ref(v_c_2556_);
lean_dec(v_v_2554_);
lean_dec(v_u_2553_);
v___x_2595_ = lean_box(0);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 0, v___x_2595_);
v___x_2597_ = v___x_2573_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2595_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
else
{
lean_object* v___x_2599_; lean_object* v___x_2600_; 
lean_del_object(v___x_2573_);
v___x_2599_ = lean_alloc_ctor(1, 5, 0);
lean_ctor_set(v___x_2599_, 0, v_c_2556_);
lean_ctor_set(v___x_2599_, 1, v_e_2557_);
lean_ctor_set(v___x_2599_, 2, v_u_2553_);
lean_ctor_set(v___x_2599_, 3, v_v_2554_);
lean_ctor_set(v___x_2599_, 4, v___x_2580_);
v___x_2600_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2599_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
return v___x_2600_;
}
}
}
else
{
lean_object* v___x_2668_; lean_object* v___x_2670_; 
lean_dec_ref(v_e_2557_);
lean_dec_ref(v_c_2556_);
lean_dec(v_v_2554_);
lean_dec(v_u_2553_);
v___x_2668_ = lean_box(0);
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 0, v___x_2668_);
v___x_2670_ = v___x_2573_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v___x_2668_);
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
else
{
lean_object* v_a_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2680_; 
lean_dec_ref(v_e_2557_);
lean_dec_ref(v_c_2556_);
lean_dec(v_v_2554_);
lean_dec(v_u_2553_);
v_a_2673_ = lean_ctor_get(v___x_2570_, 0);
v_isSharedCheck_2680_ = !lean_is_exclusive(v___x_2570_);
if (v_isSharedCheck_2680_ == 0)
{
v___x_2675_ = v___x_2570_;
v_isShared_2676_ = v_isSharedCheck_2680_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_a_2673_);
lean_dec(v___x_2570_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2680_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v___x_2678_; 
if (v_isShared_2676_ == 0)
{
v___x_2678_ = v___x_2675_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v_a_2673_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse___boxed(lean_object** _args){
lean_object* v_u_2681_ = _args[0];
lean_object* v_v_2682_ = _args[1];
lean_object* v_k_2683_ = _args[2];
lean_object* v_c_2684_ = _args[3];
lean_object* v_e_2685_ = _args[4];
lean_object* v_a_2686_ = _args[5];
lean_object* v_a_2687_ = _args[6];
lean_object* v_a_2688_ = _args[7];
lean_object* v_a_2689_ = _args[8];
lean_object* v_a_2690_ = _args[9];
lean_object* v_a_2691_ = _args[10];
lean_object* v_a_2692_ = _args[11];
lean_object* v_a_2693_ = _args[12];
lean_object* v_a_2694_ = _args[13];
lean_object* v_a_2695_ = _args[14];
lean_object* v_a_2696_ = _args[15];
lean_object* v_a_2697_ = _args[16];
_start:
{
lean_object* v_res_2698_; 
v_res_2698_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_2681_, v_v_2682_, v_k_2683_, v_c_2684_, v_e_2685_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_, v_a_2695_, v_a_2696_);
lean_dec(v_a_2696_);
lean_dec_ref(v_a_2695_);
lean_dec(v_a_2694_);
lean_dec_ref(v_a_2693_);
lean_dec(v_a_2692_);
lean_dec_ref(v_a_2691_);
lean_dec(v_a_2690_);
lean_dec_ref(v_a_2689_);
lean_dec(v_a_2688_);
lean_dec(v_a_2687_);
lean_dec(v_a_2686_);
lean_dec_ref(v_k_2683_);
return v_res_2698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(lean_object* v_f_2699_, lean_object* v_x_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_){
_start:
{
lean_object* v_fst_2713_; lean_object* v_snd_2714_; lean_object* v___x_2715_; 
v_fst_2713_ = lean_ctor_get(v_x_2700_, 0);
lean_inc(v_fst_2713_);
v_snd_2714_ = lean_ctor_get(v_x_2700_, 1);
lean_inc(v_snd_2714_);
lean_dec_ref(v_x_2700_);
lean_inc(v___y_2711_);
lean_inc_ref(v___y_2710_);
lean_inc(v___y_2709_);
lean_inc_ref(v___y_2708_);
lean_inc(v___y_2707_);
lean_inc_ref(v___y_2706_);
lean_inc(v___y_2705_);
lean_inc_ref(v___y_2704_);
lean_inc(v___y_2703_);
lean_inc(v___y_2702_);
lean_inc(v___y_2701_);
v___x_2715_ = lean_apply_14(v_f_2699_, v_fst_2713_, v_snd_2714_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_, lean_box(0));
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed(lean_object* v_f_2716_, lean_object* v_x_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_){
_start:
{
lean_object* v_res_2730_; 
v_res_2730_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0(v_f_2716_, v_x_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_, v___y_2728_);
lean_dec(v___y_2728_);
lean_dec_ref(v___y_2727_);
lean_dec(v___y_2726_);
lean_dec_ref(v___y_2725_);
lean_dec(v___y_2724_);
lean_dec_ref(v___y_2723_);
lean_dec(v___y_2722_);
lean_dec_ref(v___y_2721_);
lean_dec(v___y_2720_);
lean_dec(v___y_2719_);
lean_dec(v___y_2718_);
return v_res_2730_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0(void){
_start:
{
lean_object* v___x_2731_; 
v___x_2731_ = l_instMonadEIO___redArg();
return v___x_2731_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1(void){
_start:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; 
v___x_2732_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__0);
v___x_2733_ = l_StateRefT_x27_instMonad___redArg(v___x_2732_);
return v___x_2733_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8(void){
_start:
{
lean_object* v___x_2741_; lean_object* v___f_2742_; 
v___x_2741_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_2742_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2742_, 0, v___x_2741_);
return v___f_2742_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9(void){
_start:
{
lean_object* v___f_2743_; lean_object* v___f_2744_; 
v___f_2743_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__8);
v___f_2744_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2744_, 0, v___f_2743_);
lean_closure_set(v___f_2744_, 1, v___f_2743_);
return v___f_2744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(lean_object* v_u_2745_, lean_object* v_v_2746_, lean_object* v_f_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_){
_start:
{
lean_object* v___x_2760_; lean_object* v_toApplicative_2761_; lean_object* v_toFunctor_2762_; lean_object* v_toSeq_2763_; lean_object* v_toSeqLeft_2764_; lean_object* v_toSeqRight_2765_; lean_object* v___f_2766_; lean_object* v___f_2767_; lean_object* v___f_2768_; lean_object* v___f_2769_; lean_object* v___x_2770_; lean_object* v___f_2771_; lean_object* v___f_2772_; lean_object* v___f_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v_toApplicative_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2838_; 
v___x_2760_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__1);
v_toApplicative_2761_ = lean_ctor_get(v___x_2760_, 0);
v_toFunctor_2762_ = lean_ctor_get(v_toApplicative_2761_, 0);
v_toSeq_2763_ = lean_ctor_get(v_toApplicative_2761_, 2);
v_toSeqLeft_2764_ = lean_ctor_get(v_toApplicative_2761_, 3);
v_toSeqRight_2765_ = lean_ctor_get(v_toApplicative_2761_, 4);
v___f_2766_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__2));
v___f_2767_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__3));
lean_inc_ref_n(v_toFunctor_2762_, 2);
v___f_2768_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2768_, 0, v_toFunctor_2762_);
v___f_2769_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2769_, 0, v_toFunctor_2762_);
v___x_2770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2770_, 0, v___f_2768_);
lean_ctor_set(v___x_2770_, 1, v___f_2769_);
lean_inc(v_toSeqRight_2765_);
v___f_2771_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2771_, 0, v_toSeqRight_2765_);
lean_inc(v_toSeqLeft_2764_);
v___f_2772_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2772_, 0, v_toSeqLeft_2764_);
lean_inc(v_toSeq_2763_);
v___f_2773_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2773_, 0, v_toSeq_2763_);
v___x_2774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2774_, 0, v___x_2770_);
lean_ctor_set(v___x_2774_, 1, v___f_2766_);
lean_ctor_set(v___x_2774_, 2, v___f_2773_);
lean_ctor_set(v___x_2774_, 3, v___f_2772_);
lean_ctor_set(v___x_2774_, 4, v___f_2771_);
v___x_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2775_, 0, v___x_2774_);
lean_ctor_set(v___x_2775_, 1, v___f_2767_);
v___x_2776_ = l_StateRefT_x27_instMonad___redArg(v___x_2775_);
v_toApplicative_2777_ = lean_ctor_get(v___x_2776_, 0);
v_isSharedCheck_2838_ = !lean_is_exclusive(v___x_2776_);
if (v_isSharedCheck_2838_ == 0)
{
lean_object* v_unused_2839_; 
v_unused_2839_ = lean_ctor_get(v___x_2776_, 1);
lean_dec(v_unused_2839_);
v___x_2779_ = v___x_2776_;
v_isShared_2780_ = v_isSharedCheck_2838_;
goto v_resetjp_2778_;
}
else
{
lean_inc(v_toApplicative_2777_);
lean_dec(v___x_2776_);
v___x_2779_ = lean_box(0);
v_isShared_2780_ = v_isSharedCheck_2838_;
goto v_resetjp_2778_;
}
v_resetjp_2778_:
{
lean_object* v_toFunctor_2781_; lean_object* v_toSeq_2782_; lean_object* v_toSeqLeft_2783_; lean_object* v_toSeqRight_2784_; lean_object* v___x_2786_; uint8_t v_isShared_2787_; uint8_t v_isSharedCheck_2836_; 
v_toFunctor_2781_ = lean_ctor_get(v_toApplicative_2777_, 0);
v_toSeq_2782_ = lean_ctor_get(v_toApplicative_2777_, 2);
v_toSeqLeft_2783_ = lean_ctor_get(v_toApplicative_2777_, 3);
v_toSeqRight_2784_ = lean_ctor_get(v_toApplicative_2777_, 4);
v_isSharedCheck_2836_ = !lean_is_exclusive(v_toApplicative_2777_);
if (v_isSharedCheck_2836_ == 0)
{
lean_object* v_unused_2837_; 
v_unused_2837_ = lean_ctor_get(v_toApplicative_2777_, 1);
lean_dec(v_unused_2837_);
v___x_2786_ = v_toApplicative_2777_;
v_isShared_2787_ = v_isSharedCheck_2836_;
goto v_resetjp_2785_;
}
else
{
lean_inc(v_toSeqRight_2784_);
lean_inc(v_toSeqLeft_2783_);
lean_inc(v_toSeq_2782_);
lean_inc(v_toFunctor_2781_);
lean_dec(v_toApplicative_2777_);
v___x_2786_ = lean_box(0);
v_isShared_2787_ = v_isSharedCheck_2836_;
goto v_resetjp_2785_;
}
v_resetjp_2785_:
{
lean_object* v___f_2788_; lean_object* v___f_2789_; lean_object* v___f_2790_; lean_object* v___f_2791_; lean_object* v___f_2792_; lean_object* v___x_2793_; lean_object* v___f_2794_; lean_object* v___f_2795_; lean_object* v___f_2796_; lean_object* v___x_2798_; 
v___f_2788_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2788_, 0, v_f_2747_);
v___f_2789_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__4));
v___f_2790_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__5));
lean_inc_ref(v_toFunctor_2781_);
v___f_2791_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2791_, 0, v_toFunctor_2781_);
v___f_2792_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2792_, 0, v_toFunctor_2781_);
v___x_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___f_2791_);
lean_ctor_set(v___x_2793_, 1, v___f_2792_);
v___f_2794_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2794_, 0, v_toSeqRight_2784_);
v___f_2795_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2795_, 0, v_toSeqLeft_2783_);
v___f_2796_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2796_, 0, v_toSeq_2782_);
if (v_isShared_2787_ == 0)
{
lean_ctor_set(v___x_2786_, 4, v___f_2794_);
lean_ctor_set(v___x_2786_, 3, v___f_2795_);
lean_ctor_set(v___x_2786_, 2, v___f_2796_);
lean_ctor_set(v___x_2786_, 1, v___f_2789_);
lean_ctor_set(v___x_2786_, 0, v___x_2793_);
v___x_2798_ = v___x_2786_;
goto v_reusejp_2797_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v___x_2793_);
lean_ctor_set(v_reuseFailAlloc_2835_, 1, v___f_2789_);
lean_ctor_set(v_reuseFailAlloc_2835_, 2, v___f_2796_);
lean_ctor_set(v_reuseFailAlloc_2835_, 3, v___f_2795_);
lean_ctor_set(v_reuseFailAlloc_2835_, 4, v___f_2794_);
v___x_2798_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2797_;
}
v_reusejp_2797_:
{
lean_object* v___x_2800_; 
if (v_isShared_2780_ == 0)
{
lean_ctor_set(v___x_2779_, 1, v___f_2790_);
lean_ctor_set(v___x_2779_, 0, v___x_2798_);
v___x_2800_ = v___x_2779_;
goto v_reusejp_2799_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v___x_2798_);
lean_ctor_set(v_reuseFailAlloc_2834_, 1, v___f_2790_);
v___x_2800_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2799_;
}
v_reusejp_2799_:
{
lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___f_2808_; lean_object* v___x_2809_; 
v___x_2801_ = l_StateRefT_x27_instMonad___redArg(v___x_2800_);
v___x_2802_ = l_ReaderT_instMonad___redArg(v___x_2801_);
v___x_2803_ = l_StateRefT_x27_instMonad___redArg(v___x_2802_);
v___x_2804_ = l_ReaderT_instMonad___redArg(v___x_2803_);
v___x_2805_ = l_ReaderT_instMonad___redArg(v___x_2804_);
v___x_2806_ = l_StateRefT_x27_instMonad___redArg(v___x_2805_);
v___x_2807_ = l_ReaderT_instMonad___redArg(v___x_2806_);
v___f_2808_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__7));
v___x_2809_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_2748_, v_a_2749_, v_a_2757_);
if (lean_obj_tag(v___x_2809_) == 0)
{
lean_object* v_a_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2825_; 
v_a_2810_ = lean_ctor_get(v___x_2809_, 0);
v_isSharedCheck_2825_ = !lean_is_exclusive(v___x_2809_);
if (v_isSharedCheck_2825_ == 0)
{
v___x_2812_ = v___x_2809_;
v_isShared_2813_ = v_isSharedCheck_2825_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_a_2810_);
lean_dec(v___x_2809_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2825_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
lean_object* v___f_2814_; lean_object* v_cnstrsOf_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; 
v___f_2814_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___closed__9);
v_cnstrsOf_2815_ = lean_ctor_get(v_a_2810_, 4);
lean_inc_ref(v_cnstrsOf_2815_);
lean_dec(v_a_2810_);
v___x_2816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2816_, 0, v_u_2745_);
lean_ctor_set(v___x_2816_, 1, v_v_2746_);
v___x_2817_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_2814_, v___f_2808_, v_cnstrsOf_2815_, v___x_2816_);
lean_dec_ref(v_cnstrsOf_2815_);
if (lean_obj_tag(v___x_2817_) == 1)
{
lean_object* v_val_2818_; lean_object* v___x_1500__overap_2819_; lean_object* v___x_2820_; 
lean_del_object(v___x_2812_);
v_val_2818_ = lean_ctor_get(v___x_2817_, 0);
lean_inc(v_val_2818_);
lean_dec_ref_known(v___x_2817_, 1);
v___x_1500__overap_2819_ = l_List_forM___redArg(v___x_2807_, v_val_2818_, v___f_2788_);
lean_inc(v_a_2758_);
lean_inc_ref(v_a_2757_);
lean_inc(v_a_2756_);
lean_inc_ref(v_a_2755_);
lean_inc(v_a_2754_);
lean_inc_ref(v_a_2753_);
lean_inc(v_a_2752_);
lean_inc_ref(v_a_2751_);
lean_inc(v_a_2750_);
lean_inc(v_a_2749_);
lean_inc(v_a_2748_);
v___x_2820_ = lean_apply_12(v___x_1500__overap_2819_, v_a_2748_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_, v_a_2757_, v_a_2758_, lean_box(0));
return v___x_2820_;
}
else
{
lean_object* v___x_2821_; lean_object* v___x_2823_; 
lean_dec(v___x_2817_);
lean_dec_ref(v___x_2807_);
lean_dec_ref(v___f_2788_);
v___x_2821_ = lean_box(0);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 0, v___x_2821_);
v___x_2823_ = v___x_2812_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v___x_2821_);
v___x_2823_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
return v___x_2823_;
}
}
}
}
else
{
lean_object* v_a_2826_; lean_object* v___x_2828_; uint8_t v_isShared_2829_; uint8_t v_isSharedCheck_2833_; 
lean_dec_ref(v___x_2807_);
lean_dec_ref(v___f_2788_);
lean_dec(v_v_2746_);
lean_dec(v_u_2745_);
v_a_2826_ = lean_ctor_get(v___x_2809_, 0);
v_isSharedCheck_2833_ = !lean_is_exclusive(v___x_2809_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2828_ = v___x_2809_;
v_isShared_2829_ = v_isSharedCheck_2833_;
goto v_resetjp_2827_;
}
else
{
lean_inc(v_a_2826_);
lean_dec(v___x_2809_);
v___x_2828_ = lean_box(0);
v_isShared_2829_ = v_isSharedCheck_2833_;
goto v_resetjp_2827_;
}
v_resetjp_2827_:
{
lean_object* v___x_2831_; 
if (v_isShared_2829_ == 0)
{
v___x_2831_ = v___x_2828_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_a_2826_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
return v___x_2831_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf___boxed(lean_object* v_u_2840_, lean_object* v_v_2841_, lean_object* v_f_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_){
_start:
{
lean_object* v_res_2855_; 
v_res_2855_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_forEachCnstrsOf(v_u_2840_, v_v_2841_, v_f_2842_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_, v_a_2847_, v_a_2848_, v_a_2849_, v_a_2850_, v_a_2851_, v_a_2852_, v_a_2853_);
lean_dec(v_a_2853_);
lean_dec_ref(v_a_2852_);
lean_dec(v_a_2851_);
lean_dec_ref(v_a_2850_);
lean_dec(v_a_2849_);
lean_dec_ref(v_a_2848_);
lean_dec(v_a_2847_);
lean_dec_ref(v_a_2846_);
lean_dec(v_a_2845_);
lean_dec(v_a_2844_);
lean_dec(v_a_2843_);
return v_res_2855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(lean_object* v_e_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_){
_start:
{
lean_object* v___x_2860_; 
v___x_2860_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_2857_, v_a_2858_);
if (lean_obj_tag(v___x_2860_) == 0)
{
lean_object* v_a_2861_; lean_object* v___x_2863_; uint8_t v_isShared_2864_; uint8_t v_isSharedCheck_2883_; 
v_a_2861_ = lean_ctor_get(v___x_2860_, 0);
v_isSharedCheck_2883_ = !lean_is_exclusive(v___x_2860_);
if (v_isSharedCheck_2883_ == 0)
{
v___x_2863_ = v___x_2860_;
v_isShared_2864_ = v_isSharedCheck_2883_;
goto v_resetjp_2862_;
}
else
{
lean_inc(v_a_2861_);
lean_dec(v___x_2860_);
v___x_2863_ = lean_box(0);
v_isShared_2864_ = v_isSharedCheck_2883_;
goto v_resetjp_2862_;
}
v_resetjp_2862_:
{
lean_object* v_termMapInv_2865_; lean_object* v___x_2866_; 
v_termMapInv_2865_ = lean_ctor_get(v_a_2861_, 4);
lean_inc_ref(v_termMapInv_2865_);
lean_dec(v_a_2861_);
v___x_2866_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMapInv_2865_, v_e_2856_);
lean_dec_ref(v_termMapInv_2865_);
if (lean_obj_tag(v___x_2866_) == 1)
{
lean_object* v_val_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2878_; 
v_val_2867_ = lean_ctor_get(v___x_2866_, 0);
v_isSharedCheck_2878_ = !lean_is_exclusive(v___x_2866_);
if (v_isSharedCheck_2878_ == 0)
{
v___x_2869_ = v___x_2866_;
v_isShared_2870_ = v_isSharedCheck_2878_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_val_2867_);
lean_dec(v___x_2866_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2878_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
lean_object* v_fst_2871_; lean_object* v___x_2873_; 
v_fst_2871_ = lean_ctor_get(v_val_2867_, 0);
lean_inc(v_fst_2871_);
lean_dec(v_val_2867_);
if (v_isShared_2870_ == 0)
{
lean_ctor_set(v___x_2869_, 0, v_fst_2871_);
v___x_2873_ = v___x_2869_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v_fst_2871_);
v___x_2873_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
lean_object* v___x_2875_; 
if (v_isShared_2864_ == 0)
{
lean_ctor_set(v___x_2863_, 0, v___x_2873_);
v___x_2875_ = v___x_2863_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v___x_2873_);
v___x_2875_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
return v___x_2875_;
}
}
}
}
else
{
lean_object* v___x_2879_; lean_object* v___x_2881_; 
lean_dec(v___x_2866_);
v___x_2879_ = lean_box(0);
if (v_isShared_2864_ == 0)
{
lean_ctor_set(v___x_2863_, 0, v___x_2879_);
v___x_2881_ = v___x_2863_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v___x_2879_);
v___x_2881_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
return v___x_2881_;
}
}
}
}
else
{
lean_object* v_a_2884_; lean_object* v___x_2886_; uint8_t v_isShared_2887_; uint8_t v_isSharedCheck_2891_; 
v_a_2884_ = lean_ctor_get(v___x_2860_, 0);
v_isSharedCheck_2891_ = !lean_is_exclusive(v___x_2860_);
if (v_isSharedCheck_2891_ == 0)
{
v___x_2886_ = v___x_2860_;
v_isShared_2887_ = v_isSharedCheck_2891_;
goto v_resetjp_2885_;
}
else
{
lean_inc(v_a_2884_);
lean_dec(v___x_2860_);
v___x_2886_ = lean_box(0);
v_isShared_2887_ = v_isSharedCheck_2891_;
goto v_resetjp_2885_;
}
v_resetjp_2885_:
{
lean_object* v___x_2889_; 
if (v_isShared_2887_ == 0)
{
v___x_2889_ = v___x_2886_;
goto v_reusejp_2888_;
}
else
{
lean_object* v_reuseFailAlloc_2890_; 
v_reuseFailAlloc_2890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2890_, 0, v_a_2884_);
v___x_2889_ = v_reuseFailAlloc_2890_;
goto v_reusejp_2888_;
}
v_reusejp_2888_:
{
return v___x_2889_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg___boxed(lean_object* v_e_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2892_, v_a_2893_, v_a_2894_);
lean_dec_ref(v_a_2894_);
lean_dec(v_a_2893_);
lean_dec_ref(v_e_2892_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(lean_object* v_e_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v___x_2909_; 
v___x_2909_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_e_2897_, v_a_2898_, v_a_2906_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___boxed(lean_object* v_e_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_){
_start:
{
lean_object* v_res_2922_; 
v_res_2922_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f(v_e_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_, v_a_2916_, v_a_2917_, v_a_2918_, v_a_2919_, v_a_2920_);
lean_dec(v_a_2920_);
lean_dec_ref(v_a_2919_);
lean_dec(v_a_2918_);
lean_dec_ref(v_a_2917_);
lean_dec(v_a_2916_);
lean_dec_ref(v_a_2915_);
lean_dec(v_a_2914_);
lean_dec_ref(v_a_2913_);
lean_dec(v_a_2912_);
lean_dec(v_a_2911_);
lean_dec_ref(v_e_2910_);
return v_res_2922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(lean_object* v_u_2923_, lean_object* v_v_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_){
_start:
{
lean_object* v___x_2940_; 
v___x_2940_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_2923_, v_a_2925_, v_a_2926_, v_a_2934_);
if (lean_obj_tag(v___x_2940_) == 0)
{
lean_object* v_a_2941_; lean_object* v___x_2942_; 
v_a_2941_ = lean_ctor_get(v___x_2940_, 0);
lean_inc(v_a_2941_);
lean_dec_ref_known(v___x_2940_, 1);
v___x_2942_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_2924_, v_a_2925_, v_a_2926_, v_a_2934_);
if (lean_obj_tag(v___x_2942_) == 0)
{
lean_object* v_a_2943_; lean_object* v___x_3026_; 
v_a_2943_ = lean_ctor_get(v___x_2942_, 0);
lean_inc(v_a_2943_);
lean_dec_ref_known(v___x_2942_, 1);
v___x_3026_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_2941_, v_a_2926_);
if (lean_obj_tag(v___x_3026_) == 0)
{
lean_object* v_a_3027_; uint8_t v___x_3028_; 
v_a_3027_ = lean_ctor_get(v___x_3026_, 0);
lean_inc(v_a_3027_);
lean_dec_ref_known(v___x_3026_, 1);
v___x_3028_ = lean_unbox(v_a_3027_);
lean_dec(v_a_3027_);
if (v___x_3028_ == 0)
{
goto v___jp_2944_;
}
else
{
lean_object* v___x_3029_; 
v___x_3029_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_a_2943_, v_a_2926_);
if (lean_obj_tag(v___x_3029_) == 0)
{
lean_object* v_a_3030_; uint8_t v___x_3031_; 
v_a_3030_ = lean_ctor_get(v___x_3029_, 0);
lean_inc(v_a_3030_);
lean_dec_ref_known(v___x_3029_, 1);
v___x_3031_ = lean_unbox(v_a_3030_);
lean_dec(v_a_3030_);
if (v___x_3031_ == 0)
{
goto v___jp_2944_;
}
else
{
lean_object* v___x_3032_; 
v___x_3032_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_2941_, v_a_2943_, v_a_2926_);
lean_dec(v_a_2943_);
lean_dec(v_a_2941_);
if (lean_obj_tag(v___x_3032_) == 0)
{
lean_object* v_a_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3044_; 
v_a_3033_ = lean_ctor_get(v___x_3032_, 0);
v_isSharedCheck_3044_ = !lean_is_exclusive(v___x_3032_);
if (v_isSharedCheck_3044_ == 0)
{
v___x_3035_ = v___x_3032_;
v_isShared_3036_ = v_isSharedCheck_3044_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_a_3033_);
lean_dec(v___x_3032_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3044_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
uint8_t v___x_3037_; 
v___x_3037_ = lean_unbox(v_a_3033_);
lean_dec(v_a_3033_);
if (v___x_3037_ == 0)
{
lean_object* v___x_3038_; lean_object* v___x_3039_; 
lean_del_object(v___x_3035_);
v___x_3038_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3038_, 0, v_u_2923_);
lean_ctor_set(v___x_3038_, 1, v_v_2924_);
v___x_3039_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_3038_, v_a_2925_, v_a_2926_, v_a_2927_, v_a_2928_, v_a_2929_, v_a_2930_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_);
return v___x_3039_;
}
else
{
lean_object* v___x_3040_; lean_object* v___x_3042_; 
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v___x_3040_ = lean_box(0);
if (v_isShared_3036_ == 0)
{
lean_ctor_set(v___x_3035_, 0, v___x_3040_);
v___x_3042_ = v___x_3035_;
goto v_reusejp_3041_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v___x_3040_);
v___x_3042_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3041_;
}
v_reusejp_3041_:
{
return v___x_3042_;
}
}
}
}
else
{
lean_object* v_a_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3052_; 
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_3045_ = lean_ctor_get(v___x_3032_, 0);
v_isSharedCheck_3052_ = !lean_is_exclusive(v___x_3032_);
if (v_isSharedCheck_3052_ == 0)
{
v___x_3047_ = v___x_3032_;
v_isShared_3048_ = v_isSharedCheck_3052_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_a_3045_);
lean_dec(v___x_3032_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3052_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v___x_3050_; 
if (v_isShared_3048_ == 0)
{
v___x_3050_ = v___x_3047_;
goto v_reusejp_3049_;
}
else
{
lean_object* v_reuseFailAlloc_3051_; 
v_reuseFailAlloc_3051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3051_, 0, v_a_3045_);
v___x_3050_ = v_reuseFailAlloc_3051_;
goto v_reusejp_3049_;
}
v_reusejp_3049_:
{
return v___x_3050_;
}
}
}
}
}
else
{
lean_object* v_a_3053_; lean_object* v___x_3055_; uint8_t v_isShared_3056_; uint8_t v_isSharedCheck_3060_; 
lean_dec(v_a_2943_);
lean_dec(v_a_2941_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_3053_ = lean_ctor_get(v___x_3029_, 0);
v_isSharedCheck_3060_ = !lean_is_exclusive(v___x_3029_);
if (v_isSharedCheck_3060_ == 0)
{
v___x_3055_ = v___x_3029_;
v_isShared_3056_ = v_isSharedCheck_3060_;
goto v_resetjp_3054_;
}
else
{
lean_inc(v_a_3053_);
lean_dec(v___x_3029_);
v___x_3055_ = lean_box(0);
v_isShared_3056_ = v_isSharedCheck_3060_;
goto v_resetjp_3054_;
}
v_resetjp_3054_:
{
lean_object* v___x_3058_; 
if (v_isShared_3056_ == 0)
{
v___x_3058_ = v___x_3055_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3059_; 
v_reuseFailAlloc_3059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3059_, 0, v_a_3053_);
v___x_3058_ = v_reuseFailAlloc_3059_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
return v___x_3058_;
}
}
}
}
}
else
{
lean_object* v_a_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3068_; 
lean_dec(v_a_2943_);
lean_dec(v_a_2941_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_3061_ = lean_ctor_get(v___x_3026_, 0);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___x_3026_);
if (v_isSharedCheck_3068_ == 0)
{
v___x_3063_ = v___x_3026_;
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_a_3061_);
lean_dec(v___x_3026_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3066_; 
if (v_isShared_3064_ == 0)
{
v___x_3066_ = v___x_3063_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_a_3061_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
v___jp_2944_:
{
lean_object* v___x_2945_; 
v___x_2945_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_a_2941_, v_a_2926_, v_a_2934_);
lean_dec(v_a_2941_);
if (lean_obj_tag(v___x_2945_) == 0)
{
lean_object* v_a_2946_; lean_object* v___x_2948_; uint8_t v_isShared_2949_; uint8_t v_isSharedCheck_3017_; 
v_a_2946_ = lean_ctor_get(v___x_2945_, 0);
v_isSharedCheck_3017_ = !lean_is_exclusive(v___x_2945_);
if (v_isSharedCheck_3017_ == 0)
{
v___x_2948_ = v___x_2945_;
v_isShared_2949_ = v_isSharedCheck_3017_;
goto v_resetjp_2947_;
}
else
{
lean_inc(v_a_2946_);
lean_dec(v___x_2945_);
v___x_2948_ = lean_box(0);
v_isShared_2949_ = v_isSharedCheck_3017_;
goto v_resetjp_2947_;
}
v_resetjp_2947_:
{
if (lean_obj_tag(v_a_2946_) == 1)
{
lean_object* v_val_2950_; lean_object* v___x_2951_; 
lean_del_object(v___x_2948_);
v_val_2950_ = lean_ctor_get(v_a_2946_, 0);
lean_inc(v_val_2950_);
lean_dec_ref_known(v_a_2946_, 1);
v___x_2951_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore_getOriginal_x3f___redArg(v_a_2943_, v_a_2926_, v_a_2934_);
lean_dec(v_a_2943_);
if (lean_obj_tag(v___x_2951_) == 0)
{
lean_object* v_a_2952_; lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_3004_; 
v_a_2952_ = lean_ctor_get(v___x_2951_, 0);
v_isSharedCheck_3004_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_3004_ == 0)
{
v___x_2954_ = v___x_2951_;
v_isShared_2955_ = v_isSharedCheck_3004_;
goto v_resetjp_2953_;
}
else
{
lean_inc(v_a_2952_);
lean_dec(v___x_2951_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_3004_;
goto v_resetjp_2953_;
}
v_resetjp_2953_:
{
if (lean_obj_tag(v_a_2952_) == 1)
{
lean_object* v_val_2956_; lean_object* v___x_2957_; 
lean_del_object(v___x_2954_);
v_val_2956_ = lean_ctor_get(v_a_2952_, 0);
lean_inc(v_val_2956_);
lean_dec_ref_known(v_a_2952_, 1);
v___x_2957_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2950_, v_a_2926_);
if (lean_obj_tag(v___x_2957_) == 0)
{
lean_object* v_a_2958_; uint8_t v___x_2959_; 
v_a_2958_ = lean_ctor_get(v___x_2957_, 0);
lean_inc(v_a_2958_);
lean_dec_ref_known(v___x_2957_, 1);
v___x_2959_ = lean_unbox(v_a_2958_);
lean_dec(v_a_2958_);
if (v___x_2959_ == 0)
{
lean_dec(v_val_2956_);
lean_dec(v_val_2950_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
goto v___jp_2937_;
}
else
{
lean_object* v___x_2960_; 
v___x_2960_ = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_val_2956_, v_a_2926_);
if (lean_obj_tag(v___x_2960_) == 0)
{
lean_object* v_a_2961_; uint8_t v___x_2962_; 
v_a_2961_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_a_2961_);
lean_dec_ref_known(v___x_2960_, 1);
v___x_2962_ = lean_unbox(v_a_2961_);
lean_dec(v_a_2961_);
if (v___x_2962_ == 0)
{
lean_dec(v_val_2956_);
lean_dec(v_val_2950_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
goto v___jp_2937_;
}
else
{
lean_object* v___x_2963_; 
v___x_2963_ = l_Lean_Meta_Grind_isEqv___redArg(v_val_2950_, v_val_2956_, v_a_2926_);
lean_dec(v_val_2956_);
lean_dec(v_val_2950_);
if (lean_obj_tag(v___x_2963_) == 0)
{
lean_object* v_a_2964_; lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_2975_; 
v_a_2964_ = lean_ctor_get(v___x_2963_, 0);
v_isSharedCheck_2975_ = !lean_is_exclusive(v___x_2963_);
if (v_isSharedCheck_2975_ == 0)
{
v___x_2966_ = v___x_2963_;
v_isShared_2967_ = v_isSharedCheck_2975_;
goto v_resetjp_2965_;
}
else
{
lean_inc(v_a_2964_);
lean_dec(v___x_2963_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_2975_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
uint8_t v___x_2968_; 
v___x_2968_ = lean_unbox(v_a_2964_);
lean_dec(v_a_2964_);
if (v___x_2968_ == 0)
{
lean_object* v___x_2969_; lean_object* v___x_2970_; 
lean_del_object(v___x_2966_);
v___x_2969_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2969_, 0, v_u_2923_);
lean_ctor_set(v___x_2969_, 1, v_v_2924_);
v___x_2970_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate(v___x_2969_, v_a_2925_, v_a_2926_, v_a_2927_, v_a_2928_, v_a_2929_, v_a_2930_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_);
return v___x_2970_;
}
else
{
lean_object* v___x_2971_; lean_object* v___x_2973_; 
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v___x_2971_ = lean_box(0);
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 0, v___x_2971_);
v___x_2973_ = v___x_2966_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v___x_2971_);
v___x_2973_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
return v___x_2973_;
}
}
}
}
else
{
lean_object* v_a_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_2983_; 
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_2976_ = lean_ctor_get(v___x_2963_, 0);
v_isSharedCheck_2983_ = !lean_is_exclusive(v___x_2963_);
if (v_isSharedCheck_2983_ == 0)
{
v___x_2978_ = v___x_2963_;
v_isShared_2979_ = v_isSharedCheck_2983_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_a_2976_);
lean_dec(v___x_2963_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_2983_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v___x_2981_; 
if (v_isShared_2979_ == 0)
{
v___x_2981_ = v___x_2978_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v_a_2976_);
v___x_2981_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
return v___x_2981_;
}
}
}
}
}
else
{
lean_object* v_a_2984_; lean_object* v___x_2986_; uint8_t v_isShared_2987_; uint8_t v_isSharedCheck_2991_; 
lean_dec(v_val_2956_);
lean_dec(v_val_2950_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_2984_ = lean_ctor_get(v___x_2960_, 0);
v_isSharedCheck_2991_ = !lean_is_exclusive(v___x_2960_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2986_ = v___x_2960_;
v_isShared_2987_ = v_isSharedCheck_2991_;
goto v_resetjp_2985_;
}
else
{
lean_inc(v_a_2984_);
lean_dec(v___x_2960_);
v___x_2986_ = lean_box(0);
v_isShared_2987_ = v_isSharedCheck_2991_;
goto v_resetjp_2985_;
}
v_resetjp_2985_:
{
lean_object* v___x_2989_; 
if (v_isShared_2987_ == 0)
{
v___x_2989_ = v___x_2986_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v_a_2984_);
v___x_2989_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
return v___x_2989_;
}
}
}
}
}
else
{
lean_object* v_a_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_2999_; 
lean_dec(v_val_2956_);
lean_dec(v_val_2950_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_2992_ = lean_ctor_get(v___x_2957_, 0);
v_isSharedCheck_2999_ = !lean_is_exclusive(v___x_2957_);
if (v_isSharedCheck_2999_ == 0)
{
v___x_2994_ = v___x_2957_;
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_a_2992_);
lean_dec(v___x_2957_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_2997_; 
if (v_isShared_2995_ == 0)
{
v___x_2997_ = v___x_2994_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_a_2992_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
}
}
else
{
lean_object* v___x_3000_; lean_object* v___x_3002_; 
lean_dec(v_a_2952_);
lean_dec(v_val_2950_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v___x_3000_ = lean_box(0);
if (v_isShared_2955_ == 0)
{
lean_ctor_set(v___x_2954_, 0, v___x_3000_);
v___x_3002_ = v___x_2954_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v___x_3000_);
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
lean_object* v_a_3005_; lean_object* v___x_3007_; uint8_t v_isShared_3008_; uint8_t v_isSharedCheck_3012_; 
lean_dec(v_val_2950_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_3005_ = lean_ctor_get(v___x_2951_, 0);
v_isSharedCheck_3012_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_3012_ == 0)
{
v___x_3007_ = v___x_2951_;
v_isShared_3008_ = v_isSharedCheck_3012_;
goto v_resetjp_3006_;
}
else
{
lean_inc(v_a_3005_);
lean_dec(v___x_2951_);
v___x_3007_ = lean_box(0);
v_isShared_3008_ = v_isSharedCheck_3012_;
goto v_resetjp_3006_;
}
v_resetjp_3006_:
{
lean_object* v___x_3010_; 
if (v_isShared_3008_ == 0)
{
v___x_3010_ = v___x_3007_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v_a_3005_);
v___x_3010_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
return v___x_3010_;
}
}
}
}
else
{
lean_object* v___x_3013_; lean_object* v___x_3015_; 
lean_dec(v_a_2946_);
lean_dec(v_a_2943_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v___x_3013_ = lean_box(0);
if (v_isShared_2949_ == 0)
{
lean_ctor_set(v___x_2948_, 0, v___x_3013_);
v___x_3015_ = v___x_2948_;
goto v_reusejp_3014_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v___x_3013_);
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
lean_object* v_a_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3025_; 
lean_dec(v_a_2943_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_3018_ = lean_ctor_get(v___x_2945_, 0);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___x_2945_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3020_ = v___x_2945_;
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_a_3018_);
lean_dec(v___x_2945_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
lean_object* v___x_3023_; 
if (v_isShared_3021_ == 0)
{
v___x_3023_ = v___x_3020_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_a_3018_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
}
}
}
else
{
lean_object* v_a_3069_; lean_object* v___x_3071_; uint8_t v_isShared_3072_; uint8_t v_isSharedCheck_3076_; 
lean_dec(v_a_2941_);
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_3069_ = lean_ctor_get(v___x_2942_, 0);
v_isSharedCheck_3076_ = !lean_is_exclusive(v___x_2942_);
if (v_isSharedCheck_3076_ == 0)
{
v___x_3071_ = v___x_2942_;
v_isShared_3072_ = v_isSharedCheck_3076_;
goto v_resetjp_3070_;
}
else
{
lean_inc(v_a_3069_);
lean_dec(v___x_2942_);
v___x_3071_ = lean_box(0);
v_isShared_3072_ = v_isSharedCheck_3076_;
goto v_resetjp_3070_;
}
v_resetjp_3070_:
{
lean_object* v___x_3074_; 
if (v_isShared_3072_ == 0)
{
v___x_3074_ = v___x_3071_;
goto v_reusejp_3073_;
}
else
{
lean_object* v_reuseFailAlloc_3075_; 
v_reuseFailAlloc_3075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3075_, 0, v_a_3069_);
v___x_3074_ = v_reuseFailAlloc_3075_;
goto v_reusejp_3073_;
}
v_reusejp_3073_:
{
return v___x_3074_;
}
}
}
}
else
{
lean_object* v_a_3077_; lean_object* v___x_3079_; uint8_t v_isShared_3080_; uint8_t v_isSharedCheck_3084_; 
lean_dec(v_v_2924_);
lean_dec(v_u_2923_);
v_a_3077_ = lean_ctor_get(v___x_2940_, 0);
v_isSharedCheck_3084_ = !lean_is_exclusive(v___x_2940_);
if (v_isSharedCheck_3084_ == 0)
{
v___x_3079_ = v___x_2940_;
v_isShared_3080_ = v_isSharedCheck_3084_;
goto v_resetjp_3078_;
}
else
{
lean_inc(v_a_3077_);
lean_dec(v___x_2940_);
v___x_3079_ = lean_box(0);
v_isShared_3080_ = v_isSharedCheck_3084_;
goto v_resetjp_3078_;
}
v_resetjp_3078_:
{
lean_object* v___x_3082_; 
if (v_isShared_3080_ == 0)
{
v___x_3082_ = v___x_3079_;
goto v_reusejp_3081_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v_a_3077_);
v___x_3082_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3081_;
}
v_reusejp_3081_:
{
return v___x_3082_;
}
}
}
v___jp_2937_:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___x_2938_ = lean_box(0);
v___x_2939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2938_);
return v___x_2939_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore___boxed(lean_object* v_u_3085_, lean_object* v_v_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3085_, v_v_3086_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
lean_dec(v_a_3097_);
lean_dec_ref(v_a_3096_);
lean_dec(v_a_3095_);
lean_dec_ref(v_a_3094_);
lean_dec(v_a_3093_);
lean_dec_ref(v_a_3092_);
lean_dec(v_a_3091_);
lean_dec_ref(v_a_3090_);
lean_dec(v_a_3089_);
lean_dec(v_a_3088_);
lean_dec(v_a_3087_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(lean_object* v_u_3100_, lean_object* v_v_3101_, lean_object* v_k_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_){
_start:
{
uint8_t v___x_3115_; 
v___x_3115_ = lean_nat_dec_eq(v_u_3100_, v_v_3101_);
if (v___x_3115_ == 0)
{
lean_object* v___x_3116_; 
v___x_3116_ = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, v_a_3112_, v_a_3113_);
if (lean_obj_tag(v___x_3116_) == 0)
{
lean_object* v_a_3117_; lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3156_; 
v_a_3117_ = lean_ctor_get(v___x_3116_, 0);
v_isSharedCheck_3156_ = !lean_is_exclusive(v___x_3116_);
if (v_isSharedCheck_3156_ == 0)
{
v___x_3119_ = v___x_3116_;
v_isShared_3120_ = v_isSharedCheck_3156_;
goto v_resetjp_3118_;
}
else
{
lean_inc(v_a_3117_);
lean_dec(v___x_3116_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3156_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
uint8_t v___x_3121_; 
v___x_3121_ = lean_unbox(v_a_3117_);
lean_dec(v_a_3117_);
if (v___x_3121_ == 0)
{
lean_object* v___x_3122_; lean_object* v___x_3124_; 
lean_dec(v_v_3101_);
lean_dec(v_u_3100_);
v___x_3122_ = lean_box(0);
if (v_isShared_3120_ == 0)
{
lean_ctor_set(v___x_3119_, 0, v___x_3122_);
v___x_3124_ = v___x_3119_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v___x_3122_);
v___x_3124_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
return v___x_3124_;
}
}
else
{
uint8_t v___x_3126_; 
v___x_3126_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_k_3102_);
if (v___x_3126_ == 0)
{
lean_object* v___x_3127_; lean_object* v___x_3129_; 
lean_dec(v_v_3101_);
lean_dec(v_u_3100_);
v___x_3127_ = lean_box(0);
if (v_isShared_3120_ == 0)
{
lean_ctor_set(v___x_3119_, 0, v___x_3127_);
v___x_3129_ = v___x_3119_;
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
lean_object* v___x_3131_; 
lean_del_object(v___x_3119_);
v___x_3131_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_3101_, v_u_3100_, v_a_3103_, v_a_3104_, v_a_3112_);
if (lean_obj_tag(v___x_3131_) == 0)
{
lean_object* v_a_3132_; lean_object* v___x_3134_; uint8_t v_isShared_3135_; uint8_t v_isSharedCheck_3147_; 
v_a_3132_ = lean_ctor_get(v___x_3131_, 0);
v_isSharedCheck_3147_ = !lean_is_exclusive(v___x_3131_);
if (v_isSharedCheck_3147_ == 0)
{
v___x_3134_ = v___x_3131_;
v_isShared_3135_ = v_isSharedCheck_3147_;
goto v_resetjp_3133_;
}
else
{
lean_inc(v_a_3132_);
lean_dec(v___x_3131_);
v___x_3134_ = lean_box(0);
v_isShared_3135_ = v_isSharedCheck_3147_;
goto v_resetjp_3133_;
}
v_resetjp_3133_:
{
if (lean_obj_tag(v_a_3132_) == 1)
{
lean_object* v_val_3136_; uint8_t v___x_3137_; 
v_val_3136_ = lean_ctor_get(v_a_3132_, 0);
lean_inc(v_val_3136_);
lean_dec_ref_known(v_a_3132_, 1);
v___x_3137_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_val_3136_);
lean_dec(v_val_3136_);
if (v___x_3137_ == 0)
{
lean_object* v___x_3138_; lean_object* v___x_3140_; 
lean_dec(v_v_3101_);
lean_dec(v_u_3100_);
v___x_3138_ = lean_box(0);
if (v_isShared_3135_ == 0)
{
lean_ctor_set(v___x_3134_, 0, v___x_3138_);
v___x_3140_ = v___x_3134_;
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
lean_del_object(v___x_3134_);
v___x_3142_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3100_, v_v_3101_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, v_a_3112_, v_a_3113_);
return v___x_3142_;
}
}
else
{
lean_object* v___x_3143_; lean_object* v___x_3145_; 
lean_dec(v_a_3132_);
lean_dec(v_v_3101_);
lean_dec(v_u_3100_);
v___x_3143_ = lean_box(0);
if (v_isShared_3135_ == 0)
{
lean_ctor_set(v___x_3134_, 0, v___x_3143_);
v___x_3145_ = v___x_3134_;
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
}
}
else
{
lean_object* v_a_3148_; lean_object* v___x_3150_; uint8_t v_isShared_3151_; uint8_t v_isSharedCheck_3155_; 
lean_dec(v_v_3101_);
lean_dec(v_u_3100_);
v_a_3148_ = lean_ctor_get(v___x_3131_, 0);
v_isSharedCheck_3155_ = !lean_is_exclusive(v___x_3131_);
if (v_isSharedCheck_3155_ == 0)
{
v___x_3150_ = v___x_3131_;
v_isShared_3151_ = v_isSharedCheck_3155_;
goto v_resetjp_3149_;
}
else
{
lean_inc(v_a_3148_);
lean_dec(v___x_3131_);
v___x_3150_ = lean_box(0);
v_isShared_3151_ = v_isSharedCheck_3155_;
goto v_resetjp_3149_;
}
v_resetjp_3149_:
{
lean_object* v___x_3153_; 
if (v_isShared_3151_ == 0)
{
v___x_3153_ = v___x_3150_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v_a_3148_);
v___x_3153_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
return v___x_3153_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3157_; lean_object* v___x_3159_; uint8_t v_isShared_3160_; uint8_t v_isSharedCheck_3164_; 
lean_dec(v_v_3101_);
lean_dec(v_u_3100_);
v_a_3157_ = lean_ctor_get(v___x_3116_, 0);
v_isSharedCheck_3164_ = !lean_is_exclusive(v___x_3116_);
if (v_isSharedCheck_3164_ == 0)
{
v___x_3159_ = v___x_3116_;
v_isShared_3160_ = v_isSharedCheck_3164_;
goto v_resetjp_3158_;
}
else
{
lean_inc(v_a_3157_);
lean_dec(v___x_3116_);
v___x_3159_ = lean_box(0);
v_isShared_3160_ = v_isSharedCheck_3164_;
goto v_resetjp_3158_;
}
v_resetjp_3158_:
{
lean_object* v___x_3162_; 
if (v_isShared_3160_ == 0)
{
v___x_3162_ = v___x_3159_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3163_; 
v_reuseFailAlloc_3163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3163_, 0, v_a_3157_);
v___x_3162_ = v_reuseFailAlloc_3163_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
return v___x_3162_;
}
}
}
}
else
{
lean_object* v___x_3165_; lean_object* v___x_3166_; 
lean_dec(v_v_3101_);
lean_dec(v_u_3100_);
v___x_3165_ = lean_box(0);
v___x_3166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3165_);
return v___x_3166_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq___boxed(lean_object* v_u_3167_, lean_object* v_v_3168_, lean_object* v_k_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_){
_start:
{
lean_object* v_res_3182_; 
v_res_3182_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3167_, v_v_3168_, v_k_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_, v_a_3176_, v_a_3177_, v_a_3178_, v_a_3179_, v_a_3180_);
lean_dec(v_a_3180_);
lean_dec_ref(v_a_3179_);
lean_dec(v_a_3178_);
lean_dec_ref(v_a_3177_);
lean_dec(v_a_3176_);
lean_dec_ref(v_a_3175_);
lean_dec(v_a_3174_);
lean_dec_ref(v_a_3173_);
lean_dec(v_a_3172_);
lean_dec(v_a_3171_);
lean_dec(v_a_3170_);
lean_dec_ref(v_k_3169_);
return v_res_3182_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3183_, lean_object* v_vals_3184_, lean_object* v_i_3185_, lean_object* v_k_3186_){
_start:
{
lean_object* v___x_3191_; uint8_t v___x_3192_; 
v___x_3191_ = lean_array_get_size(v_keys_3183_);
v___x_3192_ = lean_nat_dec_lt(v_i_3185_, v___x_3191_);
if (v___x_3192_ == 0)
{
lean_object* v___x_3193_; 
lean_dec(v_i_3185_);
v___x_3193_ = lean_box(0);
return v___x_3193_;
}
else
{
lean_object* v_fst_3194_; lean_object* v_snd_3195_; lean_object* v_k_x27_3196_; lean_object* v_fst_3197_; lean_object* v_snd_3198_; uint8_t v___x_3199_; 
v_fst_3194_ = lean_ctor_get(v_k_3186_, 0);
v_snd_3195_ = lean_ctor_get(v_k_3186_, 1);
v_k_x27_3196_ = lean_array_fget_borrowed(v_keys_3183_, v_i_3185_);
v_fst_3197_ = lean_ctor_get(v_k_x27_3196_, 0);
v_snd_3198_ = lean_ctor_get(v_k_x27_3196_, 1);
v___x_3199_ = lean_nat_dec_eq(v_fst_3194_, v_fst_3197_);
if (v___x_3199_ == 0)
{
goto v___jp_3187_;
}
else
{
uint8_t v___x_3200_; 
v___x_3200_ = lean_nat_dec_eq(v_snd_3195_, v_snd_3198_);
if (v___x_3200_ == 0)
{
goto v___jp_3187_;
}
else
{
lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3201_ = lean_array_fget_borrowed(v_vals_3184_, v_i_3185_);
lean_dec(v_i_3185_);
lean_inc(v___x_3201_);
v___x_3202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3202_, 0, v___x_3201_);
return v___x_3202_;
}
}
}
v___jp_3187_:
{
lean_object* v___x_3188_; lean_object* v___x_3189_; 
v___x_3188_ = lean_unsigned_to_nat(1u);
v___x_3189_ = lean_nat_add(v_i_3185_, v___x_3188_);
lean_dec(v_i_3185_);
v_i_3185_ = v___x_3189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3203_, lean_object* v_vals_3204_, lean_object* v_i_3205_, lean_object* v_k_3206_){
_start:
{
lean_object* v_res_3207_; 
v_res_3207_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_3203_, v_vals_3204_, v_i_3205_, v_k_3206_);
lean_dec_ref(v_k_3206_);
lean_dec_ref(v_vals_3204_);
lean_dec_ref(v_keys_3203_);
return v_res_3207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(lean_object* v_x_3208_, size_t v_x_3209_, lean_object* v_x_3210_){
_start:
{
if (lean_obj_tag(v_x_3208_) == 0)
{
lean_object* v_es_3211_; lean_object* v___x_3212_; size_t v___x_3213_; size_t v___x_3214_; lean_object* v_j_3215_; lean_object* v___x_3216_; 
v_es_3211_ = lean_ctor_get(v_x_3208_, 0);
v___x_3212_ = lean_box(2);
v___x_3213_ = ((size_t)31ULL);
v___x_3214_ = lean_usize_land(v_x_3209_, v___x_3213_);
v_j_3215_ = lean_usize_to_nat(v___x_3214_);
v___x_3216_ = lean_array_get_borrowed(v___x_3212_, v_es_3211_, v_j_3215_);
lean_dec(v_j_3215_);
switch(lean_obj_tag(v___x_3216_))
{
case 0:
{
lean_object* v_key_3217_; lean_object* v_val_3218_; lean_object* v_fst_3219_; lean_object* v_snd_3220_; lean_object* v_fst_3221_; lean_object* v_snd_3222_; uint8_t v___x_3223_; 
v_key_3217_ = lean_ctor_get(v___x_3216_, 0);
v_val_3218_ = lean_ctor_get(v___x_3216_, 1);
v_fst_3219_ = lean_ctor_get(v_x_3210_, 0);
v_snd_3220_ = lean_ctor_get(v_x_3210_, 1);
v_fst_3221_ = lean_ctor_get(v_key_3217_, 0);
v_snd_3222_ = lean_ctor_get(v_key_3217_, 1);
v___x_3223_ = lean_nat_dec_eq(v_fst_3219_, v_fst_3221_);
if (v___x_3223_ == 0)
{
lean_object* v___x_3224_; 
v___x_3224_ = lean_box(0);
return v___x_3224_;
}
else
{
uint8_t v___x_3225_; 
v___x_3225_ = lean_nat_dec_eq(v_snd_3220_, v_snd_3222_);
if (v___x_3225_ == 0)
{
lean_object* v___x_3226_; 
v___x_3226_ = lean_box(0);
return v___x_3226_;
}
else
{
lean_object* v___x_3227_; 
lean_inc(v_val_3218_);
v___x_3227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3227_, 0, v_val_3218_);
return v___x_3227_;
}
}
}
case 1:
{
lean_object* v_node_3228_; size_t v___x_3229_; size_t v___x_3230_; 
v_node_3228_ = lean_ctor_get(v___x_3216_, 0);
v___x_3229_ = ((size_t)5ULL);
v___x_3230_ = lean_usize_shift_right(v_x_3209_, v___x_3229_);
v_x_3208_ = v_node_3228_;
v_x_3209_ = v___x_3230_;
goto _start;
}
default: 
{
lean_object* v___x_3232_; 
v___x_3232_ = lean_box(0);
return v___x_3232_;
}
}
}
else
{
lean_object* v_ks_3233_; lean_object* v_vs_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v_ks_3233_ = lean_ctor_get(v_x_3208_, 0);
v_vs_3234_ = lean_ctor_get(v_x_3208_, 1);
v___x_3235_ = lean_unsigned_to_nat(0u);
v___x_3236_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_ks_3233_, v_vs_3234_, v___x_3235_, v_x_3210_);
return v___x_3236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg___boxed(lean_object* v_x_3237_, lean_object* v_x_3238_, lean_object* v_x_3239_){
_start:
{
size_t v_x_3989__boxed_3240_; lean_object* v_res_3241_; 
v_x_3989__boxed_3240_ = lean_unbox_usize(v_x_3238_);
lean_dec(v_x_3238_);
v_res_3241_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3237_, v_x_3989__boxed_3240_, v_x_3239_);
lean_dec_ref(v_x_3239_);
lean_dec_ref(v_x_3237_);
return v_res_3241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(lean_object* v_x_3242_, lean_object* v_x_3243_){
_start:
{
lean_object* v_fst_3244_; lean_object* v_snd_3245_; uint64_t v___x_3246_; uint64_t v___x_3247_; uint64_t v___x_3248_; size_t v___x_3249_; lean_object* v___x_3250_; 
v_fst_3244_ = lean_ctor_get(v_x_3243_, 0);
v_snd_3245_ = lean_ctor_get(v_x_3243_, 1);
v___x_3246_ = lean_uint64_of_nat(v_fst_3244_);
v___x_3247_ = lean_uint64_of_nat(v_snd_3245_);
v___x_3248_ = lean_uint64_mix_hash(v___x_3246_, v___x_3247_);
v___x_3249_ = lean_uint64_to_usize(v___x_3248_);
v___x_3250_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3242_, v___x_3249_, v_x_3243_);
return v___x_3250_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg___boxed(lean_object* v_x_3251_, lean_object* v_x_3252_){
_start:
{
lean_object* v_res_3253_; 
v_res_3253_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_3251_, v_x_3252_);
lean_dec_ref(v_x_3252_);
lean_dec_ref(v_x_3251_);
return v_res_3253_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(lean_object* v_u_3254_, lean_object* v_v_3255_, lean_object* v_k_3256_, lean_object* v_as_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_){
_start:
{
if (lean_obj_tag(v_as_3257_) == 0)
{
lean_object* v___x_3270_; lean_object* v___x_3271_; 
lean_dec(v_v_3255_);
lean_dec(v_u_3254_);
v___x_3270_ = lean_box(0);
v___x_3271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3271_, 0, v___x_3270_);
return v___x_3271_;
}
else
{
lean_object* v_head_3272_; lean_object* v_tail_3273_; lean_object* v_fst_3274_; lean_object* v_snd_3275_; lean_object* v___x_3276_; 
v_head_3272_ = lean_ctor_get(v_as_3257_, 0);
lean_inc(v_head_3272_);
v_tail_3273_ = lean_ctor_get(v_as_3257_, 1);
lean_inc(v_tail_3273_);
lean_dec_ref_known(v_as_3257_, 2);
v_fst_3274_ = lean_ctor_get(v_head_3272_, 0);
lean_inc(v_fst_3274_);
v_snd_3275_ = lean_ctor_get(v_head_3272_, 1);
lean_inc(v_snd_3275_);
lean_dec(v_head_3272_);
lean_inc(v_v_3255_);
lean_inc(v_u_3254_);
v___x_3276_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqFalse(v_u_3254_, v_v_3255_, v_k_3256_, v_fst_3274_, v_snd_3275_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
if (lean_obj_tag(v___x_3276_) == 0)
{
lean_dec_ref_known(v___x_3276_, 1);
v_as_3257_ = v_tail_3273_;
goto _start;
}
else
{
lean_dec(v_tail_3273_);
lean_dec(v_v_3255_);
lean_dec(v_u_3254_);
return v___x_3276_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1___boxed(lean_object* v_u_3278_, lean_object* v_v_3279_, lean_object* v_k_3280_, lean_object* v_as_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_){
_start:
{
lean_object* v_res_3294_; 
v_res_3294_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_3278_, v_v_3279_, v_k_3280_, v_as_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
lean_dec(v___y_3292_);
lean_dec_ref(v___y_3291_);
lean_dec(v___y_3290_);
lean_dec_ref(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec_ref(v___y_3287_);
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec(v___y_3284_);
lean_dec(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v_k_3280_);
return v_res_3294_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(lean_object* v_u_3295_, lean_object* v_v_3296_, lean_object* v_k_3297_, lean_object* v_as_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
if (lean_obj_tag(v_as_3298_) == 0)
{
lean_object* v___x_3311_; lean_object* v___x_3312_; 
lean_dec(v_v_3296_);
lean_dec(v_u_3295_);
v___x_3311_ = lean_box(0);
v___x_3312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3312_, 0, v___x_3311_);
return v___x_3312_;
}
else
{
lean_object* v_head_3313_; lean_object* v_tail_3314_; lean_object* v_fst_3315_; lean_object* v_snd_3316_; lean_object* v___x_3317_; 
v_head_3313_ = lean_ctor_get(v_as_3298_, 0);
lean_inc(v_head_3313_);
v_tail_3314_ = lean_ctor_get(v_as_3298_, 1);
lean_inc(v_tail_3314_);
lean_dec_ref_known(v_as_3298_, 2);
v_fst_3315_ = lean_ctor_get(v_head_3313_, 0);
lean_inc(v_fst_3315_);
v_snd_3316_ = lean_ctor_get(v_head_3313_, 1);
lean_inc(v_snd_3316_);
lean_dec(v_head_3313_);
lean_inc(v_v_3296_);
lean_inc(v_u_3295_);
v___x_3317_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue(v_u_3295_, v_v_3296_, v_k_3297_, v_fst_3315_, v_snd_3316_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_, v___y_3309_);
if (lean_obj_tag(v___x_3317_) == 0)
{
lean_dec_ref_known(v___x_3317_, 1);
v_as_3298_ = v_tail_3314_;
goto _start;
}
else
{
lean_dec(v_tail_3314_);
lean_dec(v_v_3296_);
lean_dec(v_u_3295_);
return v___x_3317_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2___boxed(lean_object* v_u_3319_, lean_object* v_v_3320_, lean_object* v_k_3321_, lean_object* v_as_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_3319_, v_v_3320_, v_k_3321_, v_as_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_);
lean_dec(v___y_3333_);
lean_dec_ref(v___y_3332_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec(v___y_3324_);
lean_dec(v___y_3323_);
lean_dec_ref(v_k_3321_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(lean_object* v_u_3336_, lean_object* v_v_3337_, lean_object* v_k_3338_, lean_object* v_a_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_, lean_object* v_a_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_){
_start:
{
lean_object* v___x_3369_; 
v___x_3369_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3339_, v_a_3340_, v_a_3348_);
if (lean_obj_tag(v___x_3369_) == 0)
{
lean_object* v_a_3370_; lean_object* v_cnstrsOf_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; 
v_a_3370_ = lean_ctor_get(v___x_3369_, 0);
lean_inc(v_a_3370_);
lean_dec_ref_known(v___x_3369_, 1);
v_cnstrsOf_3371_ = lean_ctor_get(v_a_3370_, 4);
lean_inc_ref(v_cnstrsOf_3371_);
lean_dec(v_a_3370_);
lean_inc(v_v_3337_);
lean_inc(v_u_3336_);
v___x_3372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3372_, 0, v_u_3336_);
lean_ctor_set(v___x_3372_, 1, v_v_3337_);
v___x_3373_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_3371_, v___x_3372_);
lean_dec_ref_known(v___x_3372_, 2);
lean_dec_ref(v_cnstrsOf_3371_);
if (lean_obj_tag(v___x_3373_) == 1)
{
lean_object* v_val_3374_; lean_object* v___x_3375_; 
v_val_3374_ = lean_ctor_get(v___x_3373_, 0);
lean_inc(v_val_3374_);
lean_dec_ref_known(v___x_3373_, 1);
lean_inc(v_v_3337_);
lean_inc(v_u_3336_);
v___x_3375_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__2(v_u_3336_, v_v_3337_, v_k_3338_, v_val_3374_, v_a_3339_, v_a_3340_, v_a_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_);
if (lean_obj_tag(v___x_3375_) == 0)
{
lean_dec_ref_known(v___x_3375_, 1);
goto v___jp_3351_;
}
else
{
lean_dec(v_v_3337_);
lean_dec(v_u_3336_);
return v___x_3375_;
}
}
else
{
lean_dec(v___x_3373_);
goto v___jp_3351_;
}
}
else
{
lean_object* v_a_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3383_; 
lean_dec(v_v_3337_);
lean_dec(v_u_3336_);
v_a_3376_ = lean_ctor_get(v___x_3369_, 0);
v_isSharedCheck_3383_ = !lean_is_exclusive(v___x_3369_);
if (v_isSharedCheck_3383_ == 0)
{
v___x_3378_ = v___x_3369_;
v_isShared_3379_ = v_isSharedCheck_3383_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_a_3376_);
lean_dec(v___x_3369_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3383_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v___x_3381_; 
if (v_isShared_3379_ == 0)
{
v___x_3381_ = v___x_3378_;
goto v_reusejp_3380_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v_a_3376_);
v___x_3381_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3380_;
}
v_reusejp_3380_:
{
return v___x_3381_;
}
}
}
v___jp_3351_:
{
lean_object* v___x_3352_; 
v___x_3352_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3339_, v_a_3340_, v_a_3348_);
if (lean_obj_tag(v___x_3352_) == 0)
{
lean_object* v_a_3353_; lean_object* v_cnstrsOf_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; 
v_a_3353_ = lean_ctor_get(v___x_3352_, 0);
lean_inc(v_a_3353_);
lean_dec_ref_known(v___x_3352_, 1);
v_cnstrsOf_3354_ = lean_ctor_get(v_a_3353_, 4);
lean_inc_ref(v_cnstrsOf_3354_);
lean_dec(v_a_3353_);
lean_inc(v_u_3336_);
lean_inc(v_v_3337_);
v___x_3355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3355_, 0, v_v_3337_);
lean_ctor_set(v___x_3355_, 1, v_u_3336_);
v___x_3356_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_cnstrsOf_3354_, v___x_3355_);
lean_dec_ref_known(v___x_3355_, 2);
lean_dec_ref(v_cnstrsOf_3354_);
if (lean_obj_tag(v___x_3356_) == 1)
{
lean_object* v_val_3357_; lean_object* v___x_3358_; 
v_val_3357_ = lean_ctor_get(v___x_3356_, 0);
lean_inc(v_val_3357_);
lean_dec_ref_known(v___x_3356_, 1);
lean_inc(v_v_3337_);
lean_inc(v_u_3336_);
v___x_3358_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__1(v_u_3336_, v_v_3337_, v_k_3338_, v_val_3357_, v_a_3339_, v_a_3340_, v_a_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_);
if (lean_obj_tag(v___x_3358_) == 0)
{
lean_object* v___x_3359_; 
lean_dec_ref_known(v___x_3358_, 1);
v___x_3359_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3336_, v_v_3337_, v_k_3338_, v_a_3339_, v_a_3340_, v_a_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_);
return v___x_3359_;
}
else
{
lean_dec(v_v_3337_);
lean_dec(v_u_3336_);
return v___x_3358_;
}
}
else
{
lean_object* v___x_3360_; 
lean_dec(v___x_3356_);
v___x_3360_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEq(v_u_3336_, v_v_3337_, v_k_3338_, v_a_3339_, v_a_3340_, v_a_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_);
return v___x_3360_;
}
}
else
{
lean_object* v_a_3361_; lean_object* v___x_3363_; uint8_t v_isShared_3364_; uint8_t v_isSharedCheck_3368_; 
lean_dec(v_v_3337_);
lean_dec(v_u_3336_);
v_a_3361_ = lean_ctor_get(v___x_3352_, 0);
v_isSharedCheck_3368_ = !lean_is_exclusive(v___x_3352_);
if (v_isSharedCheck_3368_ == 0)
{
v___x_3363_ = v___x_3352_;
v_isShared_3364_ = v_isSharedCheck_3368_;
goto v_resetjp_3362_;
}
else
{
lean_inc(v_a_3361_);
lean_dec(v___x_3352_);
v___x_3363_ = lean_box(0);
v_isShared_3364_ = v_isSharedCheck_3368_;
goto v_resetjp_3362_;
}
v_resetjp_3362_:
{
lean_object* v___x_3366_; 
if (v_isShared_3364_ == 0)
{
v___x_3366_ = v___x_3363_;
goto v_reusejp_3365_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v_a_3361_);
v___x_3366_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3365_;
}
v_reusejp_3365_:
{
return v___x_3366_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate___boxed(lean_object* v_u_3384_, lean_object* v_v_3385_, lean_object* v_k_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_){
_start:
{
lean_object* v_res_3399_; 
v_res_3399_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3384_, v_v_3385_, v_k_3386_, v_a_3387_, v_a_3388_, v_a_3389_, v_a_3390_, v_a_3391_, v_a_3392_, v_a_3393_, v_a_3394_, v_a_3395_, v_a_3396_, v_a_3397_);
lean_dec(v_a_3397_);
lean_dec_ref(v_a_3396_);
lean_dec(v_a_3395_);
lean_dec_ref(v_a_3394_);
lean_dec(v_a_3393_);
lean_dec_ref(v_a_3392_);
lean_dec(v_a_3391_);
lean_dec_ref(v_a_3390_);
lean_dec(v_a_3389_);
lean_dec(v_a_3388_);
lean_dec(v_a_3387_);
lean_dec_ref(v_k_3386_);
return v_res_3399_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(lean_object* v_00_u03b2_3400_, lean_object* v_x_3401_, lean_object* v_x_3402_){
_start:
{
lean_object* v___x_3403_; 
v___x_3403_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___redArg(v_x_3401_, v_x_3402_);
return v___x_3403_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0___boxed(lean_object* v_00_u03b2_3404_, lean_object* v_x_3405_, lean_object* v_x_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0(v_00_u03b2_3404_, v_x_3405_, v_x_3406_);
lean_dec_ref(v_x_3406_);
lean_dec_ref(v_x_3405_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(lean_object* v_00_u03b2_3408_, lean_object* v_x_3409_, size_t v_x_3410_, lean_object* v_x_3411_){
_start:
{
lean_object* v___x_3412_; 
v___x_3412_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___redArg(v_x_3409_, v_x_3410_, v_x_3411_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3413_, lean_object* v_x_3414_, lean_object* v_x_3415_, lean_object* v_x_3416_){
_start:
{
size_t v_x_4253__boxed_3417_; lean_object* v_res_3418_; 
v_x_4253__boxed_3417_ = lean_unbox_usize(v_x_3415_);
lean_dec(v_x_3415_);
v_res_3418_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0(v_00_u03b2_3413_, v_x_3414_, v_x_4253__boxed_3417_, v_x_3416_);
lean_dec_ref(v_x_3416_);
lean_dec_ref(v_x_3414_);
return v_res_3418_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3419_, lean_object* v_keys_3420_, lean_object* v_vals_3421_, lean_object* v_heq_3422_, lean_object* v_i_3423_, lean_object* v_k_3424_){
_start:
{
lean_object* v___x_3425_; 
v___x_3425_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___redArg(v_keys_3420_, v_vals_3421_, v_i_3423_, v_k_3424_);
return v___x_3425_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3426_, lean_object* v_keys_3427_, lean_object* v_vals_3428_, lean_object* v_heq_3429_, lean_object* v_i_3430_, lean_object* v_k_3431_){
_start:
{
lean_object* v_res_3432_; 
v_res_3432_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate_spec__0_spec__0_spec__1(v_00_u03b2_3426_, v_keys_3427_, v_vals_3428_, v_heq_3429_, v_i_3430_, v_k_3431_);
lean_dec_ref(v_k_3431_);
lean_dec_ref(v_vals_3428_);
lean_dec_ref(v_keys_3427_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_x_3433_, lean_object* v_x_3434_, lean_object* v_x_3435_, lean_object* v_x_3436_){
_start:
{
lean_object* v_ks_3437_; lean_object* v_vs_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3462_; 
v_ks_3437_ = lean_ctor_get(v_x_3433_, 0);
v_vs_3438_ = lean_ctor_get(v_x_3433_, 1);
v_isSharedCheck_3462_ = !lean_is_exclusive(v_x_3433_);
if (v_isSharedCheck_3462_ == 0)
{
v___x_3440_ = v_x_3433_;
v_isShared_3441_ = v_isSharedCheck_3462_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_vs_3438_);
lean_inc(v_ks_3437_);
lean_dec(v_x_3433_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3462_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3442_; uint8_t v___x_3443_; 
v___x_3442_ = lean_array_get_size(v_ks_3437_);
v___x_3443_ = lean_nat_dec_lt(v_x_3434_, v___x_3442_);
if (v___x_3443_ == 0)
{
lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3447_; 
lean_dec(v_x_3434_);
v___x_3444_ = lean_array_push(v_ks_3437_, v_x_3435_);
v___x_3445_ = lean_array_push(v_vs_3438_, v_x_3436_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 1, v___x_3445_);
lean_ctor_set(v___x_3440_, 0, v___x_3444_);
v___x_3447_ = v___x_3440_;
goto v_reusejp_3446_;
}
else
{
lean_object* v_reuseFailAlloc_3448_; 
v_reuseFailAlloc_3448_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3448_, 0, v___x_3444_);
lean_ctor_set(v_reuseFailAlloc_3448_, 1, v___x_3445_);
v___x_3447_ = v_reuseFailAlloc_3448_;
goto v_reusejp_3446_;
}
v_reusejp_3446_:
{
return v___x_3447_;
}
}
else
{
lean_object* v_k_x27_3449_; uint8_t v___x_3450_; 
v_k_x27_3449_ = lean_array_fget_borrowed(v_ks_3437_, v_x_3434_);
v___x_3450_ = lean_int_dec_eq(v_x_3435_, v_k_x27_3449_);
if (v___x_3450_ == 0)
{
lean_object* v___x_3452_; 
if (v_isShared_3441_ == 0)
{
v___x_3452_ = v___x_3440_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3456_; 
v_reuseFailAlloc_3456_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3456_, 0, v_ks_3437_);
lean_ctor_set(v_reuseFailAlloc_3456_, 1, v_vs_3438_);
v___x_3452_ = v_reuseFailAlloc_3456_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3453_ = lean_unsigned_to_nat(1u);
v___x_3454_ = lean_nat_add(v_x_3434_, v___x_3453_);
lean_dec(v_x_3434_);
v_x_3433_ = v___x_3452_;
v_x_3434_ = v___x_3454_;
goto _start;
}
}
else
{
lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3460_; 
v___x_3457_ = lean_array_fset(v_ks_3437_, v_x_3434_, v_x_3435_);
v___x_3458_ = lean_array_fset(v_vs_3438_, v_x_3434_, v_x_3436_);
lean_dec(v_x_3434_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 1, v___x_3458_);
lean_ctor_set(v___x_3440_, 0, v___x_3457_);
v___x_3460_ = v___x_3440_;
goto v_reusejp_3459_;
}
else
{
lean_object* v_reuseFailAlloc_3461_; 
v_reuseFailAlloc_3461_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3461_, 0, v___x_3457_);
lean_ctor_set(v_reuseFailAlloc_3461_, 1, v___x_3458_);
v___x_3460_ = v_reuseFailAlloc_3461_;
goto v_reusejp_3459_;
}
v_reusejp_3459_:
{
return v___x_3460_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(lean_object* v_n_3463_, lean_object* v_k_3464_, lean_object* v_v_3465_){
_start:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; 
v___x_3466_ = lean_unsigned_to_nat(0u);
v___x_3467_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_n_3463_, v___x_3466_, v_k_3464_, v_v_3465_);
return v___x_3467_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_3468_; lean_object* v_intZero_3469_; 
v_natZero_3468_ = lean_unsigned_to_nat(0u);
v_intZero_3469_ = lean_nat_to_int(v_natZero_3468_);
return v_intZero_3469_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(lean_object* v_x_3470_, size_t v_x_3471_, size_t v_x_3472_, lean_object* v_x_3473_, lean_object* v_x_3474_){
_start:
{
if (lean_obj_tag(v_x_3470_) == 0)
{
lean_object* v_es_3475_; size_t v___x_3476_; size_t v___x_3477_; lean_object* v_j_3478_; lean_object* v___x_3479_; uint8_t v___x_3480_; 
v_es_3475_ = lean_ctor_get(v_x_3470_, 0);
v___x_3476_ = ((size_t)31ULL);
v___x_3477_ = lean_usize_land(v_x_3471_, v___x_3476_);
v_j_3478_ = lean_usize_to_nat(v___x_3477_);
v___x_3479_ = lean_array_get_size(v_es_3475_);
v___x_3480_ = lean_nat_dec_lt(v_j_3478_, v___x_3479_);
if (v___x_3480_ == 0)
{
lean_dec(v_j_3478_);
lean_dec(v_x_3474_);
lean_dec(v_x_3473_);
return v_x_3470_;
}
else
{
lean_object* v___x_3482_; uint8_t v_isShared_3483_; uint8_t v_isSharedCheck_3519_; 
lean_inc_ref(v_es_3475_);
v_isSharedCheck_3519_ = !lean_is_exclusive(v_x_3470_);
if (v_isSharedCheck_3519_ == 0)
{
lean_object* v_unused_3520_; 
v_unused_3520_ = lean_ctor_get(v_x_3470_, 0);
lean_dec(v_unused_3520_);
v___x_3482_ = v_x_3470_;
v_isShared_3483_ = v_isSharedCheck_3519_;
goto v_resetjp_3481_;
}
else
{
lean_dec(v_x_3470_);
v___x_3482_ = lean_box(0);
v_isShared_3483_ = v_isSharedCheck_3519_;
goto v_resetjp_3481_;
}
v_resetjp_3481_:
{
lean_object* v_v_3484_; lean_object* v___x_3485_; lean_object* v_xs_x27_3486_; lean_object* v___y_3488_; 
v_v_3484_ = lean_array_fget(v_es_3475_, v_j_3478_);
v___x_3485_ = lean_box(0);
v_xs_x27_3486_ = lean_array_fset(v_es_3475_, v_j_3478_, v___x_3485_);
switch(lean_obj_tag(v_v_3484_))
{
case 0:
{
lean_object* v_key_3493_; lean_object* v_val_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3504_; 
v_key_3493_ = lean_ctor_get(v_v_3484_, 0);
v_val_3494_ = lean_ctor_get(v_v_3484_, 1);
v_isSharedCheck_3504_ = !lean_is_exclusive(v_v_3484_);
if (v_isSharedCheck_3504_ == 0)
{
v___x_3496_ = v_v_3484_;
v_isShared_3497_ = v_isSharedCheck_3504_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_val_3494_);
lean_inc(v_key_3493_);
lean_dec(v_v_3484_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3504_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
uint8_t v___x_3498_; 
v___x_3498_ = lean_int_dec_eq(v_x_3473_, v_key_3493_);
if (v___x_3498_ == 0)
{
lean_object* v___x_3499_; lean_object* v___x_3500_; 
lean_del_object(v___x_3496_);
v___x_3499_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3493_, v_val_3494_, v_x_3473_, v_x_3474_);
v___x_3500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3500_, 0, v___x_3499_);
v___y_3488_ = v___x_3500_;
goto v___jp_3487_;
}
else
{
lean_object* v___x_3502_; 
lean_dec(v_val_3494_);
lean_dec(v_key_3493_);
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 1, v_x_3474_);
lean_ctor_set(v___x_3496_, 0, v_x_3473_);
v___x_3502_ = v___x_3496_;
goto v_reusejp_3501_;
}
else
{
lean_object* v_reuseFailAlloc_3503_; 
v_reuseFailAlloc_3503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3503_, 0, v_x_3473_);
lean_ctor_set(v_reuseFailAlloc_3503_, 1, v_x_3474_);
v___x_3502_ = v_reuseFailAlloc_3503_;
goto v_reusejp_3501_;
}
v_reusejp_3501_:
{
v___y_3488_ = v___x_3502_;
goto v___jp_3487_;
}
}
}
}
case 1:
{
lean_object* v_node_3505_; lean_object* v___x_3507_; uint8_t v_isShared_3508_; uint8_t v_isSharedCheck_3517_; 
v_node_3505_ = lean_ctor_get(v_v_3484_, 0);
v_isSharedCheck_3517_ = !lean_is_exclusive(v_v_3484_);
if (v_isSharedCheck_3517_ == 0)
{
v___x_3507_ = v_v_3484_;
v_isShared_3508_ = v_isSharedCheck_3517_;
goto v_resetjp_3506_;
}
else
{
lean_inc(v_node_3505_);
lean_dec(v_v_3484_);
v___x_3507_ = lean_box(0);
v_isShared_3508_ = v_isSharedCheck_3517_;
goto v_resetjp_3506_;
}
v_resetjp_3506_:
{
size_t v___x_3509_; size_t v___x_3510_; size_t v___x_3511_; size_t v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3515_; 
v___x_3509_ = ((size_t)5ULL);
v___x_3510_ = lean_usize_shift_right(v_x_3471_, v___x_3509_);
v___x_3511_ = ((size_t)1ULL);
v___x_3512_ = lean_usize_add(v_x_3472_, v___x_3511_);
v___x_3513_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_node_3505_, v___x_3510_, v___x_3512_, v_x_3473_, v_x_3474_);
if (v_isShared_3508_ == 0)
{
lean_ctor_set(v___x_3507_, 0, v___x_3513_);
v___x_3515_ = v___x_3507_;
goto v_reusejp_3514_;
}
else
{
lean_object* v_reuseFailAlloc_3516_; 
v_reuseFailAlloc_3516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3516_, 0, v___x_3513_);
v___x_3515_ = v_reuseFailAlloc_3516_;
goto v_reusejp_3514_;
}
v_reusejp_3514_:
{
v___y_3488_ = v___x_3515_;
goto v___jp_3487_;
}
}
}
default: 
{
lean_object* v___x_3518_; 
v___x_3518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3518_, 0, v_x_3473_);
lean_ctor_set(v___x_3518_, 1, v_x_3474_);
v___y_3488_ = v___x_3518_;
goto v___jp_3487_;
}
}
v___jp_3487_:
{
lean_object* v___x_3489_; lean_object* v___x_3491_; 
v___x_3489_ = lean_array_fset(v_xs_x27_3486_, v_j_3478_, v___y_3488_);
lean_dec(v_j_3478_);
if (v_isShared_3483_ == 0)
{
lean_ctor_set(v___x_3482_, 0, v___x_3489_);
v___x_3491_ = v___x_3482_;
goto v_reusejp_3490_;
}
else
{
lean_object* v_reuseFailAlloc_3492_; 
v_reuseFailAlloc_3492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3492_, 0, v___x_3489_);
v___x_3491_ = v_reuseFailAlloc_3492_;
goto v_reusejp_3490_;
}
v_reusejp_3490_:
{
return v___x_3491_;
}
}
}
}
}
else
{
lean_object* v_ks_3521_; lean_object* v_vs_3522_; lean_object* v___x_3524_; uint8_t v_isShared_3525_; uint8_t v_isSharedCheck_3540_; 
v_ks_3521_ = lean_ctor_get(v_x_3470_, 0);
v_vs_3522_ = lean_ctor_get(v_x_3470_, 1);
v_isSharedCheck_3540_ = !lean_is_exclusive(v_x_3470_);
if (v_isSharedCheck_3540_ == 0)
{
v___x_3524_ = v_x_3470_;
v_isShared_3525_ = v_isSharedCheck_3540_;
goto v_resetjp_3523_;
}
else
{
lean_inc(v_vs_3522_);
lean_inc(v_ks_3521_);
lean_dec(v_x_3470_);
v___x_3524_ = lean_box(0);
v_isShared_3525_ = v_isSharedCheck_3540_;
goto v_resetjp_3523_;
}
v_resetjp_3523_:
{
lean_object* v___x_3527_; 
if (v_isShared_3525_ == 0)
{
v___x_3527_ = v___x_3524_;
goto v_reusejp_3526_;
}
else
{
lean_object* v_reuseFailAlloc_3539_; 
v_reuseFailAlloc_3539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3539_, 0, v_ks_3521_);
lean_ctor_set(v_reuseFailAlloc_3539_, 1, v_vs_3522_);
v___x_3527_ = v_reuseFailAlloc_3539_;
goto v_reusejp_3526_;
}
v_reusejp_3526_:
{
lean_object* v_newNode_3528_; size_t v___x_3529_; uint8_t v___x_3530_; 
v_newNode_3528_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v___x_3527_, v_x_3473_, v_x_3474_);
v___x_3529_ = ((size_t)7ULL);
v___x_3530_ = lean_usize_dec_le(v___x_3529_, v_x_3472_);
if (v___x_3530_ == 0)
{
lean_object* v___x_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; 
v___x_3531_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3528_);
v___x_3532_ = lean_unsigned_to_nat(4u);
v___x_3533_ = lean_nat_dec_lt(v___x_3531_, v___x_3532_);
lean_dec(v___x_3531_);
if (v___x_3533_ == 0)
{
lean_object* v_ks_3534_; lean_object* v_vs_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; 
v_ks_3534_ = lean_ctor_get(v_newNode_3528_, 0);
lean_inc_ref(v_ks_3534_);
v_vs_3535_ = lean_ctor_get(v_newNode_3528_, 1);
lean_inc_ref(v_vs_3535_);
lean_dec_ref(v_newNode_3528_);
v___x_3536_ = lean_unsigned_to_nat(0u);
v___x_3537_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist_spec__0_spec__0___redArg___closed__0);
v___x_3538_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_x_3472_, v_ks_3534_, v_vs_3535_, v___x_3536_, v___x_3537_);
lean_dec_ref(v_vs_3535_);
lean_dec_ref(v_ks_3534_);
return v___x_3538_;
}
else
{
return v_newNode_3528_;
}
}
else
{
return v_newNode_3528_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(size_t v_depth_3541_, lean_object* v_keys_3542_, lean_object* v_vals_3543_, lean_object* v_i_3544_, lean_object* v_entries_3545_){
_start:
{
lean_object* v___x_3546_; uint8_t v___x_3547_; 
v___x_3546_ = lean_array_get_size(v_keys_3542_);
v___x_3547_ = lean_nat_dec_lt(v_i_3544_, v___x_3546_);
if (v___x_3547_ == 0)
{
lean_dec(v_i_3544_);
return v_entries_3545_;
}
else
{
lean_object* v_k_3548_; lean_object* v_v_3549_; uint64_t v___y_3551_; lean_object* v_intZero_3562_; uint8_t v_isNeg_3563_; 
v_k_3548_ = lean_array_fget_borrowed(v_keys_3542_, v_i_3544_);
v_v_3549_ = lean_array_fget_borrowed(v_vals_3543_, v_i_3544_);
v_intZero_3562_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3563_ = lean_int_dec_lt(v_k_3548_, v_intZero_3562_);
if (v_isNeg_3563_ == 0)
{
lean_object* v_a_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; uint64_t v___x_3567_; 
v_a_3564_ = lean_nat_abs(v_k_3548_);
v___x_3565_ = lean_unsigned_to_nat(2u);
v___x_3566_ = lean_nat_mul(v___x_3565_, v_a_3564_);
lean_dec(v_a_3564_);
v___x_3567_ = lean_uint64_of_nat(v___x_3566_);
lean_dec(v___x_3566_);
v___y_3551_ = v___x_3567_;
goto v___jp_3550_;
}
else
{
lean_object* v_abs_3568_; lean_object* v_one_3569_; lean_object* v_a_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; uint64_t v___x_3574_; 
v_abs_3568_ = lean_nat_abs(v_k_3548_);
v_one_3569_ = lean_unsigned_to_nat(1u);
v_a_3570_ = lean_nat_sub(v_abs_3568_, v_one_3569_);
lean_dec(v_abs_3568_);
v___x_3571_ = lean_unsigned_to_nat(2u);
v___x_3572_ = lean_nat_mul(v___x_3571_, v_a_3570_);
lean_dec(v_a_3570_);
v___x_3573_ = lean_nat_add(v___x_3572_, v_one_3569_);
lean_dec(v___x_3572_);
v___x_3574_ = lean_uint64_of_nat(v___x_3573_);
lean_dec(v___x_3573_);
v___y_3551_ = v___x_3574_;
goto v___jp_3550_;
}
v___jp_3550_:
{
size_t v_h_3552_; size_t v___x_3553_; lean_object* v___x_3554_; size_t v___x_3555_; size_t v___x_3556_; size_t v___x_3557_; size_t v_h_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; 
v_h_3552_ = lean_uint64_to_usize(v___y_3551_);
v___x_3553_ = ((size_t)5ULL);
v___x_3554_ = lean_unsigned_to_nat(1u);
v___x_3555_ = ((size_t)1ULL);
v___x_3556_ = lean_usize_sub(v_depth_3541_, v___x_3555_);
v___x_3557_ = lean_usize_mul(v___x_3553_, v___x_3556_);
v_h_3558_ = lean_usize_shift_right(v_h_3552_, v___x_3557_);
v___x_3559_ = lean_nat_add(v_i_3544_, v___x_3554_);
lean_dec(v_i_3544_);
lean_inc(v_v_3549_);
lean_inc(v_k_3548_);
v___x_3560_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_entries_3545_, v_h_3558_, v_depth_3541_, v_k_3548_, v_v_3549_);
v_i_3544_ = v___x_3559_;
v_entries_3545_ = v___x_3560_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_3575_, lean_object* v_keys_3576_, lean_object* v_vals_3577_, lean_object* v_i_3578_, lean_object* v_entries_3579_){
_start:
{
size_t v_depth_boxed_3580_; lean_object* v_res_3581_; 
v_depth_boxed_3580_ = lean_unbox_usize(v_depth_3575_);
lean_dec(v_depth_3575_);
v_res_3581_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_boxed_3580_, v_keys_3576_, v_vals_3577_, v_i_3578_, v_entries_3579_);
lean_dec_ref(v_vals_3577_);
lean_dec_ref(v_keys_3576_);
return v_res_3581_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg___boxed(lean_object* v_x_3582_, lean_object* v_x_3583_, lean_object* v_x_3584_, lean_object* v_x_3585_, lean_object* v_x_3586_){
_start:
{
size_t v_x_13382__boxed_3587_; size_t v_x_13383__boxed_3588_; lean_object* v_res_3589_; 
v_x_13382__boxed_3587_ = lean_unbox_usize(v_x_3583_);
lean_dec(v_x_3583_);
v_x_13383__boxed_3588_ = lean_unbox_usize(v_x_3584_);
lean_dec(v_x_3584_);
v_res_3589_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3582_, v_x_13382__boxed_3587_, v_x_13383__boxed_3588_, v_x_3585_, v_x_3586_);
return v_res_3589_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(lean_object* v_x_3590_, lean_object* v_x_3591_, lean_object* v_x_3592_){
_start:
{
uint64_t v___y_3594_; lean_object* v_intZero_3598_; uint8_t v_isNeg_3599_; 
v_intZero_3598_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3599_ = lean_int_dec_lt(v_x_3591_, v_intZero_3598_);
if (v_isNeg_3599_ == 0)
{
lean_object* v_a_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; uint64_t v___x_3603_; 
v_a_3600_ = lean_nat_abs(v_x_3591_);
v___x_3601_ = lean_unsigned_to_nat(2u);
v___x_3602_ = lean_nat_mul(v___x_3601_, v_a_3600_);
lean_dec(v_a_3600_);
v___x_3603_ = lean_uint64_of_nat(v___x_3602_);
lean_dec(v___x_3602_);
v___y_3594_ = v___x_3603_;
goto v___jp_3593_;
}
else
{
lean_object* v_abs_3604_; lean_object* v_one_3605_; lean_object* v_a_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; uint64_t v___x_3610_; 
v_abs_3604_ = lean_nat_abs(v_x_3591_);
v_one_3605_ = lean_unsigned_to_nat(1u);
v_a_3606_ = lean_nat_sub(v_abs_3604_, v_one_3605_);
lean_dec(v_abs_3604_);
v___x_3607_ = lean_unsigned_to_nat(2u);
v___x_3608_ = lean_nat_mul(v___x_3607_, v_a_3606_);
lean_dec(v_a_3606_);
v___x_3609_ = lean_nat_add(v___x_3608_, v_one_3605_);
lean_dec(v___x_3608_);
v___x_3610_ = lean_uint64_of_nat(v___x_3609_);
lean_dec(v___x_3609_);
v___y_3594_ = v___x_3610_;
goto v___jp_3593_;
}
v___jp_3593_:
{
size_t v___x_3595_; size_t v___x_3596_; lean_object* v___x_3597_; 
v___x_3595_ = lean_uint64_to_usize(v___y_3594_);
v___x_3596_ = ((size_t)1ULL);
v___x_3597_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3590_, v___x_3595_, v___x_3596_, v_x_3591_, v_x_3592_);
return v___x_3597_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0(lean_object* v_u_3611_, lean_object* v___y_3612_, lean_object* v_k_3613_, lean_object* v_s_3614_){
_start:
{
lean_object* v_id_3615_; lean_object* v_nodes_3616_; lean_object* v_nodeMap_3617_; lean_object* v_cnstrs_3618_; lean_object* v_cnstrsOf_3619_; lean_object* v_cnstrPeers_3620_; lean_object* v_zero_x3f_3621_; lean_object* v_fixed_3622_; lean_object* v_sources_3623_; lean_object* v_targets_3624_; lean_object* v_proofs_3625_; lean_object* v_propagate_3626_; lean_object* v___x_3628_; uint8_t v_isShared_3629_; uint8_t v_isSharedCheck_3635_; 
v_id_3615_ = lean_ctor_get(v_s_3614_, 0);
v_nodes_3616_ = lean_ctor_get(v_s_3614_, 1);
v_nodeMap_3617_ = lean_ctor_get(v_s_3614_, 2);
v_cnstrs_3618_ = lean_ctor_get(v_s_3614_, 3);
v_cnstrsOf_3619_ = lean_ctor_get(v_s_3614_, 4);
v_cnstrPeers_3620_ = lean_ctor_get(v_s_3614_, 5);
v_zero_x3f_3621_ = lean_ctor_get(v_s_3614_, 6);
v_fixed_3622_ = lean_ctor_get(v_s_3614_, 7);
v_sources_3623_ = lean_ctor_get(v_s_3614_, 8);
v_targets_3624_ = lean_ctor_get(v_s_3614_, 9);
v_proofs_3625_ = lean_ctor_get(v_s_3614_, 10);
v_propagate_3626_ = lean_ctor_get(v_s_3614_, 11);
v_isSharedCheck_3635_ = !lean_is_exclusive(v_s_3614_);
if (v_isSharedCheck_3635_ == 0)
{
v___x_3628_ = v_s_3614_;
v_isShared_3629_ = v_isSharedCheck_3635_;
goto v_resetjp_3627_;
}
else
{
lean_inc(v_propagate_3626_);
lean_inc(v_proofs_3625_);
lean_inc(v_targets_3624_);
lean_inc(v_sources_3623_);
lean_inc(v_fixed_3622_);
lean_inc(v_zero_x3f_3621_);
lean_inc(v_cnstrPeers_3620_);
lean_inc(v_cnstrsOf_3619_);
lean_inc(v_cnstrs_3618_);
lean_inc(v_nodeMap_3617_);
lean_inc(v_nodes_3616_);
lean_inc(v_id_3615_);
lean_dec(v_s_3614_);
v___x_3628_ = lean_box(0);
v_isShared_3629_ = v_isSharedCheck_3635_;
goto v_resetjp_3627_;
}
v_resetjp_3627_:
{
lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3633_; 
v___x_3630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3630_, 0, v_u_3611_);
lean_ctor_set(v___x_3630_, 1, v___y_3612_);
v___x_3631_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_fixed_3622_, v_k_3613_, v___x_3630_);
if (v_isShared_3629_ == 0)
{
lean_ctor_set(v___x_3628_, 7, v___x_3631_);
v___x_3633_ = v___x_3628_;
goto v_reusejp_3632_;
}
else
{
lean_object* v_reuseFailAlloc_3634_; 
v_reuseFailAlloc_3634_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_3634_, 0, v_id_3615_);
lean_ctor_set(v_reuseFailAlloc_3634_, 1, v_nodes_3616_);
lean_ctor_set(v_reuseFailAlloc_3634_, 2, v_nodeMap_3617_);
lean_ctor_set(v_reuseFailAlloc_3634_, 3, v_cnstrs_3618_);
lean_ctor_set(v_reuseFailAlloc_3634_, 4, v_cnstrsOf_3619_);
lean_ctor_set(v_reuseFailAlloc_3634_, 5, v_cnstrPeers_3620_);
lean_ctor_set(v_reuseFailAlloc_3634_, 6, v_zero_x3f_3621_);
lean_ctor_set(v_reuseFailAlloc_3634_, 7, v___x_3631_);
lean_ctor_set(v_reuseFailAlloc_3634_, 8, v_sources_3623_);
lean_ctor_set(v_reuseFailAlloc_3634_, 9, v_targets_3624_);
lean_ctor_set(v_reuseFailAlloc_3634_, 10, v_proofs_3625_);
lean_ctor_set(v_reuseFailAlloc_3634_, 11, v_propagate_3626_);
v___x_3633_ = v_reuseFailAlloc_3634_;
goto v_reusejp_3632_;
}
v_reusejp_3632_:
{
return v___x_3633_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(lean_object* v_keys_3636_, lean_object* v_vals_3637_, lean_object* v_i_3638_, lean_object* v_k_3639_){
_start:
{
lean_object* v___x_3640_; uint8_t v___x_3641_; 
v___x_3640_ = lean_array_get_size(v_keys_3636_);
v___x_3641_ = lean_nat_dec_lt(v_i_3638_, v___x_3640_);
if (v___x_3641_ == 0)
{
lean_object* v___x_3642_; 
lean_dec(v_i_3638_);
v___x_3642_ = lean_box(0);
return v___x_3642_;
}
else
{
lean_object* v_k_x27_3643_; uint8_t v___x_3644_; 
v_k_x27_3643_ = lean_array_fget_borrowed(v_keys_3636_, v_i_3638_);
v___x_3644_ = lean_int_dec_eq(v_k_3639_, v_k_x27_3643_);
if (v___x_3644_ == 0)
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3645_ = lean_unsigned_to_nat(1u);
v___x_3646_ = lean_nat_add(v_i_3638_, v___x_3645_);
lean_dec(v_i_3638_);
v_i_3638_ = v___x_3646_;
goto _start;
}
else
{
lean_object* v___x_3648_; lean_object* v___x_3649_; 
v___x_3648_ = lean_array_fget_borrowed(v_vals_3637_, v_i_3638_);
lean_dec(v_i_3638_);
lean_inc(v___x_3648_);
v___x_3649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3649_, 0, v___x_3648_);
return v___x_3649_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_keys_3650_, lean_object* v_vals_3651_, lean_object* v_i_3652_, lean_object* v_k_3653_){
_start:
{
lean_object* v_res_3654_; 
v_res_3654_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3650_, v_vals_3651_, v_i_3652_, v_k_3653_);
lean_dec(v_k_3653_);
lean_dec_ref(v_vals_3651_);
lean_dec_ref(v_keys_3650_);
return v_res_3654_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(lean_object* v_x_3655_, size_t v_x_3656_, lean_object* v_x_3657_){
_start:
{
if (lean_obj_tag(v_x_3655_) == 0)
{
lean_object* v_es_3658_; lean_object* v___x_3659_; size_t v___x_3660_; size_t v___x_3661_; lean_object* v_j_3662_; lean_object* v___x_3663_; 
v_es_3658_ = lean_ctor_get(v_x_3655_, 0);
v___x_3659_ = lean_box(2);
v___x_3660_ = ((size_t)31ULL);
v___x_3661_ = lean_usize_land(v_x_3656_, v___x_3660_);
v_j_3662_ = lean_usize_to_nat(v___x_3661_);
v___x_3663_ = lean_array_get_borrowed(v___x_3659_, v_es_3658_, v_j_3662_);
lean_dec(v_j_3662_);
switch(lean_obj_tag(v___x_3663_))
{
case 0:
{
lean_object* v_key_3664_; lean_object* v_val_3665_; uint8_t v___x_3666_; 
v_key_3664_ = lean_ctor_get(v___x_3663_, 0);
v_val_3665_ = lean_ctor_get(v___x_3663_, 1);
v___x_3666_ = lean_int_dec_eq(v_x_3657_, v_key_3664_);
if (v___x_3666_ == 0)
{
lean_object* v___x_3667_; 
v___x_3667_ = lean_box(0);
return v___x_3667_;
}
else
{
lean_object* v___x_3668_; 
lean_inc(v_val_3665_);
v___x_3668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3668_, 0, v_val_3665_);
return v___x_3668_;
}
}
case 1:
{
lean_object* v_node_3669_; size_t v___x_3670_; size_t v___x_3671_; 
v_node_3669_ = lean_ctor_get(v___x_3663_, 0);
v___x_3670_ = ((size_t)5ULL);
v___x_3671_ = lean_usize_shift_right(v_x_3656_, v___x_3670_);
v_x_3655_ = v_node_3669_;
v_x_3656_ = v___x_3671_;
goto _start;
}
default: 
{
lean_object* v___x_3673_; 
v___x_3673_ = lean_box(0);
return v___x_3673_;
}
}
}
else
{
lean_object* v_ks_3674_; lean_object* v_vs_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; 
v_ks_3674_ = lean_ctor_get(v_x_3655_, 0);
v_vs_3675_ = lean_ctor_get(v_x_3655_, 1);
v___x_3676_ = lean_unsigned_to_nat(0u);
v___x_3677_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_ks_3674_, v_vs_3675_, v___x_3676_, v_x_3657_);
return v___x_3677_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg___boxed(lean_object* v_x_3678_, lean_object* v_x_3679_, lean_object* v_x_3680_){
_start:
{
size_t v_x_13615__boxed_3681_; lean_object* v_res_3682_; 
v_x_13615__boxed_3681_ = lean_unbox_usize(v_x_3679_);
lean_dec(v_x_3679_);
v_res_3682_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3678_, v_x_13615__boxed_3681_, v_x_3680_);
lean_dec(v_x_3680_);
lean_dec_ref(v_x_3678_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(lean_object* v_x_3683_, lean_object* v_x_3684_){
_start:
{
uint64_t v___y_3686_; lean_object* v_intZero_3689_; uint8_t v_isNeg_3690_; 
v_intZero_3689_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v_isNeg_3690_ = lean_int_dec_lt(v_x_3684_, v_intZero_3689_);
if (v_isNeg_3690_ == 0)
{
lean_object* v_a_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; uint64_t v___x_3694_; 
v_a_3691_ = lean_nat_abs(v_x_3684_);
v___x_3692_ = lean_unsigned_to_nat(2u);
v___x_3693_ = lean_nat_mul(v___x_3692_, v_a_3691_);
lean_dec(v_a_3691_);
v___x_3694_ = lean_uint64_of_nat(v___x_3693_);
lean_dec(v___x_3693_);
v___y_3686_ = v___x_3694_;
goto v___jp_3685_;
}
else
{
lean_object* v_abs_3695_; lean_object* v_one_3696_; lean_object* v_a_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; uint64_t v___x_3701_; 
v_abs_3695_ = lean_nat_abs(v_x_3684_);
v_one_3696_ = lean_unsigned_to_nat(1u);
v_a_3697_ = lean_nat_sub(v_abs_3695_, v_one_3696_);
lean_dec(v_abs_3695_);
v___x_3698_ = lean_unsigned_to_nat(2u);
v___x_3699_ = lean_nat_mul(v___x_3698_, v_a_3697_);
lean_dec(v_a_3697_);
v___x_3700_ = lean_nat_add(v___x_3699_, v_one_3696_);
lean_dec(v___x_3699_);
v___x_3701_ = lean_uint64_of_nat(v___x_3700_);
lean_dec(v___x_3700_);
v___y_3686_ = v___x_3701_;
goto v___jp_3685_;
}
v___jp_3685_:
{
size_t v___x_3687_; lean_object* v___x_3688_; 
v___x_3687_ = lean_uint64_to_usize(v___y_3686_);
v___x_3688_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3683_, v___x_3687_, v_x_3684_);
return v___x_3688_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg___boxed(lean_object* v_x_3702_, lean_object* v_x_3703_){
_start:
{
lean_object* v_res_3704_; 
v_res_3704_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3702_, v_x_3703_);
lean_dec(v_x_3703_);
lean_dec_ref(v_x_3702_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(lean_object* v_u_3705_, lean_object* v_as_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_){
_start:
{
if (lean_obj_tag(v_as_3706_) == 0)
{
lean_object* v___x_3719_; lean_object* v___x_3720_; 
lean_dec(v_u_3705_);
v___x_3719_ = lean_box(0);
v___x_3720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3720_, 0, v___x_3719_);
return v___x_3720_;
}
else
{
lean_object* v_head_3721_; lean_object* v_tail_3722_; lean_object* v___x_3723_; 
v_head_3721_ = lean_ctor_get(v_as_3706_, 0);
lean_inc(v_head_3721_);
v_tail_3722_ = lean_ctor_get(v_as_3706_, 1);
lean_inc(v_tail_3722_);
lean_dec_ref_known(v_as_3706_, 2);
lean_inc(v_u_3705_);
v___x_3723_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqCore(v_u_3705_, v_head_3721_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_, v___y_3715_, v___y_3716_, v___y_3717_);
if (lean_obj_tag(v___x_3723_) == 0)
{
lean_dec_ref_known(v___x_3723_, 1);
v_as_3706_ = v_tail_3722_;
goto _start;
}
else
{
lean_dec(v_tail_3722_);
lean_dec(v_u_3705_);
return v___x_3723_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1___boxed(lean_object* v_u_3725_, lean_object* v_as_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_){
_start:
{
lean_object* v_res_3739_; 
v_res_3739_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3725_, v_as_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_);
lean_dec(v___y_3737_);
lean_dec_ref(v___y_3736_);
lean_dec(v___y_3735_);
lean_dec_ref(v___y_3734_);
lean_dec(v___y_3733_);
lean_dec_ref(v___y_3732_);
lean_dec(v___y_3731_);
lean_dec_ref(v___y_3730_);
lean_dec(v___y_3729_);
lean_dec(v___y_3728_);
lean_dec(v___y_3727_);
return v_res_3739_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(lean_object* v_u_3740_, lean_object* v_z_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_, lean_object* v_a_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_, lean_object* v_a_3750_, lean_object* v_a_3751_, lean_object* v_a_3752_){
_start:
{
lean_object* v___x_3754_; 
v___x_3754_ = l_Lean_Meta_Grind_Order_isPartialOrder(v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_, v_a_3746_, v_a_3747_, v_a_3748_, v_a_3749_, v_a_3750_, v_a_3751_, v_a_3752_);
if (lean_obj_tag(v___x_3754_) == 0)
{
lean_object* v_a_3755_; lean_object* v___x_3757_; uint8_t v_isShared_3758_; uint8_t v_isSharedCheck_3828_; 
v_a_3755_ = lean_ctor_get(v___x_3754_, 0);
v_isSharedCheck_3828_ = !lean_is_exclusive(v___x_3754_);
if (v_isSharedCheck_3828_ == 0)
{
v___x_3757_ = v___x_3754_;
v_isShared_3758_ = v_isSharedCheck_3828_;
goto v_resetjp_3756_;
}
else
{
lean_inc(v_a_3755_);
lean_dec(v___x_3754_);
v___x_3757_ = lean_box(0);
v_isShared_3758_ = v_isSharedCheck_3828_;
goto v_resetjp_3756_;
}
v_resetjp_3756_:
{
uint8_t v___x_3759_; 
v___x_3759_ = lean_unbox(v_a_3755_);
lean_dec(v_a_3755_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; lean_object* v___x_3762_; 
lean_dec(v_u_3740_);
v___x_3760_ = lean_box(0);
if (v_isShared_3758_ == 0)
{
lean_ctor_set(v___x_3757_, 0, v___x_3760_);
v___x_3762_ = v___x_3757_;
goto v_reusejp_3761_;
}
else
{
lean_object* v_reuseFailAlloc_3763_; 
v_reuseFailAlloc_3763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3763_, 0, v___x_3760_);
v___x_3762_ = v_reuseFailAlloc_3763_;
goto v_reusejp_3761_;
}
v_reusejp_3761_:
{
return v___x_3762_;
}
}
else
{
lean_object* v___x_3764_; 
lean_del_object(v___x_3757_);
v___x_3764_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_u_3740_, v_z_3741_, v_a_3742_, v_a_3743_, v_a_3751_);
if (lean_obj_tag(v___x_3764_) == 0)
{
lean_object* v_a_3765_; lean_object* v___x_3767_; uint8_t v_isShared_3768_; uint8_t v_isSharedCheck_3819_; 
v_a_3765_ = lean_ctor_get(v___x_3764_, 0);
v_isSharedCheck_3819_ = !lean_is_exclusive(v___x_3764_);
if (v_isSharedCheck_3819_ == 0)
{
v___x_3767_ = v___x_3764_;
v_isShared_3768_ = v_isSharedCheck_3819_;
goto v_resetjp_3766_;
}
else
{
lean_inc(v_a_3765_);
lean_dec(v___x_3764_);
v___x_3767_ = lean_box(0);
v_isShared_3768_ = v_isSharedCheck_3819_;
goto v_resetjp_3766_;
}
v_resetjp_3766_:
{
if (lean_obj_tag(v_a_3765_) == 1)
{
lean_object* v_val_3769_; lean_object* v___x_3770_; 
lean_del_object(v___x_3767_);
v_val_3769_ = lean_ctor_get(v_a_3765_, 0);
lean_inc(v_val_3769_);
lean_dec_ref_known(v_a_3765_, 1);
v___x_3770_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_z_3741_, v_u_3740_, v_a_3742_, v_a_3743_, v_a_3751_);
if (lean_obj_tag(v___x_3770_) == 0)
{
lean_object* v_a_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3806_; 
v_a_3771_ = lean_ctor_get(v___x_3770_, 0);
v_isSharedCheck_3806_ = !lean_is_exclusive(v___x_3770_);
if (v_isSharedCheck_3806_ == 0)
{
v___x_3773_ = v___x_3770_;
v_isShared_3774_ = v_isSharedCheck_3806_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_a_3771_);
lean_dec(v___x_3770_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3806_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
if (lean_obj_tag(v_a_3771_) == 1)
{
lean_object* v_val_3775_; lean_object* v___x_3776_; uint8_t v___x_3777_; 
v_val_3775_ = lean_ctor_get(v_a_3771_, 0);
lean_inc(v_val_3775_);
lean_dec_ref_known(v_a_3771_, 1);
v___x_3776_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_3769_, v_val_3775_);
v___x_3777_ = l_Lean_Meta_Grind_Order_Weight_isZero(v___x_3776_);
lean_dec_ref(v___x_3776_);
if (v___x_3777_ == 0)
{
lean_object* v___x_3778_; lean_object* v___x_3780_; 
lean_dec(v_val_3769_);
lean_dec(v_u_3740_);
v___x_3778_ = lean_box(0);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 0, v___x_3778_);
v___x_3780_ = v___x_3773_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v___x_3778_);
v___x_3780_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
return v___x_3780_;
}
}
else
{
lean_object* v___x_3782_; 
lean_del_object(v___x_3773_);
v___x_3782_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_3742_, v_a_3743_, v_a_3751_);
if (lean_obj_tag(v___x_3782_) == 0)
{
lean_object* v_a_3783_; lean_object* v_fixed_3784_; lean_object* v_k_3785_; lean_object* v___y_3787_; lean_object* v___x_3791_; 
v_a_3783_ = lean_ctor_get(v___x_3782_, 0);
lean_inc(v_a_3783_);
lean_dec_ref_known(v___x_3782_, 1);
v_fixed_3784_ = lean_ctor_get(v_a_3783_, 7);
lean_inc_ref(v_fixed_3784_);
lean_dec(v_a_3783_);
v_k_3785_ = lean_ctor_get(v_val_3769_, 0);
lean_inc(v_k_3785_);
lean_dec(v_val_3769_);
v___x_3791_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_fixed_3784_, v_k_3785_);
lean_dec_ref(v_fixed_3784_);
if (lean_obj_tag(v___x_3791_) == 0)
{
lean_object* v___x_3792_; 
v___x_3792_ = lean_box(0);
v___y_3787_ = v___x_3792_;
goto v___jp_3786_;
}
else
{
lean_object* v_val_3793_; 
v_val_3793_ = lean_ctor_get(v___x_3791_, 0);
lean_inc(v_val_3793_);
lean_dec_ref_known(v___x_3791_, 1);
v___y_3787_ = v_val_3793_;
goto v___jp_3786_;
}
v___jp_3786_:
{
lean_object* v___f_3788_; lean_object* v___x_3789_; 
lean_inc(v___y_3787_);
lean_inc(v_u_3740_);
v___f_3788_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___lam__0), 4, 3);
lean_closure_set(v___f_3788_, 0, v_u_3740_);
lean_closure_set(v___f_3788_, 1, v___y_3787_);
lean_closure_set(v___f_3788_, 2, v_k_3785_);
v___x_3789_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__1(v_u_3740_, v___y_3787_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_, v_a_3746_, v_a_3747_, v_a_3748_, v_a_3749_, v_a_3750_, v_a_3751_, v_a_3752_);
if (lean_obj_tag(v___x_3789_) == 0)
{
lean_object* v___x_3790_; 
lean_dec_ref_known(v___x_3789_, 1);
v___x_3790_ = l_Lean_Meta_Grind_Order_modifyStruct___redArg(v___f_3788_, v_a_3742_, v_a_3743_);
return v___x_3790_;
}
else
{
lean_dec_ref(v___f_3788_);
return v___x_3789_;
}
}
}
else
{
lean_object* v_a_3794_; lean_object* v___x_3796_; uint8_t v_isShared_3797_; uint8_t v_isSharedCheck_3801_; 
lean_dec(v_val_3769_);
lean_dec(v_u_3740_);
v_a_3794_ = lean_ctor_get(v___x_3782_, 0);
v_isSharedCheck_3801_ = !lean_is_exclusive(v___x_3782_);
if (v_isSharedCheck_3801_ == 0)
{
v___x_3796_ = v___x_3782_;
v_isShared_3797_ = v_isSharedCheck_3801_;
goto v_resetjp_3795_;
}
else
{
lean_inc(v_a_3794_);
lean_dec(v___x_3782_);
v___x_3796_ = lean_box(0);
v_isShared_3797_ = v_isSharedCheck_3801_;
goto v_resetjp_3795_;
}
v_resetjp_3795_:
{
lean_object* v___x_3799_; 
if (v_isShared_3797_ == 0)
{
v___x_3799_ = v___x_3796_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v_a_3794_);
v___x_3799_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
return v___x_3799_;
}
}
}
}
}
else
{
lean_object* v___x_3802_; lean_object* v___x_3804_; 
lean_dec(v_a_3771_);
lean_dec(v_val_3769_);
lean_dec(v_u_3740_);
v___x_3802_ = lean_box(0);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 0, v___x_3802_);
v___x_3804_ = v___x_3773_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v___x_3802_);
v___x_3804_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
return v___x_3804_;
}
}
}
}
else
{
lean_object* v_a_3807_; lean_object* v___x_3809_; uint8_t v_isShared_3810_; uint8_t v_isSharedCheck_3814_; 
lean_dec(v_val_3769_);
lean_dec(v_u_3740_);
v_a_3807_ = lean_ctor_get(v___x_3770_, 0);
v_isSharedCheck_3814_ = !lean_is_exclusive(v___x_3770_);
if (v_isSharedCheck_3814_ == 0)
{
v___x_3809_ = v___x_3770_;
v_isShared_3810_ = v_isSharedCheck_3814_;
goto v_resetjp_3808_;
}
else
{
lean_inc(v_a_3807_);
lean_dec(v___x_3770_);
v___x_3809_ = lean_box(0);
v_isShared_3810_ = v_isSharedCheck_3814_;
goto v_resetjp_3808_;
}
v_resetjp_3808_:
{
lean_object* v___x_3812_; 
if (v_isShared_3810_ == 0)
{
v___x_3812_ = v___x_3809_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v_a_3807_);
v___x_3812_ = v_reuseFailAlloc_3813_;
goto v_reusejp_3811_;
}
v_reusejp_3811_:
{
return v___x_3812_;
}
}
}
}
else
{
lean_object* v___x_3815_; lean_object* v___x_3817_; 
lean_dec(v_a_3765_);
lean_dec(v_u_3740_);
v___x_3815_ = lean_box(0);
if (v_isShared_3768_ == 0)
{
lean_ctor_set(v___x_3767_, 0, v___x_3815_);
v___x_3817_ = v___x_3767_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3818_; 
v_reuseFailAlloc_3818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3818_, 0, v___x_3815_);
v___x_3817_ = v_reuseFailAlloc_3818_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
return v___x_3817_;
}
}
}
}
else
{
lean_object* v_a_3820_; lean_object* v___x_3822_; uint8_t v_isShared_3823_; uint8_t v_isSharedCheck_3827_; 
lean_dec(v_u_3740_);
v_a_3820_ = lean_ctor_get(v___x_3764_, 0);
v_isSharedCheck_3827_ = !lean_is_exclusive(v___x_3764_);
if (v_isSharedCheck_3827_ == 0)
{
v___x_3822_ = v___x_3764_;
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
else
{
lean_inc(v_a_3820_);
lean_dec(v___x_3764_);
v___x_3822_ = lean_box(0);
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
v_resetjp_3821_:
{
lean_object* v___x_3825_; 
if (v_isShared_3823_ == 0)
{
v___x_3825_ = v___x_3822_;
goto v_reusejp_3824_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v_a_3820_);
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
}
}
else
{
lean_object* v_a_3829_; lean_object* v___x_3831_; uint8_t v_isShared_3832_; uint8_t v_isSharedCheck_3836_; 
lean_dec(v_u_3740_);
v_a_3829_ = lean_ctor_get(v___x_3754_, 0);
v_isSharedCheck_3836_ = !lean_is_exclusive(v___x_3754_);
if (v_isSharedCheck_3836_ == 0)
{
v___x_3831_ = v___x_3754_;
v_isShared_3832_ = v_isSharedCheck_3836_;
goto v_resetjp_3830_;
}
else
{
lean_inc(v_a_3829_);
lean_dec(v___x_3754_);
v___x_3831_ = lean_box(0);
v_isShared_3832_ = v_isSharedCheck_3836_;
goto v_resetjp_3830_;
}
v_resetjp_3830_:
{
lean_object* v___x_3834_; 
if (v_isShared_3832_ == 0)
{
v___x_3834_ = v___x_3831_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v_a_3829_);
v___x_3834_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
return v___x_3834_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed___boxed(lean_object* v_u_3837_, lean_object* v_z_3838_, lean_object* v_a_3839_, lean_object* v_a_3840_, lean_object* v_a_3841_, lean_object* v_a_3842_, lean_object* v_a_3843_, lean_object* v_a_3844_, lean_object* v_a_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_){
_start:
{
lean_object* v_res_3851_; 
v_res_3851_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_3837_, v_z_3838_, v_a_3839_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_, v_a_3844_, v_a_3845_, v_a_3846_, v_a_3847_, v_a_3848_, v_a_3849_);
lean_dec(v_a_3849_);
lean_dec_ref(v_a_3848_);
lean_dec(v_a_3847_);
lean_dec_ref(v_a_3846_);
lean_dec(v_a_3845_);
lean_dec_ref(v_a_3844_);
lean_dec(v_a_3843_);
lean_dec_ref(v_a_3842_);
lean_dec(v_a_3841_);
lean_dec(v_a_3840_);
lean_dec(v_a_3839_);
lean_dec(v_z_3838_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0(lean_object* v_00_u03b2_3852_, lean_object* v_x_3853_, lean_object* v_x_3854_, lean_object* v_x_3855_){
_start:
{
lean_object* v___x_3856_; 
v___x_3856_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0___redArg(v_x_3853_, v_x_3854_, v_x_3855_);
return v___x_3856_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(lean_object* v_00_u03b2_3857_, lean_object* v_x_3858_, lean_object* v_x_3859_){
_start:
{
lean_object* v___x_3860_; 
v___x_3860_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___redArg(v_x_3858_, v_x_3859_);
return v___x_3860_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2___boxed(lean_object* v_00_u03b2_3861_, lean_object* v_x_3862_, lean_object* v_x_3863_){
_start:
{
lean_object* v_res_3864_; 
v_res_3864_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2(v_00_u03b2_3861_, v_x_3862_, v_x_3863_);
lean_dec(v_x_3863_);
lean_dec_ref(v_x_3862_);
return v_res_3864_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(lean_object* v_00_u03b2_3865_, lean_object* v_x_3866_, size_t v_x_3867_, size_t v_x_3868_, lean_object* v_x_3869_, lean_object* v_x_3870_){
_start:
{
lean_object* v___x_3871_; 
v___x_3871_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___redArg(v_x_3866_, v_x_3867_, v_x_3868_, v_x_3869_, v_x_3870_);
return v___x_3871_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3872_, lean_object* v_x_3873_, lean_object* v_x_3874_, lean_object* v_x_3875_, lean_object* v_x_3876_, lean_object* v_x_3877_){
_start:
{
size_t v_x_13927__boxed_3878_; size_t v_x_13928__boxed_3879_; lean_object* v_res_3880_; 
v_x_13927__boxed_3878_ = lean_unbox_usize(v_x_3874_);
lean_dec(v_x_3874_);
v_x_13928__boxed_3879_ = lean_unbox_usize(v_x_3875_);
lean_dec(v_x_3875_);
v_res_3880_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0(v_00_u03b2_3872_, v_x_3873_, v_x_13927__boxed_3878_, v_x_13928__boxed_3879_, v_x_3876_, v_x_3877_);
return v_res_3880_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(lean_object* v_00_u03b2_3881_, lean_object* v_x_3882_, size_t v_x_3883_, lean_object* v_x_3884_){
_start:
{
lean_object* v___x_3885_; 
v___x_3885_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___redArg(v_x_3882_, v_x_3883_, v_x_3884_);
return v___x_3885_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3___boxed(lean_object* v_00_u03b2_3886_, lean_object* v_x_3887_, lean_object* v_x_3888_, lean_object* v_x_3889_){
_start:
{
size_t v_x_13944__boxed_3890_; lean_object* v_res_3891_; 
v_x_13944__boxed_3890_ = lean_unbox_usize(v_x_3888_);
lean_dec(v_x_3888_);
v_res_3891_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3(v_00_u03b2_3886_, v_x_3887_, v_x_13944__boxed_3890_, v_x_3889_);
lean_dec(v_x_3889_);
lean_dec_ref(v_x_3887_);
return v_res_3891_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3892_, lean_object* v_n_3893_, lean_object* v_k_3894_, lean_object* v_v_3895_){
_start:
{
lean_object* v___x_3896_; 
v___x_3896_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1___redArg(v_n_3893_, v_k_3894_, v_v_3895_);
return v___x_3896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3897_, size_t v_depth_3898_, lean_object* v_keys_3899_, lean_object* v_vals_3900_, lean_object* v_heq_3901_, lean_object* v_i_3902_, lean_object* v_entries_3903_){
_start:
{
lean_object* v___x_3904_; 
v___x_3904_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg(v_depth_3898_, v_keys_3899_, v_vals_3900_, v_i_3902_, v_entries_3903_);
return v___x_3904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3905_, lean_object* v_depth_3906_, lean_object* v_keys_3907_, lean_object* v_vals_3908_, lean_object* v_heq_3909_, lean_object* v_i_3910_, lean_object* v_entries_3911_){
_start:
{
size_t v_depth_boxed_3912_; lean_object* v_res_3913_; 
v_depth_boxed_3912_ = lean_unbox_usize(v_depth_3906_);
lean_dec(v_depth_3906_);
v_res_3913_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2(v_00_u03b2_3905_, v_depth_boxed_3912_, v_keys_3907_, v_vals_3908_, v_heq_3909_, v_i_3910_, v_entries_3911_);
lean_dec_ref(v_vals_3908_);
lean_dec_ref(v_keys_3907_);
return v_res_3913_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_3914_, lean_object* v_keys_3915_, lean_object* v_vals_3916_, lean_object* v_heq_3917_, lean_object* v_i_3918_, lean_object* v_k_3919_){
_start:
{
lean_object* v___x_3920_; 
v___x_3920_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___redArg(v_keys_3915_, v_vals_3916_, v_i_3918_, v_k_3919_);
return v___x_3920_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3921_, lean_object* v_keys_3922_, lean_object* v_vals_3923_, lean_object* v_heq_3924_, lean_object* v_i_3925_, lean_object* v_k_3926_){
_start:
{
lean_object* v_res_3927_; 
v_res_3927_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__2_spec__3_spec__6(v_00_u03b2_3921_, v_keys_3922_, v_vals_3923_, v_heq_3924_, v_i_3925_, v_k_3926_);
lean_dec(v_k_3926_);
lean_dec_ref(v_vals_3923_);
lean_dec_ref(v_keys_3922_);
return v_res_3927_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3928_, lean_object* v_x_3929_, lean_object* v_x_3930_, lean_object* v_x_3931_, lean_object* v_x_3932_){
_start:
{
lean_object* v___x_3933_; 
v___x_3933_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__1_spec__4___redArg(v_x_3929_, v_x_3930_, v_x_3931_, v_x_3932_);
return v___x_3933_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(lean_object* v_val_3934_, lean_object* v_k_3935_, lean_object* v_u_3936_, lean_object* v_as_x27_3937_, lean_object* v_b_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_){
_start:
{
if (lean_obj_tag(v_as_x27_3937_) == 0)
{
lean_object* v___x_3951_; 
lean_dec(v_u_3936_);
v___x_3951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3951_, 0, v_b_3938_);
return v___x_3951_;
}
else
{
lean_object* v_head_3952_; lean_object* v_tail_3953_; lean_object* v___x_3954_; uint8_t v___x_3955_; 
v_head_3952_ = lean_ctor_get(v_as_x27_3937_, 0);
v_tail_3953_ = lean_ctor_get(v_as_x27_3937_, 1);
v___x_3954_ = lean_box(0);
v___x_3955_ = lean_nat_dec_eq(v_head_3952_, v_val_3934_);
if (v___x_3955_ == 0)
{
lean_object* v___x_3956_; 
v___x_3956_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_val_3934_, v_head_3952_, v___y_3939_, v___y_3940_, v___y_3948_);
if (lean_obj_tag(v___x_3956_) == 0)
{
lean_object* v_a_3957_; 
v_a_3957_ = lean_ctor_get(v___x_3956_, 0);
lean_inc(v_a_3957_);
lean_dec_ref_known(v___x_3956_, 1);
if (lean_obj_tag(v_a_3957_) == 1)
{
lean_object* v_val_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; 
v_val_3958_ = lean_ctor_get(v_a_3957_, 0);
lean_inc(v_val_3958_);
lean_dec_ref_known(v_a_3957_, 1);
v___x_3959_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_3935_, v_val_3958_);
lean_inc(v_head_3952_);
lean_inc(v_u_3936_);
v___x_3960_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_3936_, v_head_3952_, v___x_3959_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_);
lean_dec_ref(v___x_3959_);
if (lean_obj_tag(v___x_3960_) == 0)
{
lean_dec_ref_known(v___x_3960_, 1);
v_as_x27_3937_ = v_tail_3953_;
v_b_3938_ = v___x_3954_;
goto _start;
}
else
{
lean_dec(v_u_3936_);
return v___x_3960_;
}
}
else
{
lean_dec(v_a_3957_);
v_as_x27_3937_ = v_tail_3953_;
v_b_3938_ = v___x_3954_;
goto _start;
}
}
else
{
lean_object* v_a_3963_; lean_object* v___x_3965_; uint8_t v_isShared_3966_; uint8_t v_isSharedCheck_3970_; 
lean_dec(v_u_3936_);
v_a_3963_ = lean_ctor_get(v___x_3956_, 0);
v_isSharedCheck_3970_ = !lean_is_exclusive(v___x_3956_);
if (v_isSharedCheck_3970_ == 0)
{
v___x_3965_ = v___x_3956_;
v_isShared_3966_ = v_isSharedCheck_3970_;
goto v_resetjp_3964_;
}
else
{
lean_inc(v_a_3963_);
lean_dec(v___x_3956_);
v___x_3965_ = lean_box(0);
v_isShared_3966_ = v_isSharedCheck_3970_;
goto v_resetjp_3964_;
}
v_resetjp_3964_:
{
lean_object* v___x_3968_; 
if (v_isShared_3966_ == 0)
{
v___x_3968_ = v___x_3965_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v_a_3963_);
v___x_3968_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
return v___x_3968_;
}
}
}
}
else
{
v_as_x27_3937_ = v_tail_3953_;
v_b_3938_ = v___x_3954_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_val_3972_ = _args[0];
lean_object* v_k_3973_ = _args[1];
lean_object* v_u_3974_ = _args[2];
lean_object* v_as_x27_3975_ = _args[3];
lean_object* v_b_3976_ = _args[4];
lean_object* v___y_3977_ = _args[5];
lean_object* v___y_3978_ = _args[6];
lean_object* v___y_3979_ = _args[7];
lean_object* v___y_3980_ = _args[8];
lean_object* v___y_3981_ = _args[9];
lean_object* v___y_3982_ = _args[10];
lean_object* v___y_3983_ = _args[11];
lean_object* v___y_3984_ = _args[12];
lean_object* v___y_3985_ = _args[13];
lean_object* v___y_3986_ = _args[14];
lean_object* v___y_3987_ = _args[15];
lean_object* v___y_3988_ = _args[16];
_start:
{
lean_object* v_res_3989_; 
v_res_3989_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_3972_, v_k_3973_, v_u_3974_, v_as_x27_3975_, v_b_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_, v___y_3985_, v___y_3986_, v___y_3987_);
lean_dec(v___y_3987_);
lean_dec_ref(v___y_3986_);
lean_dec(v___y_3985_);
lean_dec_ref(v___y_3984_);
lean_dec(v___y_3983_);
lean_dec_ref(v___y_3982_);
lean_dec(v___y_3981_);
lean_dec_ref(v___y_3980_);
lean_dec(v___y_3979_);
lean_dec(v___y_3978_);
lean_dec(v___y_3977_);
lean_dec(v_as_x27_3975_);
lean_dec_ref(v_k_3973_);
lean_dec(v_val_3972_);
return v_res_3989_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(lean_object* v_val_3990_, lean_object* v_k_3991_, lean_object* v_v_3992_, lean_object* v_as_x27_3993_, lean_object* v_b_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_){
_start:
{
if (lean_obj_tag(v_as_x27_3993_) == 0)
{
lean_object* v___x_4007_; 
lean_dec(v_v_3992_);
lean_dec_ref(v_k_3991_);
v___x_4007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4007_, 0, v_b_3994_);
return v___x_4007_;
}
else
{
lean_object* v_head_4008_; lean_object* v_tail_4009_; lean_object* v___x_4010_; uint8_t v___x_4011_; 
v_head_4008_ = lean_ctor_get(v_as_x27_3993_, 0);
v_tail_4009_ = lean_ctor_get(v_as_x27_3993_, 1);
v___x_4010_ = lean_box(0);
v___x_4011_ = lean_nat_dec_eq(v_head_4008_, v_val_3990_);
if (v___x_4011_ == 0)
{
lean_object* v___x_4012_; 
v___x_4012_ = l_Lean_Meta_Grind_Order_getTableDist_x3f___redArg(v_head_4008_, v_val_3990_, v___y_3995_, v___y_3996_, v___y_4004_);
if (lean_obj_tag(v___x_4012_) == 0)
{
lean_object* v_a_4013_; 
v_a_4013_ = lean_ctor_get(v___x_4012_, 0);
lean_inc(v_a_4013_);
lean_dec_ref_known(v___x_4012_, 1);
if (lean_obj_tag(v_a_4013_) == 1)
{
lean_object* v_val_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; 
v_val_4014_ = lean_ctor_get(v_a_4013_, 0);
lean_inc(v_val_4014_);
lean_dec_ref_known(v_a_4013_, 1);
lean_inc_ref(v_k_3991_);
v___x_4015_ = l_Lean_Meta_Grind_Order_Weight_add(v_val_4014_, v_k_3991_);
lean_dec(v_val_4014_);
lean_inc(v_v_3992_);
lean_inc(v_head_4008_);
v___x_4016_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_head_4008_, v_v_3992_, v___x_4015_, v___y_3995_, v___y_3996_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_, v___y_4005_);
lean_dec_ref(v___x_4015_);
if (lean_obj_tag(v___x_4016_) == 0)
{
lean_dec_ref_known(v___x_4016_, 1);
v_as_x27_3993_ = v_tail_4009_;
v_b_3994_ = v___x_4010_;
goto _start;
}
else
{
lean_dec(v_v_3992_);
lean_dec_ref(v_k_3991_);
return v___x_4016_;
}
}
else
{
lean_dec(v_a_4013_);
v_as_x27_3993_ = v_tail_4009_;
v_b_3994_ = v___x_4010_;
goto _start;
}
}
else
{
lean_object* v_a_4019_; lean_object* v___x_4021_; uint8_t v_isShared_4022_; uint8_t v_isSharedCheck_4026_; 
lean_dec(v_v_3992_);
lean_dec_ref(v_k_3991_);
v_a_4019_ = lean_ctor_get(v___x_4012_, 0);
v_isSharedCheck_4026_ = !lean_is_exclusive(v___x_4012_);
if (v_isSharedCheck_4026_ == 0)
{
v___x_4021_ = v___x_4012_;
v_isShared_4022_ = v_isSharedCheck_4026_;
goto v_resetjp_4020_;
}
else
{
lean_inc(v_a_4019_);
lean_dec(v___x_4012_);
v___x_4021_ = lean_box(0);
v_isShared_4022_ = v_isSharedCheck_4026_;
goto v_resetjp_4020_;
}
v_resetjp_4020_:
{
lean_object* v___x_4024_; 
if (v_isShared_4022_ == 0)
{
v___x_4024_ = v___x_4021_;
goto v_reusejp_4023_;
}
else
{
lean_object* v_reuseFailAlloc_4025_; 
v_reuseFailAlloc_4025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4025_, 0, v_a_4019_);
v___x_4024_ = v_reuseFailAlloc_4025_;
goto v_reusejp_4023_;
}
v_reusejp_4023_:
{
return v___x_4024_;
}
}
}
}
else
{
v_as_x27_3993_ = v_tail_4009_;
v_b_3994_ = v___x_4010_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_val_4028_ = _args[0];
lean_object* v_k_4029_ = _args[1];
lean_object* v_v_4030_ = _args[2];
lean_object* v_as_x27_4031_ = _args[3];
lean_object* v_b_4032_ = _args[4];
lean_object* v___y_4033_ = _args[5];
lean_object* v___y_4034_ = _args[6];
lean_object* v___y_4035_ = _args[7];
lean_object* v___y_4036_ = _args[8];
lean_object* v___y_4037_ = _args[9];
lean_object* v___y_4038_ = _args[10];
lean_object* v___y_4039_ = _args[11];
lean_object* v___y_4040_ = _args[12];
lean_object* v___y_4041_ = _args[13];
lean_object* v___y_4042_ = _args[14];
lean_object* v___y_4043_ = _args[15];
lean_object* v___y_4044_ = _args[16];
_start:
{
lean_object* v_res_4045_; 
v_res_4045_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4028_, v_k_4029_, v_v_4030_, v_as_x27_4031_, v_b_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
lean_dec(v___y_4043_);
lean_dec_ref(v___y_4042_);
lean_dec(v___y_4041_);
lean_dec_ref(v___y_4040_);
lean_dec(v___y_4039_);
lean_dec_ref(v___y_4038_);
lean_dec(v___y_4037_);
lean_dec_ref(v___y_4036_);
lean_dec(v___y_4035_);
lean_dec(v___y_4034_);
lean_dec(v___y_4033_);
lean_dec(v_as_x27_4031_);
lean_dec(v_val_4028_);
return v_res_4045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(lean_object* v_u_4046_, lean_object* v_v_4047_, lean_object* v_k_4048_, lean_object* v_a_4049_, lean_object* v_a_4050_, lean_object* v_a_4051_, lean_object* v_a_4052_, lean_object* v_a_4053_, lean_object* v_a_4054_, lean_object* v_a_4055_, lean_object* v_a_4056_, lean_object* v_a_4057_, lean_object* v_a_4058_, lean_object* v_a_4059_){
_start:
{
lean_object* v___x_4061_; lean_object* v___x_4062_; 
v___x_4061_ = lean_box(0);
v___x_4062_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4049_, v_a_4050_, v_a_4058_);
if (lean_obj_tag(v___x_4062_) == 0)
{
lean_object* v_a_4063_; lean_object* v___x_4065_; uint8_t v_isShared_4066_; uint8_t v_isSharedCheck_4103_; 
v_a_4063_ = lean_ctor_get(v___x_4062_, 0);
v_isSharedCheck_4103_ = !lean_is_exclusive(v___x_4062_);
if (v_isSharedCheck_4103_ == 0)
{
v___x_4065_ = v___x_4062_;
v_isShared_4066_ = v_isSharedCheck_4103_;
goto v_resetjp_4064_;
}
else
{
lean_inc(v_a_4063_);
lean_dec(v___x_4062_);
v___x_4065_ = lean_box(0);
v_isShared_4066_ = v_isSharedCheck_4103_;
goto v_resetjp_4064_;
}
v_resetjp_4064_:
{
lean_object* v_zero_x3f_4067_; 
v_zero_x3f_4067_ = lean_ctor_get(v_a_4063_, 6);
lean_inc(v_zero_x3f_4067_);
if (lean_obj_tag(v_zero_x3f_4067_) == 1)
{
lean_object* v_cnstrPeers_4068_; lean_object* v_val_4069_; lean_object* v___y_4071_; lean_object* v___y_4076_; uint8_t v___x_4080_; 
v_cnstrPeers_4068_ = lean_ctor_get(v_a_4063_, 5);
lean_inc_ref(v_cnstrPeers_4068_);
lean_dec(v_a_4063_);
v_val_4069_ = lean_ctor_get(v_zero_x3f_4067_, 0);
lean_inc(v_val_4069_);
lean_dec_ref_known(v_zero_x3f_4067_, 1);
v___x_4080_ = lean_nat_dec_eq(v_u_4046_, v_v_4047_);
if (v___x_4080_ == 0)
{
uint8_t v___x_4081_; 
v___x_4081_ = lean_nat_dec_eq(v_v_4047_, v_val_4069_);
if (v___x_4081_ == 0)
{
uint8_t v___x_4082_; 
v___x_4082_ = lean_nat_dec_eq(v_u_4046_, v_val_4069_);
lean_dec(v_u_4046_);
if (v___x_4082_ == 0)
{
lean_object* v___x_4083_; lean_object* v___x_4085_; 
lean_dec(v_val_4069_);
lean_dec_ref(v_cnstrPeers_4068_);
lean_dec_ref(v_k_4048_);
lean_dec(v_v_4047_);
v___x_4083_ = lean_box(0);
if (v_isShared_4066_ == 0)
{
lean_ctor_set(v___x_4065_, 0, v___x_4083_);
v___x_4085_ = v___x_4065_;
goto v_reusejp_4084_;
}
else
{
lean_object* v_reuseFailAlloc_4086_; 
v_reuseFailAlloc_4086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4086_, 0, v___x_4083_);
v___x_4085_ = v_reuseFailAlloc_4086_;
goto v_reusejp_4084_;
}
v_reusejp_4084_:
{
return v___x_4085_;
}
}
else
{
lean_object* v_size_4087_; uint8_t v___x_4088_; 
lean_del_object(v___x_4065_);
v_size_4087_ = lean_ctor_get(v_cnstrPeers_4068_, 2);
v___x_4088_ = lean_nat_dec_lt(v_v_4047_, v_size_4087_);
if (v___x_4088_ == 0)
{
lean_object* v___x_4089_; 
lean_dec_ref(v_cnstrPeers_4068_);
v___x_4089_ = l_outOfBounds___redArg(v___x_4061_);
v___y_4076_ = v___x_4089_;
goto v___jp_4075_;
}
else
{
lean_object* v___x_4090_; 
v___x_4090_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4061_, v_cnstrPeers_4068_, v_v_4047_);
lean_dec_ref(v_cnstrPeers_4068_);
v___y_4076_ = v___x_4090_;
goto v___jp_4075_;
}
}
}
else
{
lean_object* v_size_4091_; uint8_t v___x_4092_; 
lean_del_object(v___x_4065_);
lean_dec(v_v_4047_);
v_size_4091_ = lean_ctor_get(v_cnstrPeers_4068_, 2);
v___x_4092_ = lean_nat_dec_lt(v_u_4046_, v_size_4091_);
if (v___x_4092_ == 0)
{
lean_object* v___x_4093_; 
lean_dec_ref(v_cnstrPeers_4068_);
v___x_4093_ = l_outOfBounds___redArg(v___x_4061_);
v___y_4071_ = v___x_4093_;
goto v___jp_4070_;
}
else
{
lean_object* v___x_4094_; 
v___x_4094_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4061_, v_cnstrPeers_4068_, v_u_4046_);
lean_dec_ref(v_cnstrPeers_4068_);
v___y_4071_ = v___x_4094_;
goto v___jp_4070_;
}
}
}
else
{
lean_object* v___x_4095_; lean_object* v___x_4097_; 
lean_dec(v_val_4069_);
lean_dec_ref(v_cnstrPeers_4068_);
lean_dec_ref(v_k_4048_);
lean_dec(v_v_4047_);
lean_dec(v_u_4046_);
v___x_4095_ = lean_box(0);
if (v_isShared_4066_ == 0)
{
lean_ctor_set(v___x_4065_, 0, v___x_4095_);
v___x_4097_ = v___x_4065_;
goto v_reusejp_4096_;
}
else
{
lean_object* v_reuseFailAlloc_4098_; 
v_reuseFailAlloc_4098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4098_, 0, v___x_4095_);
v___x_4097_ = v_reuseFailAlloc_4098_;
goto v_reusejp_4096_;
}
v_reusejp_4096_:
{
return v___x_4097_;
}
}
v___jp_4070_:
{
lean_object* v___x_4072_; lean_object* v___x_4073_; 
v___x_4072_ = lean_box(0);
lean_inc(v_u_4046_);
v___x_4073_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_4069_, v_k_4048_, v_u_4046_, v___y_4071_, v___x_4072_, v_a_4049_, v_a_4050_, v_a_4051_, v_a_4052_, v_a_4053_, v_a_4054_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_);
lean_dec(v___y_4071_);
lean_dec_ref(v_k_4048_);
if (lean_obj_tag(v___x_4073_) == 0)
{
lean_object* v___x_4074_; 
lean_dec_ref_known(v___x_4073_, 1);
v___x_4074_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_u_4046_, v_val_4069_, v_a_4049_, v_a_4050_, v_a_4051_, v_a_4052_, v_a_4053_, v_a_4054_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_);
lean_dec(v_val_4069_);
return v___x_4074_;
}
else
{
lean_dec(v_val_4069_);
lean_dec(v_u_4046_);
return v___x_4073_;
}
}
v___jp_4075_:
{
lean_object* v___x_4077_; lean_object* v___x_4078_; 
v___x_4077_ = lean_box(0);
lean_inc(v_v_4047_);
v___x_4078_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4069_, v_k_4048_, v_v_4047_, v___y_4076_, v___x_4077_, v_a_4049_, v_a_4050_, v_a_4051_, v_a_4052_, v_a_4053_, v_a_4054_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_);
lean_dec(v___y_4076_);
if (lean_obj_tag(v___x_4078_) == 0)
{
lean_object* v___x_4079_; 
lean_dec_ref_known(v___x_4078_, 1);
v___x_4079_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed(v_v_4047_, v_val_4069_, v_a_4049_, v_a_4050_, v_a_4051_, v_a_4052_, v_a_4053_, v_a_4054_, v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_);
lean_dec(v_val_4069_);
return v___x_4079_;
}
else
{
lean_dec(v_val_4069_);
lean_dec(v_v_4047_);
return v___x_4078_;
}
}
}
else
{
lean_object* v___x_4099_; lean_object* v___x_4101_; 
lean_dec(v_zero_x3f_4067_);
lean_dec(v_a_4063_);
lean_dec_ref(v_k_4048_);
lean_dec(v_v_4047_);
lean_dec(v_u_4046_);
v___x_4099_ = lean_box(0);
if (v_isShared_4066_ == 0)
{
lean_ctor_set(v___x_4065_, 0, v___x_4099_);
v___x_4101_ = v___x_4065_;
goto v_reusejp_4100_;
}
else
{
lean_object* v_reuseFailAlloc_4102_; 
v_reuseFailAlloc_4102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4102_, 0, v___x_4099_);
v___x_4101_ = v_reuseFailAlloc_4102_;
goto v_reusejp_4100_;
}
v_reusejp_4100_:
{
return v___x_4101_;
}
}
}
}
else
{
lean_object* v_a_4104_; lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4111_; 
lean_dec_ref(v_k_4048_);
lean_dec(v_v_4047_);
lean_dec(v_u_4046_);
v_a_4104_ = lean_ctor_get(v___x_4062_, 0);
v_isSharedCheck_4111_ = !lean_is_exclusive(v___x_4062_);
if (v_isSharedCheck_4111_ == 0)
{
v___x_4106_ = v___x_4062_;
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
else
{
lean_inc(v_a_4104_);
lean_dec(v___x_4062_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___x_4109_; 
if (v_isShared_4107_ == 0)
{
v___x_4109_ = v___x_4106_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v_a_4104_);
v___x_4109_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
return v___x_4109_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero___boxed(lean_object* v_u_4112_, lean_object* v_v_4113_, lean_object* v_k_4114_, lean_object* v_a_4115_, lean_object* v_a_4116_, lean_object* v_a_4117_, lean_object* v_a_4118_, lean_object* v_a_4119_, lean_object* v_a_4120_, lean_object* v_a_4121_, lean_object* v_a_4122_, lean_object* v_a_4123_, lean_object* v_a_4124_, lean_object* v_a_4125_, lean_object* v_a_4126_){
_start:
{
lean_object* v_res_4127_; 
v_res_4127_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_4112_, v_v_4113_, v_k_4114_, v_a_4115_, v_a_4116_, v_a_4117_, v_a_4118_, v_a_4119_, v_a_4120_, v_a_4121_, v_a_4122_, v_a_4123_, v_a_4124_, v_a_4125_);
lean_dec(v_a_4125_);
lean_dec_ref(v_a_4124_);
lean_dec(v_a_4123_);
lean_dec_ref(v_a_4122_);
lean_dec(v_a_4121_);
lean_dec_ref(v_a_4120_);
lean_dec(v_a_4119_);
lean_dec_ref(v_a_4118_);
lean_dec(v_a_4117_);
lean_dec(v_a_4116_);
lean_dec(v_a_4115_);
return v_res_4127_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(lean_object* v_val_4128_, lean_object* v_k_4129_, lean_object* v_u_4130_, lean_object* v_as_4131_, lean_object* v_as_x27_4132_, lean_object* v_b_4133_, lean_object* v_a_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_){
_start:
{
lean_object* v___x_4147_; 
v___x_4147_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___redArg(v_val_4128_, v_k_4129_, v_u_4130_, v_as_x27_4132_, v_b_4133_, v___y_4135_, v___y_4136_, v___y_4137_, v___y_4138_, v___y_4139_, v___y_4140_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0___boxed(lean_object** _args){
lean_object* v_val_4148_ = _args[0];
lean_object* v_k_4149_ = _args[1];
lean_object* v_u_4150_ = _args[2];
lean_object* v_as_4151_ = _args[3];
lean_object* v_as_x27_4152_ = _args[4];
lean_object* v_b_4153_ = _args[5];
lean_object* v_a_4154_ = _args[6];
lean_object* v___y_4155_ = _args[7];
lean_object* v___y_4156_ = _args[8];
lean_object* v___y_4157_ = _args[9];
lean_object* v___y_4158_ = _args[10];
lean_object* v___y_4159_ = _args[11];
lean_object* v___y_4160_ = _args[12];
lean_object* v___y_4161_ = _args[13];
lean_object* v___y_4162_ = _args[14];
lean_object* v___y_4163_ = _args[15];
lean_object* v___y_4164_ = _args[16];
lean_object* v___y_4165_ = _args[17];
lean_object* v___y_4166_ = _args[18];
_start:
{
lean_object* v_res_4167_; 
v_res_4167_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__0(v_val_4148_, v_k_4149_, v_u_4150_, v_as_4151_, v_as_x27_4152_, v_b_4153_, v_a_4154_, v___y_4155_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_);
lean_dec(v___y_4165_);
lean_dec_ref(v___y_4164_);
lean_dec(v___y_4163_);
lean_dec_ref(v___y_4162_);
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec(v___y_4157_);
lean_dec(v___y_4156_);
lean_dec(v___y_4155_);
lean_dec(v_as_x27_4152_);
lean_dec(v_as_4151_);
lean_dec_ref(v_k_4149_);
lean_dec(v_val_4148_);
return v_res_4167_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(lean_object* v_val_4168_, lean_object* v_k_4169_, lean_object* v_v_4170_, lean_object* v_as_4171_, lean_object* v_as_x27_4172_, lean_object* v_b_4173_, lean_object* v_a_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_){
_start:
{
lean_object* v___x_4187_; 
v___x_4187_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___redArg(v_val_4168_, v_k_4169_, v_v_4170_, v_as_x27_4172_, v_b_4173_, v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_);
return v___x_4187_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1___boxed(lean_object** _args){
lean_object* v_val_4188_ = _args[0];
lean_object* v_k_4189_ = _args[1];
lean_object* v_v_4190_ = _args[2];
lean_object* v_as_4191_ = _args[3];
lean_object* v_as_x27_4192_ = _args[4];
lean_object* v_b_4193_ = _args[5];
lean_object* v_a_4194_ = _args[6];
lean_object* v___y_4195_ = _args[7];
lean_object* v___y_4196_ = _args[8];
lean_object* v___y_4197_ = _args[9];
lean_object* v___y_4198_ = _args[10];
lean_object* v___y_4199_ = _args[11];
lean_object* v___y_4200_ = _args[12];
lean_object* v___y_4201_ = _args[13];
lean_object* v___y_4202_ = _args[14];
lean_object* v___y_4203_ = _args[15];
lean_object* v___y_4204_ = _args[16];
lean_object* v___y_4205_ = _args[17];
lean_object* v___y_4206_ = _args[18];
_start:
{
lean_object* v_res_4207_; 
v_res_4207_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero_spec__1(v_val_4188_, v_k_4189_, v_v_4190_, v_as_4191_, v_as_x27_4192_, v_b_4193_, v_a_4194_, v___y_4195_, v___y_4196_, v___y_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_);
lean_dec(v___y_4205_);
lean_dec_ref(v___y_4204_);
lean_dec(v___y_4203_);
lean_dec_ref(v___y_4202_);
lean_dec(v___y_4201_);
lean_dec_ref(v___y_4200_);
lean_dec(v___y_4199_);
lean_dec_ref(v___y_4198_);
lean_dec(v___y_4197_);
lean_dec(v___y_4196_);
lean_dec(v___y_4195_);
lean_dec(v_as_x27_4192_);
lean_dec(v_as_4191_);
lean_dec(v_val_4188_);
return v_res_4207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(lean_object* v_u_4208_, lean_object* v_v_4209_, lean_object* v_k_4210_, lean_object* v_w_4211_, lean_object* v_a_4212_, lean_object* v_a_4213_, lean_object* v_a_4214_, lean_object* v_a_4215_, lean_object* v_a_4216_, lean_object* v_a_4217_, lean_object* v_a_4218_, lean_object* v_a_4219_, lean_object* v_a_4220_, lean_object* v_a_4221_, lean_object* v_a_4222_){
_start:
{
lean_object* v___x_4224_; 
v___x_4224_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_4208_, v_v_4209_, v_k_4210_, v_a_4212_, v_a_4213_, v_a_4221_);
if (lean_obj_tag(v___x_4224_) == 0)
{
lean_object* v_a_4225_; lean_object* v___x_4227_; uint8_t v_isShared_4228_; uint8_t v_isSharedCheck_4248_; 
v_a_4225_ = lean_ctor_get(v___x_4224_, 0);
v_isSharedCheck_4248_ = !lean_is_exclusive(v___x_4224_);
if (v_isSharedCheck_4248_ == 0)
{
v___x_4227_ = v___x_4224_;
v_isShared_4228_ = v_isSharedCheck_4248_;
goto v_resetjp_4226_;
}
else
{
lean_inc(v_a_4225_);
lean_dec(v___x_4224_);
v___x_4227_ = lean_box(0);
v_isShared_4228_ = v_isSharedCheck_4248_;
goto v_resetjp_4226_;
}
v_resetjp_4226_:
{
uint8_t v___x_4229_; 
v___x_4229_ = lean_unbox(v_a_4225_);
lean_dec(v_a_4225_);
if (v___x_4229_ == 0)
{
lean_object* v___x_4230_; lean_object* v___x_4232_; 
lean_dec_ref(v_k_4210_);
lean_dec(v_v_4209_);
lean_dec(v_u_4208_);
v___x_4230_ = lean_box(0);
if (v_isShared_4228_ == 0)
{
lean_ctor_set(v___x_4227_, 0, v___x_4230_);
v___x_4232_ = v___x_4227_;
goto v_reusejp_4231_;
}
else
{
lean_object* v_reuseFailAlloc_4233_; 
v_reuseFailAlloc_4233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4233_, 0, v___x_4230_);
v___x_4232_ = v_reuseFailAlloc_4233_;
goto v_reusejp_4231_;
}
v_reusejp_4231_:
{
return v___x_4232_;
}
}
else
{
lean_object* v___x_4234_; 
lean_del_object(v___x_4227_);
lean_inc_ref(v_k_4210_);
lean_inc(v_v_4209_);
lean_inc(v_u_4208_);
v___x_4234_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_4208_, v_v_4209_, v_k_4210_, v_a_4212_, v_a_4213_);
if (lean_obj_tag(v___x_4234_) == 0)
{
lean_object* v___x_4235_; 
lean_dec_ref_known(v___x_4234_, 1);
v___x_4235_ = l_Lean_Meta_Grind_Order_getProof___redArg(v_w_4211_, v_v_4209_, v_a_4212_, v_a_4213_, v_a_4219_, v_a_4220_, v_a_4221_, v_a_4222_);
if (lean_obj_tag(v___x_4235_) == 0)
{
lean_object* v_a_4236_; lean_object* v___x_4237_; 
v_a_4236_ = lean_ctor_get(v___x_4235_, 0);
lean_inc(v_a_4236_);
lean_dec_ref_known(v___x_4235_, 1);
lean_inc(v_v_4209_);
lean_inc(v_u_4208_);
v___x_4237_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_4208_, v_v_4209_, v_a_4236_, v_a_4212_, v_a_4213_);
if (lean_obj_tag(v___x_4237_) == 0)
{
lean_object* v___x_4238_; 
lean_dec_ref_known(v___x_4237_, 1);
lean_inc(v_v_4209_);
lean_inc(v_u_4208_);
v___x_4238_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_4208_, v_v_4209_, v_k_4210_, v_a_4212_, v_a_4213_, v_a_4214_, v_a_4215_, v_a_4216_, v_a_4217_, v_a_4218_, v_a_4219_, v_a_4220_, v_a_4221_, v_a_4222_);
if (lean_obj_tag(v___x_4238_) == 0)
{
lean_object* v___x_4239_; 
lean_dec_ref_known(v___x_4238_, 1);
v___x_4239_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_4208_, v_v_4209_, v_k_4210_, v_a_4212_, v_a_4213_, v_a_4214_, v_a_4215_, v_a_4216_, v_a_4217_, v_a_4218_, v_a_4219_, v_a_4220_, v_a_4221_, v_a_4222_);
return v___x_4239_;
}
else
{
lean_dec_ref(v_k_4210_);
lean_dec(v_v_4209_);
lean_dec(v_u_4208_);
return v___x_4238_;
}
}
else
{
lean_dec_ref(v_k_4210_);
lean_dec(v_v_4209_);
lean_dec(v_u_4208_);
return v___x_4237_;
}
}
else
{
lean_object* v_a_4240_; lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4247_; 
lean_dec_ref(v_k_4210_);
lean_dec(v_v_4209_);
lean_dec(v_u_4208_);
v_a_4240_ = lean_ctor_get(v___x_4235_, 0);
v_isSharedCheck_4247_ = !lean_is_exclusive(v___x_4235_);
if (v_isSharedCheck_4247_ == 0)
{
v___x_4242_ = v___x_4235_;
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
else
{
lean_inc(v_a_4240_);
lean_dec(v___x_4235_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v___x_4245_; 
if (v_isShared_4243_ == 0)
{
v___x_4245_ = v___x_4242_;
goto v_reusejp_4244_;
}
else
{
lean_object* v_reuseFailAlloc_4246_; 
v_reuseFailAlloc_4246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4246_, 0, v_a_4240_);
v___x_4245_ = v_reuseFailAlloc_4246_;
goto v_reusejp_4244_;
}
v_reusejp_4244_:
{
return v___x_4245_;
}
}
}
}
else
{
lean_dec_ref(v_k_4210_);
lean_dec(v_v_4209_);
lean_dec(v_u_4208_);
return v___x_4234_;
}
}
}
}
else
{
lean_object* v_a_4249_; lean_object* v___x_4251_; uint8_t v_isShared_4252_; uint8_t v_isSharedCheck_4256_; 
lean_dec_ref(v_k_4210_);
lean_dec(v_v_4209_);
lean_dec(v_u_4208_);
v_a_4249_ = lean_ctor_get(v___x_4224_, 0);
v_isSharedCheck_4256_ = !lean_is_exclusive(v___x_4224_);
if (v_isSharedCheck_4256_ == 0)
{
v___x_4251_ = v___x_4224_;
v_isShared_4252_ = v_isSharedCheck_4256_;
goto v_resetjp_4250_;
}
else
{
lean_inc(v_a_4249_);
lean_dec(v___x_4224_);
v___x_4251_ = lean_box(0);
v_isShared_4252_ = v_isSharedCheck_4256_;
goto v_resetjp_4250_;
}
v_resetjp_4250_:
{
lean_object* v___x_4254_; 
if (v_isShared_4252_ == 0)
{
v___x_4254_ = v___x_4251_;
goto v_reusejp_4253_;
}
else
{
lean_object* v_reuseFailAlloc_4255_; 
v_reuseFailAlloc_4255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4255_, 0, v_a_4249_);
v___x_4254_ = v_reuseFailAlloc_4255_;
goto v_reusejp_4253_;
}
v_reusejp_4253_:
{
return v___x_4254_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter___boxed(lean_object* v_u_4257_, lean_object* v_v_4258_, lean_object* v_k_4259_, lean_object* v_w_4260_, lean_object* v_a_4261_, lean_object* v_a_4262_, lean_object* v_a_4263_, lean_object* v_a_4264_, lean_object* v_a_4265_, lean_object* v_a_4266_, lean_object* v_a_4267_, lean_object* v_a_4268_, lean_object* v_a_4269_, lean_object* v_a_4270_, lean_object* v_a_4271_, lean_object* v_a_4272_){
_start:
{
lean_object* v_res_4273_; 
v_res_4273_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_u_4257_, v_v_4258_, v_k_4259_, v_w_4260_, v_a_4261_, v_a_4262_, v_a_4263_, v_a_4264_, v_a_4265_, v_a_4266_, v_a_4267_, v_a_4268_, v_a_4269_, v_a_4270_, v_a_4271_);
lean_dec(v_a_4271_);
lean_dec_ref(v_a_4270_);
lean_dec(v_a_4269_);
lean_dec_ref(v_a_4268_);
lean_dec(v_a_4267_);
lean_dec_ref(v_a_4266_);
lean_dec(v_a_4265_);
lean_dec_ref(v_a_4264_);
lean_dec(v_a_4263_);
lean_dec(v_a_4262_);
lean_dec(v_a_4261_);
lean_dec(v_w_4260_);
return v_res_4273_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(lean_object* v_x_4274_, lean_object* v_x_4275_){
_start:
{
if (lean_obj_tag(v_x_4274_) == 0)
{
if (lean_obj_tag(v_x_4275_) == 0)
{
uint8_t v___x_4276_; 
v___x_4276_ = 1;
return v___x_4276_;
}
else
{
uint8_t v___x_4277_; 
v___x_4277_ = 0;
return v___x_4277_;
}
}
else
{
if (lean_obj_tag(v_x_4275_) == 0)
{
uint8_t v___x_4278_; 
v___x_4278_ = 0;
return v___x_4278_;
}
else
{
lean_object* v_val_4279_; lean_object* v_val_4280_; uint8_t v___x_4281_; 
v_val_4279_ = lean_ctor_get(v_x_4274_, 0);
v_val_4280_ = lean_ctor_get(v_x_4275_, 0);
v___x_4281_ = lean_nat_dec_eq(v_val_4279_, v_val_4280_);
return v___x_4281_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2___boxed(lean_object* v_x_4282_, lean_object* v_x_4283_){
_start:
{
uint8_t v_res_4284_; lean_object* v_r_4285_; 
v_res_4284_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_x_4282_, v_x_4283_);
lean_dec(v_x_4283_);
lean_dec(v_x_4282_);
v_r_4285_ = lean_box(v_res_4284_);
return v_r_4285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(lean_object* v_k_4286_, lean_object* v_v_4287_, lean_object* v_x_4288_, lean_object* v_____s_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_){
_start:
{
lean_object* v_fst_4302_; lean_object* v_snd_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; 
v_fst_4302_ = lean_ctor_get(v_x_4288_, 0);
v_snd_4303_ = lean_ctor_get(v_x_4288_, 1);
v___x_4304_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_4303_, v_k_4286_);
v___x_4305_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_fst_4302_, v_v_4287_, v___x_4304_, v___y_4290_, v___y_4291_, v___y_4299_);
lean_dec_ref(v___x_4304_);
if (lean_obj_tag(v___x_4305_) == 0)
{
lean_object* v_a_4306_; lean_object* v___x_4308_; uint8_t v_isShared_4309_; uint8_t v_isSharedCheck_4320_; 
v_a_4306_ = lean_ctor_get(v___x_4305_, 0);
v_isSharedCheck_4320_ = !lean_is_exclusive(v___x_4305_);
if (v_isSharedCheck_4320_ == 0)
{
v___x_4308_ = v___x_4305_;
v_isShared_4309_ = v_isSharedCheck_4320_;
goto v_resetjp_4307_;
}
else
{
lean_inc(v_a_4306_);
lean_dec(v___x_4305_);
v___x_4308_ = lean_box(0);
v_isShared_4309_ = v_isSharedCheck_4320_;
goto v_resetjp_4307_;
}
v_resetjp_4307_:
{
uint8_t v___x_4310_; 
v___x_4310_ = lean_unbox(v_a_4306_);
lean_dec(v_a_4306_);
if (v___x_4310_ == 0)
{
lean_object* v___x_4311_; lean_object* v___x_4313_; 
lean_dec_ref(v_x_4288_);
v___x_4311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4311_, 0, v_____s_4289_);
if (v_isShared_4309_ == 0)
{
lean_ctor_set(v___x_4308_, 0, v___x_4311_);
v___x_4313_ = v___x_4308_;
goto v_reusejp_4312_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v___x_4311_);
v___x_4313_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4312_;
}
v_reusejp_4312_:
{
return v___x_4313_;
}
}
else
{
lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4318_; 
v___x_4315_ = lean_array_push(v_____s_4289_, v_x_4288_);
v___x_4316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4316_, 0, v___x_4315_);
if (v_isShared_4309_ == 0)
{
lean_ctor_set(v___x_4308_, 0, v___x_4316_);
v___x_4318_ = v___x_4308_;
goto v_reusejp_4317_;
}
else
{
lean_object* v_reuseFailAlloc_4319_; 
v_reuseFailAlloc_4319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4319_, 0, v___x_4316_);
v___x_4318_ = v_reuseFailAlloc_4319_;
goto v_reusejp_4317_;
}
v_reusejp_4317_:
{
return v___x_4318_;
}
}
}
}
else
{
lean_object* v_a_4321_; lean_object* v___x_4323_; uint8_t v_isShared_4324_; uint8_t v_isSharedCheck_4328_; 
lean_dec_ref(v_____s_4289_);
lean_dec_ref(v_x_4288_);
v_a_4321_ = lean_ctor_get(v___x_4305_, 0);
v_isSharedCheck_4328_ = !lean_is_exclusive(v___x_4305_);
if (v_isSharedCheck_4328_ == 0)
{
v___x_4323_ = v___x_4305_;
v_isShared_4324_ = v_isSharedCheck_4328_;
goto v_resetjp_4322_;
}
else
{
lean_inc(v_a_4321_);
lean_dec(v___x_4305_);
v___x_4323_ = lean_box(0);
v_isShared_4324_ = v_isSharedCheck_4328_;
goto v_resetjp_4322_;
}
v_resetjp_4322_:
{
lean_object* v___x_4326_; 
if (v_isShared_4324_ == 0)
{
v___x_4326_ = v___x_4323_;
goto v_reusejp_4325_;
}
else
{
lean_object* v_reuseFailAlloc_4327_; 
v_reuseFailAlloc_4327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4327_, 0, v_a_4321_);
v___x_4326_ = v_reuseFailAlloc_4327_;
goto v_reusejp_4325_;
}
v_reusejp_4325_:
{
return v___x_4326_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed(lean_object* v_k_4329_, lean_object* v_v_4330_, lean_object* v_x_4331_, lean_object* v_____s_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_){
_start:
{
lean_object* v_res_4345_; 
v_res_4345_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0(v_k_4329_, v_v_4330_, v_x_4331_, v_____s_4332_, v___y_4333_, v___y_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_, v___y_4341_, v___y_4342_, v___y_4343_);
lean_dec(v___y_4343_);
lean_dec_ref(v___y_4342_);
lean_dec(v___y_4341_);
lean_dec_ref(v___y_4340_);
lean_dec(v___y_4339_);
lean_dec_ref(v___y_4338_);
lean_dec(v___y_4337_);
lean_dec_ref(v___y_4336_);
lean_dec(v___y_4335_);
lean_dec(v___y_4334_);
lean_dec(v___y_4333_);
lean_dec(v_v_4330_);
return v_res_4345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(lean_object* v_k_4346_, lean_object* v_u_4347_, lean_object* v_x_4348_, lean_object* v_____s_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_){
_start:
{
lean_object* v_fst_4362_; lean_object* v_snd_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; 
v_fst_4362_ = lean_ctor_get(v_x_4348_, 0);
v_snd_4363_ = lean_ctor_get(v_x_4348_, 1);
lean_inc(v_snd_4363_);
v___x_4364_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_4346_, v_snd_4363_);
v___x_4365_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_4347_, v_fst_4362_, v___x_4364_, v___y_4350_, v___y_4351_, v___y_4359_);
lean_dec_ref(v___x_4364_);
if (lean_obj_tag(v___x_4365_) == 0)
{
lean_object* v_a_4366_; lean_object* v___x_4368_; uint8_t v_isShared_4369_; uint8_t v_isSharedCheck_4380_; 
v_a_4366_ = lean_ctor_get(v___x_4365_, 0);
v_isSharedCheck_4380_ = !lean_is_exclusive(v___x_4365_);
if (v_isSharedCheck_4380_ == 0)
{
v___x_4368_ = v___x_4365_;
v_isShared_4369_ = v_isSharedCheck_4380_;
goto v_resetjp_4367_;
}
else
{
lean_inc(v_a_4366_);
lean_dec(v___x_4365_);
v___x_4368_ = lean_box(0);
v_isShared_4369_ = v_isSharedCheck_4380_;
goto v_resetjp_4367_;
}
v_resetjp_4367_:
{
uint8_t v___x_4370_; 
v___x_4370_ = lean_unbox(v_a_4366_);
lean_dec(v_a_4366_);
if (v___x_4370_ == 0)
{
lean_object* v___x_4371_; lean_object* v___x_4373_; 
lean_dec_ref(v_x_4348_);
v___x_4371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4371_, 0, v_____s_4349_);
if (v_isShared_4369_ == 0)
{
lean_ctor_set(v___x_4368_, 0, v___x_4371_);
v___x_4373_ = v___x_4368_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4374_; 
v_reuseFailAlloc_4374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4374_, 0, v___x_4371_);
v___x_4373_ = v_reuseFailAlloc_4374_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
return v___x_4373_;
}
}
else
{
lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___x_4378_; 
v___x_4375_ = lean_array_push(v_____s_4349_, v_x_4348_);
v___x_4376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4376_, 0, v___x_4375_);
if (v_isShared_4369_ == 0)
{
lean_ctor_set(v___x_4368_, 0, v___x_4376_);
v___x_4378_ = v___x_4368_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4379_; 
v_reuseFailAlloc_4379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4379_, 0, v___x_4376_);
v___x_4378_ = v_reuseFailAlloc_4379_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
return v___x_4378_;
}
}
}
}
else
{
lean_object* v_a_4381_; lean_object* v___x_4383_; uint8_t v_isShared_4384_; uint8_t v_isSharedCheck_4388_; 
lean_dec_ref(v_____s_4349_);
lean_dec_ref(v_x_4348_);
v_a_4381_ = lean_ctor_get(v___x_4365_, 0);
v_isSharedCheck_4388_ = !lean_is_exclusive(v___x_4365_);
if (v_isSharedCheck_4388_ == 0)
{
v___x_4383_ = v___x_4365_;
v_isShared_4384_ = v_isSharedCheck_4388_;
goto v_resetjp_4382_;
}
else
{
lean_inc(v_a_4381_);
lean_dec(v___x_4365_);
v___x_4383_ = lean_box(0);
v_isShared_4384_ = v_isSharedCheck_4388_;
goto v_resetjp_4382_;
}
v_resetjp_4382_:
{
lean_object* v___x_4386_; 
if (v_isShared_4384_ == 0)
{
v___x_4386_ = v___x_4383_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4387_; 
v_reuseFailAlloc_4387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4387_, 0, v_a_4381_);
v___x_4386_ = v_reuseFailAlloc_4387_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
return v___x_4386_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed(lean_object* v_k_4389_, lean_object* v_u_4390_, lean_object* v_x_4391_, lean_object* v_____s_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_){
_start:
{
lean_object* v_res_4405_; 
v_res_4405_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1(v_k_4389_, v_u_4390_, v_x_4391_, v_____s_4392_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_);
lean_dec(v___y_4403_);
lean_dec_ref(v___y_4402_);
lean_dec(v___y_4401_);
lean_dec_ref(v___y_4400_);
lean_dec(v___y_4399_);
lean_dec_ref(v___y_4398_);
lean_dec(v___y_4397_);
lean_dec_ref(v___y_4396_);
lean_dec(v___y_4395_);
lean_dec(v___y_4394_);
lean_dec(v___y_4393_);
lean_dec(v_u_4390_);
lean_dec_ref(v_k_4389_);
return v_res_4405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(lean_object* v___x_4406_, lean_object* v_fst_4407_, lean_object* v_v_4408_, lean_object* v_as_4409_, size_t v_sz_4410_, size_t v_i_4411_, lean_object* v_b_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_){
_start:
{
uint8_t v___x_4425_; 
v___x_4425_ = lean_usize_dec_lt(v_i_4411_, v_sz_4410_);
if (v___x_4425_ == 0)
{
lean_object* v___x_4426_; 
lean_dec(v_fst_4407_);
v___x_4426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4426_, 0, v_b_4412_);
return v___x_4426_;
}
else
{
lean_object* v_a_4427_; lean_object* v_fst_4428_; lean_object* v_snd_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; 
v_a_4427_ = lean_array_uget_borrowed(v_as_4409_, v_i_4411_);
v_fst_4428_ = lean_ctor_get(v_a_4427_, 0);
v_snd_4429_ = lean_ctor_get(v_a_4427_, 1);
v___x_4430_ = lean_box(0);
lean_inc(v_snd_4429_);
v___x_4431_ = l_Lean_Meta_Grind_Order_Weight_add(v___x_4406_, v_snd_4429_);
lean_inc(v_fst_4428_);
lean_inc(v_fst_4407_);
v___x_4432_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_4407_, v_fst_4428_, v___x_4431_, v_v_4408_, v___y_4413_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_, v___y_4423_);
if (lean_obj_tag(v___x_4432_) == 0)
{
size_t v___x_4433_; size_t v___x_4434_; 
lean_dec_ref_known(v___x_4432_, 1);
v___x_4433_ = ((size_t)1ULL);
v___x_4434_ = lean_usize_add(v_i_4411_, v___x_4433_);
v_i_4411_ = v___x_4434_;
v_b_4412_ = v___x_4430_;
goto _start;
}
else
{
lean_dec(v_fst_4407_);
return v___x_4432_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0___boxed(lean_object** _args){
lean_object* v___x_4436_ = _args[0];
lean_object* v_fst_4437_ = _args[1];
lean_object* v_v_4438_ = _args[2];
lean_object* v_as_4439_ = _args[3];
lean_object* v_sz_4440_ = _args[4];
lean_object* v_i_4441_ = _args[5];
lean_object* v_b_4442_ = _args[6];
lean_object* v___y_4443_ = _args[7];
lean_object* v___y_4444_ = _args[8];
lean_object* v___y_4445_ = _args[9];
lean_object* v___y_4446_ = _args[10];
lean_object* v___y_4447_ = _args[11];
lean_object* v___y_4448_ = _args[12];
lean_object* v___y_4449_ = _args[13];
lean_object* v___y_4450_ = _args[14];
lean_object* v___y_4451_ = _args[15];
lean_object* v___y_4452_ = _args[16];
lean_object* v___y_4453_ = _args[17];
lean_object* v___y_4454_ = _args[18];
_start:
{
size_t v_sz_boxed_4455_; size_t v_i_boxed_4456_; lean_object* v_res_4457_; 
v_sz_boxed_4455_ = lean_unbox_usize(v_sz_4440_);
lean_dec(v_sz_4440_);
v_i_boxed_4456_ = lean_unbox_usize(v_i_4441_);
lean_dec(v_i_4441_);
v_res_4457_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_4436_, v_fst_4437_, v_v_4438_, v_as_4439_, v_sz_boxed_4455_, v_i_boxed_4456_, v_b_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_);
lean_dec(v___y_4453_);
lean_dec_ref(v___y_4452_);
lean_dec(v___y_4451_);
lean_dec_ref(v___y_4450_);
lean_dec(v___y_4449_);
lean_dec_ref(v___y_4448_);
lean_dec(v___y_4447_);
lean_dec_ref(v___y_4446_);
lean_dec(v___y_4445_);
lean_dec(v___y_4444_);
lean_dec(v___y_4443_);
lean_dec_ref(v_as_4439_);
lean_dec(v_v_4438_);
lean_dec_ref(v___x_4436_);
return v_res_4457_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(lean_object* v_k_4458_, lean_object* v_v_4459_, lean_object* v_u_4460_, lean_object* v_ts_4461_, lean_object* v_as_4462_, size_t v_sz_4463_, size_t v_i_4464_, lean_object* v_b_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_, lean_object* v___y_4470_, lean_object* v___y_4471_, lean_object* v___y_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_){
_start:
{
uint8_t v___x_4478_; 
v___x_4478_ = lean_usize_dec_lt(v_i_4464_, v_sz_4463_);
if (v___x_4478_ == 0)
{
lean_object* v___x_4479_; 
lean_dec(v_v_4459_);
lean_dec_ref(v_k_4458_);
v___x_4479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4479_, 0, v_b_4465_);
return v___x_4479_;
}
else
{
lean_object* v_a_4480_; lean_object* v_fst_4481_; lean_object* v_snd_4482_; lean_object* v___x_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; 
v_a_4480_ = lean_array_uget_borrowed(v_as_4462_, v_i_4464_);
v_fst_4481_ = lean_ctor_get(v_a_4480_, 0);
v_snd_4482_ = lean_ctor_get(v_a_4480_, 1);
v___x_4483_ = lean_box(0);
lean_inc_ref(v_k_4458_);
v___x_4484_ = l_Lean_Meta_Grind_Order_Weight_add(v_snd_4482_, v_k_4458_);
lean_inc_ref(v___x_4484_);
lean_inc(v_v_4459_);
lean_inc(v_fst_4481_);
v___x_4485_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_updateIfShorter(v_fst_4481_, v_v_4459_, v___x_4484_, v_u_4460_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_);
if (lean_obj_tag(v___x_4485_) == 0)
{
size_t v_sz_4486_; size_t v___x_4487_; lean_object* v___x_4488_; 
lean_dec_ref_known(v___x_4485_, 1);
v_sz_4486_ = lean_array_size(v_ts_4461_);
v___x_4487_ = ((size_t)0ULL);
lean_inc(v_fst_4481_);
v___x_4488_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v___x_4484_, v_fst_4481_, v_v_4459_, v_ts_4461_, v_sz_4486_, v___x_4487_, v___x_4483_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_);
lean_dec_ref(v___x_4484_);
if (lean_obj_tag(v___x_4488_) == 0)
{
size_t v___x_4489_; size_t v___x_4490_; 
lean_dec_ref_known(v___x_4488_, 1);
v___x_4489_ = ((size_t)1ULL);
v___x_4490_ = lean_usize_add(v_i_4464_, v___x_4489_);
v_i_4464_ = v___x_4490_;
v_b_4465_ = v___x_4483_;
goto _start;
}
else
{
lean_dec(v_v_4459_);
lean_dec_ref(v_k_4458_);
return v___x_4488_;
}
}
else
{
lean_dec_ref(v___x_4484_);
lean_dec(v_v_4459_);
lean_dec_ref(v_k_4458_);
return v___x_4485_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1___boxed(lean_object** _args){
lean_object* v_k_4492_ = _args[0];
lean_object* v_v_4493_ = _args[1];
lean_object* v_u_4494_ = _args[2];
lean_object* v_ts_4495_ = _args[3];
lean_object* v_as_4496_ = _args[4];
lean_object* v_sz_4497_ = _args[5];
lean_object* v_i_4498_ = _args[6];
lean_object* v_b_4499_ = _args[7];
lean_object* v___y_4500_ = _args[8];
lean_object* v___y_4501_ = _args[9];
lean_object* v___y_4502_ = _args[10];
lean_object* v___y_4503_ = _args[11];
lean_object* v___y_4504_ = _args[12];
lean_object* v___y_4505_ = _args[13];
lean_object* v___y_4506_ = _args[14];
lean_object* v___y_4507_ = _args[15];
lean_object* v___y_4508_ = _args[16];
lean_object* v___y_4509_ = _args[17];
lean_object* v___y_4510_ = _args[18];
lean_object* v___y_4511_ = _args[19];
_start:
{
size_t v_sz_boxed_4512_; size_t v_i_boxed_4513_; lean_object* v_res_4514_; 
v_sz_boxed_4512_ = lean_unbox_usize(v_sz_4497_);
lean_dec(v_sz_4497_);
v_i_boxed_4513_ = lean_unbox_usize(v_i_4498_);
lean_dec(v_i_4498_);
v_res_4514_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_4492_, v_v_4493_, v_u_4494_, v_ts_4495_, v_as_4496_, v_sz_boxed_4512_, v_i_boxed_4513_, v_b_4499_, v___y_4500_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_, v___y_4505_, v___y_4506_, v___y_4507_, v___y_4508_, v___y_4509_, v___y_4510_);
lean_dec(v___y_4510_);
lean_dec_ref(v___y_4509_);
lean_dec(v___y_4508_);
lean_dec_ref(v___y_4507_);
lean_dec(v___y_4506_);
lean_dec_ref(v___y_4505_);
lean_dec(v___y_4504_);
lean_dec_ref(v___y_4503_);
lean_dec(v___y_4502_);
lean_dec(v___y_4501_);
lean_dec(v___y_4500_);
lean_dec_ref(v_as_4496_);
lean_dec_ref(v_ts_4495_);
lean_dec(v_u_4494_);
return v_res_4514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(lean_object* v_f_4515_, lean_object* v_keys_4516_, lean_object* v_vals_4517_, lean_object* v_i_4518_, lean_object* v_acc_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_){
_start:
{
lean_object* v___x_4532_; uint8_t v___x_4533_; 
v___x_4532_ = lean_array_get_size(v_keys_4516_);
v___x_4533_ = lean_nat_dec_lt(v_i_4518_, v___x_4532_);
if (v___x_4533_ == 0)
{
lean_object* v___x_4534_; lean_object* v___x_4535_; 
lean_dec(v_i_4518_);
lean_dec_ref(v_f_4515_);
v___x_4534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4534_, 0, v_acc_4519_);
v___x_4535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4535_, 0, v___x_4534_);
return v___x_4535_;
}
else
{
lean_object* v_k_4536_; lean_object* v_v_4537_; lean_object* v___x_4538_; 
v_k_4536_ = lean_array_fget_borrowed(v_keys_4516_, v_i_4518_);
v_v_4537_ = lean_array_fget_borrowed(v_vals_4517_, v_i_4518_);
lean_inc_ref(v_f_4515_);
lean_inc(v___y_4530_);
lean_inc_ref(v___y_4529_);
lean_inc(v___y_4528_);
lean_inc_ref(v___y_4527_);
lean_inc(v___y_4526_);
lean_inc_ref(v___y_4525_);
lean_inc(v___y_4524_);
lean_inc_ref(v___y_4523_);
lean_inc(v___y_4522_);
lean_inc(v___y_4521_);
lean_inc(v___y_4520_);
lean_inc(v_v_4537_);
lean_inc(v_k_4536_);
v___x_4538_ = lean_apply_15(v_f_4515_, v_acc_4519_, v_k_4536_, v_v_4537_, v___y_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, lean_box(0));
if (lean_obj_tag(v___x_4538_) == 0)
{
lean_object* v_a_4539_; 
v_a_4539_ = lean_ctor_get(v___x_4538_, 0);
lean_inc(v_a_4539_);
if (lean_obj_tag(v_a_4539_) == 0)
{
lean_dec_ref_known(v_a_4539_, 1);
lean_dec(v_i_4518_);
lean_dec_ref(v_f_4515_);
return v___x_4538_;
}
else
{
lean_object* v_a_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; 
lean_dec_ref_known(v___x_4538_, 1);
v_a_4540_ = lean_ctor_get(v_a_4539_, 0);
lean_inc(v_a_4540_);
lean_dec_ref_known(v_a_4539_, 1);
v___x_4541_ = lean_unsigned_to_nat(1u);
v___x_4542_ = lean_nat_add(v_i_4518_, v___x_4541_);
lean_dec(v_i_4518_);
v_i_4518_ = v___x_4542_;
v_acc_4519_ = v_a_4540_;
goto _start;
}
}
else
{
lean_dec(v_i_4518_);
lean_dec_ref(v_f_4515_);
return v___x_4538_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg___boxed(lean_object** _args){
lean_object* v_f_4544_ = _args[0];
lean_object* v_keys_4545_ = _args[1];
lean_object* v_vals_4546_ = _args[2];
lean_object* v_i_4547_ = _args[3];
lean_object* v_acc_4548_ = _args[4];
lean_object* v___y_4549_ = _args[5];
lean_object* v___y_4550_ = _args[6];
lean_object* v___y_4551_ = _args[7];
lean_object* v___y_4552_ = _args[8];
lean_object* v___y_4553_ = _args[9];
lean_object* v___y_4554_ = _args[10];
lean_object* v___y_4555_ = _args[11];
lean_object* v___y_4556_ = _args[12];
lean_object* v___y_4557_ = _args[13];
lean_object* v___y_4558_ = _args[14];
lean_object* v___y_4559_ = _args[15];
lean_object* v___y_4560_ = _args[16];
_start:
{
lean_object* v_res_4561_; 
v_res_4561_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4544_, v_keys_4545_, v_vals_4546_, v_i_4547_, v_acc_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
lean_dec(v___y_4559_);
lean_dec_ref(v___y_4558_);
lean_dec(v___y_4557_);
lean_dec_ref(v___y_4556_);
lean_dec(v___y_4555_);
lean_dec_ref(v___y_4554_);
lean_dec(v___y_4553_);
lean_dec_ref(v___y_4552_);
lean_dec(v___y_4551_);
lean_dec(v___y_4550_);
lean_dec(v___y_4549_);
lean_dec_ref(v_vals_4546_);
lean_dec_ref(v_keys_4545_);
return v_res_4561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(lean_object* v_f_4562_, lean_object* v_as_4563_, size_t v_i_4564_, size_t v_stop_4565_, lean_object* v_b_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_){
_start:
{
lean_object* v_a_4580_; lean_object* v___y_4585_; uint8_t v___x_4588_; 
v___x_4588_ = lean_usize_dec_eq(v_i_4564_, v_stop_4565_);
if (v___x_4588_ == 0)
{
lean_object* v___x_4589_; 
v___x_4589_ = lean_array_uget_borrowed(v_as_4563_, v_i_4564_);
switch(lean_obj_tag(v___x_4589_))
{
case 0:
{
lean_object* v_key_4590_; lean_object* v_val_4591_; lean_object* v___x_4592_; 
v_key_4590_ = lean_ctor_get(v___x_4589_, 0);
v_val_4591_ = lean_ctor_get(v___x_4589_, 1);
lean_inc_ref(v_f_4562_);
lean_inc(v___y_4577_);
lean_inc_ref(v___y_4576_);
lean_inc(v___y_4575_);
lean_inc_ref(v___y_4574_);
lean_inc(v___y_4573_);
lean_inc_ref(v___y_4572_);
lean_inc(v___y_4571_);
lean_inc_ref(v___y_4570_);
lean_inc(v___y_4569_);
lean_inc(v___y_4568_);
lean_inc(v___y_4567_);
lean_inc(v_val_4591_);
lean_inc(v_key_4590_);
v___x_4592_ = lean_apply_15(v_f_4562_, v_b_4566_, v_key_4590_, v_val_4591_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_, lean_box(0));
v___y_4585_ = v___x_4592_;
goto v___jp_4584_;
}
case 1:
{
lean_object* v_node_4593_; lean_object* v___x_4594_; 
v_node_4593_ = lean_ctor_get(v___x_4589_, 0);
lean_inc(v_node_4593_);
lean_inc_ref(v_f_4562_);
v___x_4594_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4562_, v_node_4593_, v_b_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_);
v___y_4585_ = v___x_4594_;
goto v___jp_4584_;
}
default: 
{
v_a_4580_ = v_b_4566_;
goto v___jp_4579_;
}
}
}
else
{
lean_object* v___x_4595_; lean_object* v___x_4596_; 
lean_dec_ref(v_f_4562_);
v___x_4595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4595_, 0, v_b_4566_);
v___x_4596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4596_, 0, v___x_4595_);
return v___x_4596_;
}
v___jp_4579_:
{
size_t v___x_4581_; size_t v___x_4582_; 
v___x_4581_ = ((size_t)1ULL);
v___x_4582_ = lean_usize_add(v_i_4564_, v___x_4581_);
v_i_4564_ = v___x_4582_;
v_b_4566_ = v_a_4580_;
goto _start;
}
v___jp_4584_:
{
if (lean_obj_tag(v___y_4585_) == 0)
{
lean_object* v_a_4586_; 
v_a_4586_ = lean_ctor_get(v___y_4585_, 0);
if (lean_obj_tag(v_a_4586_) == 0)
{
lean_dec_ref(v_f_4562_);
return v___y_4585_;
}
else
{
lean_object* v_a_4587_; 
lean_inc_ref(v_a_4586_);
lean_dec_ref_known(v___y_4585_, 1);
v_a_4587_ = lean_ctor_get(v_a_4586_, 0);
lean_inc(v_a_4587_);
lean_dec_ref_known(v_a_4586_, 1);
v_a_4580_ = v_a_4587_;
goto v___jp_4579_;
}
}
else
{
lean_dec_ref(v_f_4562_);
return v___y_4585_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(lean_object* v_f_4597_, lean_object* v_x_4598_, lean_object* v_x_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_, lean_object* v___y_4603_, lean_object* v___y_4604_, lean_object* v___y_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_){
_start:
{
if (lean_obj_tag(v_x_4598_) == 0)
{
lean_object* v_es_4612_; lean_object* v___x_4614_; uint8_t v_isShared_4615_; uint8_t v_isSharedCheck_4626_; 
v_es_4612_ = lean_ctor_get(v_x_4598_, 0);
v_isSharedCheck_4626_ = !lean_is_exclusive(v_x_4598_);
if (v_isSharedCheck_4626_ == 0)
{
v___x_4614_ = v_x_4598_;
v_isShared_4615_ = v_isSharedCheck_4626_;
goto v_resetjp_4613_;
}
else
{
lean_inc(v_es_4612_);
lean_dec(v_x_4598_);
v___x_4614_ = lean_box(0);
v_isShared_4615_ = v_isSharedCheck_4626_;
goto v_resetjp_4613_;
}
v_resetjp_4613_:
{
lean_object* v___x_4616_; lean_object* v___x_4617_; uint8_t v___x_4618_; 
v___x_4616_ = lean_unsigned_to_nat(0u);
v___x_4617_ = lean_array_get_size(v_es_4612_);
v___x_4618_ = lean_nat_dec_lt(v___x_4616_, v___x_4617_);
if (v___x_4618_ == 0)
{
lean_object* v___x_4620_; 
lean_dec_ref(v_es_4612_);
lean_dec_ref(v_f_4597_);
if (v_isShared_4615_ == 0)
{
lean_ctor_set_tag(v___x_4614_, 1);
lean_ctor_set(v___x_4614_, 0, v_x_4599_);
v___x_4620_ = v___x_4614_;
goto v_reusejp_4619_;
}
else
{
lean_object* v_reuseFailAlloc_4622_; 
v_reuseFailAlloc_4622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4622_, 0, v_x_4599_);
v___x_4620_ = v_reuseFailAlloc_4622_;
goto v_reusejp_4619_;
}
v_reusejp_4619_:
{
lean_object* v___x_4621_; 
v___x_4621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4621_, 0, v___x_4620_);
return v___x_4621_;
}
}
else
{
size_t v___x_4623_; size_t v___x_4624_; lean_object* v___x_4625_; 
lean_del_object(v___x_4614_);
v___x_4623_ = ((size_t)0ULL);
v___x_4624_ = lean_usize_of_nat(v___x_4617_);
v___x_4625_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4597_, v_es_4612_, v___x_4623_, v___x_4624_, v_x_4599_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_, v___y_4604_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_);
lean_dec_ref(v_es_4612_);
return v___x_4625_;
}
}
}
else
{
lean_object* v_ks_4627_; lean_object* v_vs_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; 
v_ks_4627_ = lean_ctor_get(v_x_4598_, 0);
lean_inc_ref(v_ks_4627_);
v_vs_4628_ = lean_ctor_get(v_x_4598_, 1);
lean_inc_ref(v_vs_4628_);
lean_dec_ref_known(v_x_4598_, 2);
v___x_4629_ = lean_unsigned_to_nat(0u);
v___x_4630_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_4597_, v_ks_4627_, v_vs_4628_, v___x_4629_, v_x_4599_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_, v___y_4604_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_);
lean_dec_ref(v_vs_4628_);
lean_dec_ref(v_ks_4627_);
return v___x_4630_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_f_4631_, lean_object* v_x_4632_, lean_object* v_x_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_){
_start:
{
lean_object* v_res_4646_; 
v_res_4646_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4631_, v_x_4632_, v_x_4633_, v___y_4634_, v___y_4635_, v___y_4636_, v___y_4637_, v___y_4638_, v___y_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4643_);
lean_dec(v___y_4642_);
lean_dec_ref(v___y_4641_);
lean_dec(v___y_4640_);
lean_dec_ref(v___y_4639_);
lean_dec(v___y_4638_);
lean_dec_ref(v___y_4637_);
lean_dec(v___y_4636_);
lean_dec(v___y_4635_);
lean_dec(v___y_4634_);
return v_res_4646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object** _args){
lean_object* v_f_4647_ = _args[0];
lean_object* v_as_4648_ = _args[1];
lean_object* v_i_4649_ = _args[2];
lean_object* v_stop_4650_ = _args[3];
lean_object* v_b_4651_ = _args[4];
lean_object* v___y_4652_ = _args[5];
lean_object* v___y_4653_ = _args[6];
lean_object* v___y_4654_ = _args[7];
lean_object* v___y_4655_ = _args[8];
lean_object* v___y_4656_ = _args[9];
lean_object* v___y_4657_ = _args[10];
lean_object* v___y_4658_ = _args[11];
lean_object* v___y_4659_ = _args[12];
lean_object* v___y_4660_ = _args[13];
lean_object* v___y_4661_ = _args[14];
lean_object* v___y_4662_ = _args[15];
lean_object* v___y_4663_ = _args[16];
_start:
{
size_t v_i_boxed_4664_; size_t v_stop_boxed_4665_; lean_object* v_res_4666_; 
v_i_boxed_4664_ = lean_unbox_usize(v_i_4649_);
lean_dec(v_i_4649_);
v_stop_boxed_4665_ = lean_unbox_usize(v_stop_4650_);
lean_dec(v_stop_4650_);
v_res_4666_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_4647_, v_as_4648_, v_i_boxed_4664_, v_stop_boxed_4665_, v_b_4651_, v___y_4652_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
lean_dec(v___y_4662_);
lean_dec_ref(v___y_4661_);
lean_dec(v___y_4660_);
lean_dec_ref(v___y_4659_);
lean_dec(v___y_4658_);
lean_dec_ref(v___y_4657_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec(v___y_4653_);
lean_dec(v___y_4652_);
lean_dec_ref(v_as_4648_);
return v_res_4666_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(lean_object* v_f_4667_, lean_object* v_s_4668_, lean_object* v_a_4669_, lean_object* v_b_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_, lean_object* v___y_4677_, lean_object* v___y_4678_, lean_object* v___y_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_){
_start:
{
lean_object* v___x_4683_; lean_object* v___x_4684_; 
v___x_4683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4683_, 0, v_a_4669_);
lean_ctor_set(v___x_4683_, 1, v_b_4670_);
lean_inc(v___y_4681_);
lean_inc_ref(v___y_4680_);
lean_inc(v___y_4679_);
lean_inc_ref(v___y_4678_);
lean_inc(v___y_4677_);
lean_inc_ref(v___y_4676_);
lean_inc(v___y_4675_);
lean_inc_ref(v___y_4674_);
lean_inc(v___y_4673_);
lean_inc(v___y_4672_);
lean_inc(v___y_4671_);
v___x_4684_ = lean_apply_14(v_f_4667_, v___x_4683_, v_s_4668_, v___y_4671_, v___y_4672_, v___y_4673_, v___y_4674_, v___y_4675_, v___y_4676_, v___y_4677_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_, lean_box(0));
if (lean_obj_tag(v___x_4684_) == 0)
{
lean_object* v_a_4685_; lean_object* v___x_4687_; uint8_t v_isShared_4688_; uint8_t v_isSharedCheck_4711_; 
v_a_4685_ = lean_ctor_get(v___x_4684_, 0);
v_isSharedCheck_4711_ = !lean_is_exclusive(v___x_4684_);
if (v_isSharedCheck_4711_ == 0)
{
v___x_4687_ = v___x_4684_;
v_isShared_4688_ = v_isSharedCheck_4711_;
goto v_resetjp_4686_;
}
else
{
lean_inc(v_a_4685_);
lean_dec(v___x_4684_);
v___x_4687_ = lean_box(0);
v_isShared_4688_ = v_isSharedCheck_4711_;
goto v_resetjp_4686_;
}
v_resetjp_4686_:
{
if (lean_obj_tag(v_a_4685_) == 0)
{
lean_object* v_a_4689_; lean_object* v___x_4691_; uint8_t v_isShared_4692_; uint8_t v_isSharedCheck_4699_; 
v_a_4689_ = lean_ctor_get(v_a_4685_, 0);
v_isSharedCheck_4699_ = !lean_is_exclusive(v_a_4685_);
if (v_isSharedCheck_4699_ == 0)
{
v___x_4691_ = v_a_4685_;
v_isShared_4692_ = v_isSharedCheck_4699_;
goto v_resetjp_4690_;
}
else
{
lean_inc(v_a_4689_);
lean_dec(v_a_4685_);
v___x_4691_ = lean_box(0);
v_isShared_4692_ = v_isSharedCheck_4699_;
goto v_resetjp_4690_;
}
v_resetjp_4690_:
{
lean_object* v___x_4694_; 
if (v_isShared_4692_ == 0)
{
v___x_4694_ = v___x_4691_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4698_; 
v_reuseFailAlloc_4698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4698_, 0, v_a_4689_);
v___x_4694_ = v_reuseFailAlloc_4698_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
lean_object* v___x_4696_; 
if (v_isShared_4688_ == 0)
{
lean_ctor_set(v___x_4687_, 0, v___x_4694_);
v___x_4696_ = v___x_4687_;
goto v_reusejp_4695_;
}
else
{
lean_object* v_reuseFailAlloc_4697_; 
v_reuseFailAlloc_4697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4697_, 0, v___x_4694_);
v___x_4696_ = v_reuseFailAlloc_4697_;
goto v_reusejp_4695_;
}
v_reusejp_4695_:
{
return v___x_4696_;
}
}
}
}
else
{
lean_object* v_a_4700_; lean_object* v___x_4702_; uint8_t v_isShared_4703_; uint8_t v_isSharedCheck_4710_; 
v_a_4700_ = lean_ctor_get(v_a_4685_, 0);
v_isSharedCheck_4710_ = !lean_is_exclusive(v_a_4685_);
if (v_isSharedCheck_4710_ == 0)
{
v___x_4702_ = v_a_4685_;
v_isShared_4703_ = v_isSharedCheck_4710_;
goto v_resetjp_4701_;
}
else
{
lean_inc(v_a_4700_);
lean_dec(v_a_4685_);
v___x_4702_ = lean_box(0);
v_isShared_4703_ = v_isSharedCheck_4710_;
goto v_resetjp_4701_;
}
v_resetjp_4701_:
{
lean_object* v___x_4705_; 
if (v_isShared_4703_ == 0)
{
v___x_4705_ = v___x_4702_;
goto v_reusejp_4704_;
}
else
{
lean_object* v_reuseFailAlloc_4709_; 
v_reuseFailAlloc_4709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4709_, 0, v_a_4700_);
v___x_4705_ = v_reuseFailAlloc_4709_;
goto v_reusejp_4704_;
}
v_reusejp_4704_:
{
lean_object* v___x_4707_; 
if (v_isShared_4688_ == 0)
{
lean_ctor_set(v___x_4687_, 0, v___x_4705_);
v___x_4707_ = v___x_4687_;
goto v_reusejp_4706_;
}
else
{
lean_object* v_reuseFailAlloc_4708_; 
v_reuseFailAlloc_4708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4708_, 0, v___x_4705_);
v___x_4707_ = v_reuseFailAlloc_4708_;
goto v_reusejp_4706_;
}
v_reusejp_4706_:
{
return v___x_4707_;
}
}
}
}
}
}
else
{
lean_object* v_a_4712_; lean_object* v___x_4714_; uint8_t v_isShared_4715_; uint8_t v_isSharedCheck_4719_; 
v_a_4712_ = lean_ctor_get(v___x_4684_, 0);
v_isSharedCheck_4719_ = !lean_is_exclusive(v___x_4684_);
if (v_isSharedCheck_4719_ == 0)
{
v___x_4714_ = v___x_4684_;
v_isShared_4715_ = v_isSharedCheck_4719_;
goto v_resetjp_4713_;
}
else
{
lean_inc(v_a_4712_);
lean_dec(v___x_4684_);
v___x_4714_ = lean_box(0);
v_isShared_4715_ = v_isSharedCheck_4719_;
goto v_resetjp_4713_;
}
v_resetjp_4713_:
{
lean_object* v___x_4717_; 
if (v_isShared_4715_ == 0)
{
v___x_4717_ = v___x_4714_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4718_; 
v_reuseFailAlloc_4718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4718_, 0, v_a_4712_);
v___x_4717_ = v_reuseFailAlloc_4718_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
return v___x_4717_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed(lean_object* v_f_4720_, lean_object* v_s_4721_, lean_object* v_a_4722_, lean_object* v_b_4723_, lean_object* v___y_4724_, lean_object* v___y_4725_, lean_object* v___y_4726_, lean_object* v___y_4727_, lean_object* v___y_4728_, lean_object* v___y_4729_, lean_object* v___y_4730_, lean_object* v___y_4731_, lean_object* v___y_4732_, lean_object* v___y_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_){
_start:
{
lean_object* v_res_4736_; 
v_res_4736_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0(v_f_4720_, v_s_4721_, v_a_4722_, v_b_4723_, v___y_4724_, v___y_4725_, v___y_4726_, v___y_4727_, v___y_4728_, v___y_4729_, v___y_4730_, v___y_4731_, v___y_4732_, v___y_4733_, v___y_4734_);
lean_dec(v___y_4734_);
lean_dec_ref(v___y_4733_);
lean_dec(v___y_4732_);
lean_dec_ref(v___y_4731_);
lean_dec(v___y_4730_);
lean_dec_ref(v___y_4729_);
lean_dec(v___y_4728_);
lean_dec_ref(v___y_4727_);
lean_dec(v___y_4726_);
lean_dec(v___y_4725_);
lean_dec(v___y_4724_);
return v_res_4736_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(lean_object* v_map_4737_, lean_object* v_init_4738_, lean_object* v_f_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_){
_start:
{
lean_object* v___f_4752_; lean_object* v___x_4753_; 
v___f_4752_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___lam__0___boxed), 16, 1);
lean_closure_set(v___f_4752_, 0, v_f_4739_);
lean_inc_ref(v_map_4737_);
v___x_4753_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v___f_4752_, v_map_4737_, v_init_4738_, v___y_4740_, v___y_4741_, v___y_4742_, v___y_4743_, v___y_4744_, v___y_4745_, v___y_4746_, v___y_4747_, v___y_4748_, v___y_4749_, v___y_4750_);
if (lean_obj_tag(v___x_4753_) == 0)
{
lean_object* v_a_4754_; lean_object* v___x_4756_; uint8_t v_isShared_4757_; uint8_t v_isSharedCheck_4762_; 
v_a_4754_ = lean_ctor_get(v___x_4753_, 0);
v_isSharedCheck_4762_ = !lean_is_exclusive(v___x_4753_);
if (v_isSharedCheck_4762_ == 0)
{
v___x_4756_ = v___x_4753_;
v_isShared_4757_ = v_isSharedCheck_4762_;
goto v_resetjp_4755_;
}
else
{
lean_inc(v_a_4754_);
lean_dec(v___x_4753_);
v___x_4756_ = lean_box(0);
v_isShared_4757_ = v_isSharedCheck_4762_;
goto v_resetjp_4755_;
}
v_resetjp_4755_:
{
lean_object* v_a_4758_; lean_object* v___x_4760_; 
v_a_4758_ = lean_ctor_get(v_a_4754_, 0);
lean_inc(v_a_4758_);
lean_dec(v_a_4754_);
if (v_isShared_4757_ == 0)
{
lean_ctor_set(v___x_4756_, 0, v_a_4758_);
v___x_4760_ = v___x_4756_;
goto v_reusejp_4759_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v_a_4758_);
v___x_4760_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4759_;
}
v_reusejp_4759_:
{
return v___x_4760_;
}
}
}
else
{
lean_object* v_a_4763_; lean_object* v___x_4765_; uint8_t v_isShared_4766_; uint8_t v_isSharedCheck_4770_; 
v_a_4763_ = lean_ctor_get(v___x_4753_, 0);
v_isSharedCheck_4770_ = !lean_is_exclusive(v___x_4753_);
if (v_isSharedCheck_4770_ == 0)
{
v___x_4765_ = v___x_4753_;
v_isShared_4766_ = v_isSharedCheck_4770_;
goto v_resetjp_4764_;
}
else
{
lean_inc(v_a_4763_);
lean_dec(v___x_4753_);
v___x_4765_ = lean_box(0);
v_isShared_4766_ = v_isSharedCheck_4770_;
goto v_resetjp_4764_;
}
v_resetjp_4764_:
{
lean_object* v___x_4768_; 
if (v_isShared_4766_ == 0)
{
v___x_4768_ = v___x_4765_;
goto v_reusejp_4767_;
}
else
{
lean_object* v_reuseFailAlloc_4769_; 
v_reuseFailAlloc_4769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4769_, 0, v_a_4763_);
v___x_4768_ = v_reuseFailAlloc_4769_;
goto v_reusejp_4767_;
}
v_reusejp_4767_:
{
return v___x_4768_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg___boxed(lean_object* v_map_4771_, lean_object* v_init_4772_, lean_object* v_f_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_){
_start:
{
lean_object* v_res_4786_; 
v_res_4786_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4771_, v_init_4772_, v_f_4773_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_);
lean_dec(v___y_4784_);
lean_dec_ref(v___y_4783_);
lean_dec(v___y_4782_);
lean_dec_ref(v___y_4781_);
lean_dec(v___y_4780_);
lean_dec_ref(v___y_4779_);
lean_dec(v___y_4778_);
lean_dec_ref(v___y_4777_);
lean_dec(v___y_4776_);
lean_dec(v___y_4775_);
lean_dec(v___y_4774_);
lean_dec_ref(v_map_4771_);
return v_res_4786_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1(void){
_start:
{
lean_object* v___x_4789_; 
v___x_4789_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_4789_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(lean_object* v_u_4790_, lean_object* v_v_4791_, lean_object* v_k_4792_, lean_object* v_a_4793_, lean_object* v_a_4794_, lean_object* v_a_4795_, lean_object* v_a_4796_, lean_object* v_a_4797_, lean_object* v_a_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_){
_start:
{
lean_object* v___y_4806_; lean_object* v_ss_4807_; lean_object* v___y_4808_; lean_object* v___y_4809_; lean_object* v___y_4810_; lean_object* v___y_4811_; lean_object* v___y_4812_; lean_object* v___y_4813_; lean_object* v___y_4814_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v___y_4817_; lean_object* v___y_4818_; lean_object* v___f_4833_; lean_object* v___f_4834_; lean_object* v___x_4835_; 
lean_inc(v_v_4791_);
lean_inc_ref_n(v_k_4792_, 2);
v___f_4833_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__0___boxed), 16, 2);
lean_closure_set(v___f_4833_, 0, v_k_4792_);
lean_closure_set(v___f_4833_, 1, v_v_4791_);
lean_inc(v_u_4790_);
v___f_4834_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___lam__1___boxed), 16, 2);
lean_closure_set(v___f_4834_, 0, v_k_4792_);
lean_closure_set(v___f_4834_, 1, v_u_4790_);
v___x_4835_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4793_, v_a_4794_, v_a_4802_);
if (lean_obj_tag(v___x_4835_) == 0)
{
lean_object* v_a_4836_; lean_object* v_zero_x3f_4837_; lean_object* v___x_4838_; lean_object* v___y_4840_; lean_object* v___y_4841_; lean_object* v___y_4842_; lean_object* v___y_4843_; lean_object* v___y_4844_; lean_object* v___y_4845_; lean_object* v___y_4846_; lean_object* v___y_4847_; lean_object* v___y_4848_; lean_object* v___y_4849_; lean_object* v___y_4850_; lean_object* v___y_4851_; lean_object* v___y_4852_; lean_object* v_ts_4864_; lean_object* v___y_4865_; lean_object* v___y_4866_; lean_object* v___y_4867_; lean_object* v___y_4868_; lean_object* v___y_4869_; lean_object* v___y_4870_; lean_object* v___y_4871_; lean_object* v___y_4872_; lean_object* v___y_4873_; lean_object* v___y_4874_; lean_object* v___y_4875_; lean_object* v___x_4894_; uint8_t v___x_4895_; 
v_a_4836_ = lean_ctor_get(v___x_4835_, 0);
lean_inc(v_a_4836_);
lean_dec_ref_known(v___x_4835_, 1);
v_zero_x3f_4837_ = lean_ctor_get(v_a_4836_, 6);
lean_inc(v_zero_x3f_4837_);
lean_dec(v_a_4836_);
v___x_4838_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__0));
lean_inc(v_v_4791_);
v___x_4894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4894_, 0, v_v_4791_);
v___x_4895_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4837_, v___x_4894_);
lean_dec_ref_known(v___x_4894_, 1);
if (v___x_4895_ == 0)
{
lean_object* v___x_4896_; lean_object* v___x_4897_; 
v___x_4896_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
v___x_4897_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_4793_, v_a_4794_, v_a_4802_);
if (lean_obj_tag(v___x_4897_) == 0)
{
lean_object* v_a_4898_; lean_object* v___y_4900_; lean_object* v_targets_4911_; lean_object* v_size_4912_; uint8_t v___x_4913_; 
v_a_4898_ = lean_ctor_get(v___x_4897_, 0);
lean_inc(v_a_4898_);
lean_dec_ref_known(v___x_4897_, 1);
v_targets_4911_ = lean_ctor_get(v_a_4898_, 9);
lean_inc_ref(v_targets_4911_);
lean_dec(v_a_4898_);
v_size_4912_ = lean_ctor_get(v_targets_4911_, 2);
v___x_4913_ = lean_nat_dec_lt(v_v_4791_, v_size_4912_);
if (v___x_4913_ == 0)
{
lean_object* v___x_4914_; 
lean_dec_ref(v_targets_4911_);
v___x_4914_ = l_outOfBounds___redArg(v___x_4896_);
v___y_4900_ = v___x_4914_;
goto v___jp_4899_;
}
else
{
lean_object* v___x_4915_; 
v___x_4915_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4896_, v_targets_4911_, v_v_4791_);
lean_dec_ref(v_targets_4911_);
v___y_4900_ = v___x_4915_;
goto v___jp_4899_;
}
v___jp_4899_:
{
lean_object* v___x_4901_; 
v___x_4901_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4900_, v___x_4838_, v___f_4834_, v_a_4793_, v_a_4794_, v_a_4795_, v_a_4796_, v_a_4797_, v_a_4798_, v_a_4799_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_);
lean_dec_ref(v___y_4900_);
if (lean_obj_tag(v___x_4901_) == 0)
{
lean_object* v_a_4902_; 
v_a_4902_ = lean_ctor_get(v___x_4901_, 0);
lean_inc(v_a_4902_);
lean_dec_ref_known(v___x_4901_, 1);
v_ts_4864_ = v_a_4902_;
v___y_4865_ = v_a_4793_;
v___y_4866_ = v_a_4794_;
v___y_4867_ = v_a_4795_;
v___y_4868_ = v_a_4796_;
v___y_4869_ = v_a_4797_;
v___y_4870_ = v_a_4798_;
v___y_4871_ = v_a_4799_;
v___y_4872_ = v_a_4800_;
v___y_4873_ = v_a_4801_;
v___y_4874_ = v_a_4802_;
v___y_4875_ = v_a_4803_;
goto v___jp_4863_;
}
else
{
lean_object* v_a_4903_; lean_object* v___x_4905_; uint8_t v_isShared_4906_; uint8_t v_isSharedCheck_4910_; 
lean_dec(v_zero_x3f_4837_);
lean_dec_ref(v___f_4833_);
lean_dec_ref(v_k_4792_);
lean_dec(v_v_4791_);
lean_dec(v_u_4790_);
v_a_4903_ = lean_ctor_get(v___x_4901_, 0);
v_isSharedCheck_4910_ = !lean_is_exclusive(v___x_4901_);
if (v_isSharedCheck_4910_ == 0)
{
v___x_4905_ = v___x_4901_;
v_isShared_4906_ = v_isSharedCheck_4910_;
goto v_resetjp_4904_;
}
else
{
lean_inc(v_a_4903_);
lean_dec(v___x_4901_);
v___x_4905_ = lean_box(0);
v_isShared_4906_ = v_isSharedCheck_4910_;
goto v_resetjp_4904_;
}
v_resetjp_4904_:
{
lean_object* v___x_4908_; 
if (v_isShared_4906_ == 0)
{
v___x_4908_ = v___x_4905_;
goto v_reusejp_4907_;
}
else
{
lean_object* v_reuseFailAlloc_4909_; 
v_reuseFailAlloc_4909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4909_, 0, v_a_4903_);
v___x_4908_ = v_reuseFailAlloc_4909_;
goto v_reusejp_4907_;
}
v_reusejp_4907_:
{
return v___x_4908_;
}
}
}
}
}
else
{
lean_object* v_a_4916_; lean_object* v___x_4918_; uint8_t v_isShared_4919_; uint8_t v_isSharedCheck_4923_; 
lean_dec(v_zero_x3f_4837_);
lean_dec_ref(v___f_4834_);
lean_dec_ref(v___f_4833_);
lean_dec_ref(v_k_4792_);
lean_dec(v_v_4791_);
lean_dec(v_u_4790_);
v_a_4916_ = lean_ctor_get(v___x_4897_, 0);
v_isSharedCheck_4923_ = !lean_is_exclusive(v___x_4897_);
if (v_isSharedCheck_4923_ == 0)
{
v___x_4918_ = v___x_4897_;
v_isShared_4919_ = v_isSharedCheck_4923_;
goto v_resetjp_4917_;
}
else
{
lean_inc(v_a_4916_);
lean_dec(v___x_4897_);
v___x_4918_ = lean_box(0);
v_isShared_4919_ = v_isSharedCheck_4923_;
goto v_resetjp_4917_;
}
v_resetjp_4917_:
{
lean_object* v___x_4921_; 
if (v_isShared_4919_ == 0)
{
v___x_4921_ = v___x_4918_;
goto v_reusejp_4920_;
}
else
{
lean_object* v_reuseFailAlloc_4922_; 
v_reuseFailAlloc_4922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4922_, 0, v_a_4916_);
v___x_4921_ = v_reuseFailAlloc_4922_;
goto v_reusejp_4920_;
}
v_reusejp_4920_:
{
return v___x_4921_;
}
}
}
}
else
{
lean_dec_ref(v___f_4834_);
v_ts_4864_ = v___x_4838_;
v___y_4865_ = v_a_4793_;
v___y_4866_ = v_a_4794_;
v___y_4867_ = v_a_4795_;
v___y_4868_ = v_a_4796_;
v___y_4869_ = v_a_4797_;
v___y_4870_ = v_a_4798_;
v___y_4871_ = v_a_4799_;
v___y_4872_ = v_a_4800_;
v___y_4873_ = v_a_4801_;
v___y_4874_ = v_a_4802_;
v___y_4875_ = v_a_4803_;
goto v___jp_4863_;
}
v___jp_4839_:
{
lean_object* v___x_4853_; 
v___x_4853_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v___y_4852_, v___x_4838_, v___f_4833_, v___y_4841_, v___y_4844_, v___y_4849_, v___y_4845_, v___y_4848_, v___y_4840_, v___y_4842_, v___y_4846_, v___y_4843_, v___y_4850_, v___y_4851_);
lean_dec_ref(v___y_4852_);
if (lean_obj_tag(v___x_4853_) == 0)
{
lean_object* v_a_4854_; 
v_a_4854_ = lean_ctor_get(v___x_4853_, 0);
lean_inc(v_a_4854_);
lean_dec_ref_known(v___x_4853_, 1);
v___y_4806_ = v___y_4847_;
v_ss_4807_ = v_a_4854_;
v___y_4808_ = v___y_4841_;
v___y_4809_ = v___y_4844_;
v___y_4810_ = v___y_4849_;
v___y_4811_ = v___y_4845_;
v___y_4812_ = v___y_4848_;
v___y_4813_ = v___y_4840_;
v___y_4814_ = v___y_4842_;
v___y_4815_ = v___y_4846_;
v___y_4816_ = v___y_4843_;
v___y_4817_ = v___y_4850_;
v___y_4818_ = v___y_4851_;
goto v___jp_4805_;
}
else
{
lean_object* v_a_4855_; lean_object* v___x_4857_; uint8_t v_isShared_4858_; uint8_t v_isSharedCheck_4862_; 
lean_dec_ref(v___y_4847_);
lean_dec_ref(v_k_4792_);
lean_dec(v_v_4791_);
lean_dec(v_u_4790_);
v_a_4855_ = lean_ctor_get(v___x_4853_, 0);
v_isSharedCheck_4862_ = !lean_is_exclusive(v___x_4853_);
if (v_isSharedCheck_4862_ == 0)
{
v___x_4857_ = v___x_4853_;
v_isShared_4858_ = v_isSharedCheck_4862_;
goto v_resetjp_4856_;
}
else
{
lean_inc(v_a_4855_);
lean_dec(v___x_4853_);
v___x_4857_ = lean_box(0);
v_isShared_4858_ = v_isSharedCheck_4862_;
goto v_resetjp_4856_;
}
v_resetjp_4856_:
{
lean_object* v___x_4860_; 
if (v_isShared_4858_ == 0)
{
v___x_4860_ = v___x_4857_;
goto v_reusejp_4859_;
}
else
{
lean_object* v_reuseFailAlloc_4861_; 
v_reuseFailAlloc_4861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4861_, 0, v_a_4855_);
v___x_4860_ = v_reuseFailAlloc_4861_;
goto v_reusejp_4859_;
}
v_reusejp_4859_:
{
return v___x_4860_;
}
}
}
}
v___jp_4863_:
{
lean_object* v___x_4876_; uint8_t v___x_4877_; 
lean_inc(v_u_4790_);
v___x_4876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4876_, 0, v_u_4790_);
v___x_4877_ = l_instBEqOption_beq___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__2(v_zero_x3f_4837_, v___x_4876_);
lean_dec_ref_known(v___x_4876_, 1);
lean_dec(v_zero_x3f_4837_);
if (v___x_4877_ == 0)
{
lean_object* v___x_4878_; lean_object* v___x_4879_; 
v___x_4878_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___closed__1);
v___x_4879_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v___y_4865_, v___y_4866_, v___y_4874_);
if (lean_obj_tag(v___x_4879_) == 0)
{
lean_object* v_a_4880_; lean_object* v_sources_4881_; lean_object* v_size_4882_; uint8_t v___x_4883_; 
v_a_4880_ = lean_ctor_get(v___x_4879_, 0);
lean_inc(v_a_4880_);
lean_dec_ref_known(v___x_4879_, 1);
v_sources_4881_ = lean_ctor_get(v_a_4880_, 8);
lean_inc_ref(v_sources_4881_);
lean_dec(v_a_4880_);
v_size_4882_ = lean_ctor_get(v_sources_4881_, 2);
v___x_4883_ = lean_nat_dec_lt(v_u_4790_, v_size_4882_);
if (v___x_4883_ == 0)
{
lean_object* v___x_4884_; 
lean_dec_ref(v_sources_4881_);
v___x_4884_ = l_outOfBounds___redArg(v___x_4878_);
v___y_4840_ = v___y_4870_;
v___y_4841_ = v___y_4865_;
v___y_4842_ = v___y_4871_;
v___y_4843_ = v___y_4873_;
v___y_4844_ = v___y_4866_;
v___y_4845_ = v___y_4868_;
v___y_4846_ = v___y_4872_;
v___y_4847_ = v_ts_4864_;
v___y_4848_ = v___y_4869_;
v___y_4849_ = v___y_4867_;
v___y_4850_ = v___y_4874_;
v___y_4851_ = v___y_4875_;
v___y_4852_ = v___x_4884_;
goto v___jp_4839_;
}
else
{
lean_object* v___x_4885_; 
v___x_4885_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4878_, v_sources_4881_, v_u_4790_);
lean_dec_ref(v_sources_4881_);
v___y_4840_ = v___y_4870_;
v___y_4841_ = v___y_4865_;
v___y_4842_ = v___y_4871_;
v___y_4843_ = v___y_4873_;
v___y_4844_ = v___y_4866_;
v___y_4845_ = v___y_4868_;
v___y_4846_ = v___y_4872_;
v___y_4847_ = v_ts_4864_;
v___y_4848_ = v___y_4869_;
v___y_4849_ = v___y_4867_;
v___y_4850_ = v___y_4874_;
v___y_4851_ = v___y_4875_;
v___y_4852_ = v___x_4885_;
goto v___jp_4839_;
}
}
else
{
lean_object* v_a_4886_; lean_object* v___x_4888_; uint8_t v_isShared_4889_; uint8_t v_isSharedCheck_4893_; 
lean_dec_ref(v_ts_4864_);
lean_dec_ref(v___f_4833_);
lean_dec_ref(v_k_4792_);
lean_dec(v_v_4791_);
lean_dec(v_u_4790_);
v_a_4886_ = lean_ctor_get(v___x_4879_, 0);
v_isSharedCheck_4893_ = !lean_is_exclusive(v___x_4879_);
if (v_isSharedCheck_4893_ == 0)
{
v___x_4888_ = v___x_4879_;
v_isShared_4889_ = v_isSharedCheck_4893_;
goto v_resetjp_4887_;
}
else
{
lean_inc(v_a_4886_);
lean_dec(v___x_4879_);
v___x_4888_ = lean_box(0);
v_isShared_4889_ = v_isSharedCheck_4893_;
goto v_resetjp_4887_;
}
v_resetjp_4887_:
{
lean_object* v___x_4891_; 
if (v_isShared_4889_ == 0)
{
v___x_4891_ = v___x_4888_;
goto v_reusejp_4890_;
}
else
{
lean_object* v_reuseFailAlloc_4892_; 
v_reuseFailAlloc_4892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4892_, 0, v_a_4886_);
v___x_4891_ = v_reuseFailAlloc_4892_;
goto v_reusejp_4890_;
}
v_reusejp_4890_:
{
return v___x_4891_;
}
}
}
}
else
{
lean_dec_ref(v___f_4833_);
v___y_4806_ = v_ts_4864_;
v_ss_4807_ = v___x_4838_;
v___y_4808_ = v___y_4865_;
v___y_4809_ = v___y_4866_;
v___y_4810_ = v___y_4867_;
v___y_4811_ = v___y_4868_;
v___y_4812_ = v___y_4869_;
v___y_4813_ = v___y_4870_;
v___y_4814_ = v___y_4871_;
v___y_4815_ = v___y_4872_;
v___y_4816_ = v___y_4873_;
v___y_4817_ = v___y_4874_;
v___y_4818_ = v___y_4875_;
goto v___jp_4805_;
}
}
}
else
{
lean_object* v_a_4924_; lean_object* v___x_4926_; uint8_t v_isShared_4927_; uint8_t v_isSharedCheck_4931_; 
lean_dec_ref(v___f_4834_);
lean_dec_ref(v___f_4833_);
lean_dec_ref(v_k_4792_);
lean_dec(v_v_4791_);
lean_dec(v_u_4790_);
v_a_4924_ = lean_ctor_get(v___x_4835_, 0);
v_isSharedCheck_4931_ = !lean_is_exclusive(v___x_4835_);
if (v_isSharedCheck_4931_ == 0)
{
v___x_4926_ = v___x_4835_;
v_isShared_4927_ = v_isSharedCheck_4931_;
goto v_resetjp_4925_;
}
else
{
lean_inc(v_a_4924_);
lean_dec(v___x_4835_);
v___x_4926_ = lean_box(0);
v_isShared_4927_ = v_isSharedCheck_4931_;
goto v_resetjp_4925_;
}
v_resetjp_4925_:
{
lean_object* v___x_4929_; 
if (v_isShared_4927_ == 0)
{
v___x_4929_ = v___x_4926_;
goto v_reusejp_4928_;
}
else
{
lean_object* v_reuseFailAlloc_4930_; 
v_reuseFailAlloc_4930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4930_, 0, v_a_4924_);
v___x_4929_ = v_reuseFailAlloc_4930_;
goto v_reusejp_4928_;
}
v_reusejp_4928_:
{
return v___x_4929_;
}
}
}
v___jp_4805_:
{
lean_object* v___x_4819_; size_t v_sz_4820_; size_t v___x_4821_; lean_object* v___x_4822_; 
v___x_4819_ = lean_box(0);
v_sz_4820_ = lean_array_size(v___y_4806_);
v___x_4821_ = ((size_t)0ULL);
lean_inc(v_u_4790_);
v___x_4822_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__0(v_k_4792_, v_u_4790_, v_v_4791_, v___y_4806_, v_sz_4820_, v___x_4821_, v___x_4819_, v___y_4808_, v___y_4809_, v___y_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_);
if (lean_obj_tag(v___x_4822_) == 0)
{
size_t v_sz_4823_; lean_object* v___x_4824_; 
lean_dec_ref_known(v___x_4822_, 1);
v_sz_4823_ = lean_array_size(v_ss_4807_);
v___x_4824_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__1(v_k_4792_, v_v_4791_, v_u_4790_, v___y_4806_, v_ss_4807_, v_sz_4823_, v___x_4821_, v___x_4819_, v___y_4808_, v___y_4809_, v___y_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_);
lean_dec_ref(v_ss_4807_);
lean_dec_ref(v___y_4806_);
lean_dec(v_u_4790_);
if (lean_obj_tag(v___x_4824_) == 0)
{
lean_object* v___x_4826_; uint8_t v_isShared_4827_; uint8_t v_isSharedCheck_4831_; 
v_isSharedCheck_4831_ = !lean_is_exclusive(v___x_4824_);
if (v_isSharedCheck_4831_ == 0)
{
lean_object* v_unused_4832_; 
v_unused_4832_ = lean_ctor_get(v___x_4824_, 0);
lean_dec(v_unused_4832_);
v___x_4826_ = v___x_4824_;
v_isShared_4827_ = v_isSharedCheck_4831_;
goto v_resetjp_4825_;
}
else
{
lean_dec(v___x_4824_);
v___x_4826_ = lean_box(0);
v_isShared_4827_ = v_isSharedCheck_4831_;
goto v_resetjp_4825_;
}
v_resetjp_4825_:
{
lean_object* v___x_4829_; 
if (v_isShared_4827_ == 0)
{
lean_ctor_set(v___x_4826_, 0, v___x_4819_);
v___x_4829_ = v___x_4826_;
goto v_reusejp_4828_;
}
else
{
lean_object* v_reuseFailAlloc_4830_; 
v_reuseFailAlloc_4830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4830_, 0, v___x_4819_);
v___x_4829_ = v_reuseFailAlloc_4830_;
goto v_reusejp_4828_;
}
v_reusejp_4828_:
{
return v___x_4829_;
}
}
}
else
{
return v___x_4824_;
}
}
else
{
lean_dec_ref(v_ss_4807_);
lean_dec_ref(v___y_4806_);
lean_dec_ref(v_k_4792_);
lean_dec(v_v_4791_);
lean_dec(v_u_4790_);
return v___x_4822_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update___boxed(lean_object* v_u_4932_, lean_object* v_v_4933_, lean_object* v_k_4934_, lean_object* v_a_4935_, lean_object* v_a_4936_, lean_object* v_a_4937_, lean_object* v_a_4938_, lean_object* v_a_4939_, lean_object* v_a_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_, lean_object* v_a_4944_, lean_object* v_a_4945_, lean_object* v_a_4946_){
_start:
{
lean_object* v_res_4947_; 
v_res_4947_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_4932_, v_v_4933_, v_k_4934_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_, v_a_4945_);
lean_dec(v_a_4945_);
lean_dec_ref(v_a_4944_);
lean_dec(v_a_4943_);
lean_dec_ref(v_a_4942_);
lean_dec(v_a_4941_);
lean_dec_ref(v_a_4940_);
lean_dec(v_a_4939_);
lean_dec_ref(v_a_4938_);
lean_dec(v_a_4937_);
lean_dec(v_a_4936_);
lean_dec(v_a_4935_);
return v_res_4947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(lean_object* v_00_u03c3_4948_, lean_object* v_00_u03b2_4949_, lean_object* v_map_4950_, lean_object* v_init_4951_, lean_object* v_f_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_, lean_object* v___y_4955_, lean_object* v___y_4956_, lean_object* v___y_4957_, lean_object* v___y_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_){
_start:
{
lean_object* v___x_4965_; 
v___x_4965_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___redArg(v_map_4950_, v_init_4951_, v_f_4952_, v___y_4953_, v___y_4954_, v___y_4955_, v___y_4956_, v___y_4957_, v___y_4958_, v___y_4959_, v___y_4960_, v___y_4961_, v___y_4962_, v___y_4963_);
return v___x_4965_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_4966_ = _args[0];
lean_object* v_00_u03b2_4967_ = _args[1];
lean_object* v_map_4968_ = _args[2];
lean_object* v_init_4969_ = _args[3];
lean_object* v_f_4970_ = _args[4];
lean_object* v___y_4971_ = _args[5];
lean_object* v___y_4972_ = _args[6];
lean_object* v___y_4973_ = _args[7];
lean_object* v___y_4974_ = _args[8];
lean_object* v___y_4975_ = _args[9];
lean_object* v___y_4976_ = _args[10];
lean_object* v___y_4977_ = _args[11];
lean_object* v___y_4978_ = _args[12];
lean_object* v___y_4979_ = _args[13];
lean_object* v___y_4980_ = _args[14];
lean_object* v___y_4981_ = _args[15];
lean_object* v___y_4982_ = _args[16];
_start:
{
lean_object* v_res_4983_; 
v_res_4983_ = l_Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3(v_00_u03c3_4966_, v_00_u03b2_4967_, v_map_4968_, v_init_4969_, v_f_4970_, v___y_4971_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_);
lean_dec(v___y_4981_);
lean_dec_ref(v___y_4980_);
lean_dec(v___y_4979_);
lean_dec_ref(v___y_4978_);
lean_dec(v___y_4977_);
lean_dec_ref(v___y_4976_);
lean_dec(v___y_4975_);
lean_dec_ref(v___y_4974_);
lean_dec(v___y_4973_);
lean_dec(v___y_4972_);
lean_dec(v___y_4971_);
lean_dec_ref(v_map_4968_);
return v_res_4983_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(lean_object* v_map_4984_, lean_object* v_f_4985_, lean_object* v_init_4986_, lean_object* v___y_4987_, lean_object* v___y_4988_, lean_object* v___y_4989_, lean_object* v___y_4990_, lean_object* v___y_4991_, lean_object* v___y_4992_, lean_object* v___y_4993_, lean_object* v___y_4994_, lean_object* v___y_4995_, lean_object* v___y_4996_, lean_object* v___y_4997_){
_start:
{
lean_object* v___x_4999_; 
v___x_4999_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_4985_, v_map_4984_, v_init_4986_, v___y_4987_, v___y_4988_, v___y_4989_, v___y_4990_, v___y_4991_, v___y_4992_, v___y_4993_, v___y_4994_, v___y_4995_, v___y_4996_, v___y_4997_);
return v___x_4999_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg___boxed(lean_object* v_map_5000_, lean_object* v_f_5001_, lean_object* v_init_5002_, lean_object* v___y_5003_, lean_object* v___y_5004_, lean_object* v___y_5005_, lean_object* v___y_5006_, lean_object* v___y_5007_, lean_object* v___y_5008_, lean_object* v___y_5009_, lean_object* v___y_5010_, lean_object* v___y_5011_, lean_object* v___y_5012_, lean_object* v___y_5013_, lean_object* v___y_5014_){
_start:
{
lean_object* v_res_5015_; 
v_res_5015_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___redArg(v_map_5000_, v_f_5001_, v_init_5002_, v___y_5003_, v___y_5004_, v___y_5005_, v___y_5006_, v___y_5007_, v___y_5008_, v___y_5009_, v___y_5010_, v___y_5011_, v___y_5012_, v___y_5013_);
lean_dec(v___y_5013_);
lean_dec_ref(v___y_5012_);
lean_dec(v___y_5011_);
lean_dec_ref(v___y_5010_);
lean_dec(v___y_5009_);
lean_dec_ref(v___y_5008_);
lean_dec(v___y_5007_);
lean_dec_ref(v___y_5006_);
lean_dec(v___y_5005_);
lean_dec(v___y_5004_);
lean_dec(v___y_5003_);
return v_res_5015_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(lean_object* v_00_u03c3_5016_, lean_object* v_00_u03c3_5017_, lean_object* v_00_u03b2_5018_, lean_object* v_map_5019_, lean_object* v_f_5020_, lean_object* v_init_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_, lean_object* v___y_5024_, lean_object* v___y_5025_, lean_object* v___y_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_){
_start:
{
lean_object* v___x_5034_; 
v___x_5034_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_5020_, v_map_5019_, v_init_5021_, v___y_5022_, v___y_5023_, v___y_5024_, v___y_5025_, v___y_5026_, v___y_5027_, v___y_5028_, v___y_5029_, v___y_5030_, v___y_5031_, v___y_5032_);
return v___x_5034_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_5035_ = _args[0];
lean_object* v_00_u03c3_5036_ = _args[1];
lean_object* v_00_u03b2_5037_ = _args[2];
lean_object* v_map_5038_ = _args[3];
lean_object* v_f_5039_ = _args[4];
lean_object* v_init_5040_ = _args[5];
lean_object* v___y_5041_ = _args[6];
lean_object* v___y_5042_ = _args[7];
lean_object* v___y_5043_ = _args[8];
lean_object* v___y_5044_ = _args[9];
lean_object* v___y_5045_ = _args[10];
lean_object* v___y_5046_ = _args[11];
lean_object* v___y_5047_ = _args[12];
lean_object* v___y_5048_ = _args[13];
lean_object* v___y_5049_ = _args[14];
lean_object* v___y_5050_ = _args[15];
lean_object* v___y_5051_ = _args[16];
lean_object* v___y_5052_ = _args[17];
_start:
{
lean_object* v_res_5053_; 
v_res_5053_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3(v_00_u03c3_5035_, v_00_u03c3_5036_, v_00_u03b2_5037_, v_map_5038_, v_f_5039_, v_init_5040_, v___y_5041_, v___y_5042_, v___y_5043_, v___y_5044_, v___y_5045_, v___y_5046_, v___y_5047_, v___y_5048_, v___y_5049_, v___y_5050_, v___y_5051_);
lean_dec(v___y_5051_);
lean_dec_ref(v___y_5050_);
lean_dec(v___y_5049_);
lean_dec_ref(v___y_5048_);
lean_dec(v___y_5047_);
lean_dec_ref(v___y_5046_);
lean_dec(v___y_5045_);
lean_dec_ref(v___y_5044_);
lean_dec(v___y_5043_);
lean_dec(v___y_5042_);
lean_dec(v___y_5041_);
return v_res_5053_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(lean_object* v_00_u03c3_5054_, lean_object* v_00_u03c3_5055_, lean_object* v_00_u03b1_5056_, lean_object* v_00_u03b2_5057_, lean_object* v_f_5058_, lean_object* v_x_5059_, lean_object* v_x_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_, lean_object* v___y_5068_, lean_object* v___y_5069_, lean_object* v___y_5070_, lean_object* v___y_5071_){
_start:
{
lean_object* v___x_5073_; 
v___x_5073_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___redArg(v_f_5058_, v_x_5059_, v_x_5060_, v___y_5061_, v___y_5062_, v___y_5063_, v___y_5064_, v___y_5065_, v___y_5066_, v___y_5067_, v___y_5068_, v___y_5069_, v___y_5070_, v___y_5071_);
return v___x_5073_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_00_u03c3_5074_ = _args[0];
lean_object* v_00_u03c3_5075_ = _args[1];
lean_object* v_00_u03b1_5076_ = _args[2];
lean_object* v_00_u03b2_5077_ = _args[3];
lean_object* v_f_5078_ = _args[4];
lean_object* v_x_5079_ = _args[5];
lean_object* v_x_5080_ = _args[6];
lean_object* v___y_5081_ = _args[7];
lean_object* v___y_5082_ = _args[8];
lean_object* v___y_5083_ = _args[9];
lean_object* v___y_5084_ = _args[10];
lean_object* v___y_5085_ = _args[11];
lean_object* v___y_5086_ = _args[12];
lean_object* v___y_5087_ = _args[13];
lean_object* v___y_5088_ = _args[14];
lean_object* v___y_5089_ = _args[15];
lean_object* v___y_5090_ = _args[16];
lean_object* v___y_5091_ = _args[17];
lean_object* v___y_5092_ = _args[18];
_start:
{
lean_object* v_res_5093_; 
v_res_5093_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4(v_00_u03c3_5074_, v_00_u03c3_5075_, v_00_u03b1_5076_, v_00_u03b2_5077_, v_f_5078_, v_x_5079_, v_x_5080_, v___y_5081_, v___y_5082_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_, v___y_5091_);
lean_dec(v___y_5091_);
lean_dec_ref(v___y_5090_);
lean_dec(v___y_5089_);
lean_dec_ref(v___y_5088_);
lean_dec(v___y_5087_);
lean_dec_ref(v___y_5086_);
lean_dec(v___y_5085_);
lean_dec_ref(v___y_5084_);
lean_dec(v___y_5083_);
lean_dec(v___y_5082_);
lean_dec(v___y_5081_);
return v_res_5093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(lean_object* v_00_u03b1_5094_, lean_object* v_00_u03b2_5095_, lean_object* v_00_u03c3_5096_, lean_object* v_00_u03c3_5097_, lean_object* v_f_5098_, lean_object* v_as_5099_, size_t v_i_5100_, size_t v_stop_5101_, lean_object* v_b_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_, lean_object* v___y_5105_, lean_object* v___y_5106_, lean_object* v___y_5107_, lean_object* v___y_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_, lean_object* v___y_5111_, lean_object* v___y_5112_, lean_object* v___y_5113_){
_start:
{
lean_object* v___x_5115_; 
v___x_5115_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___redArg(v_f_5098_, v_as_5099_, v_i_5100_, v_stop_5101_, v_b_5102_, v___y_5103_, v___y_5104_, v___y_5105_, v___y_5106_, v___y_5107_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_, v___y_5112_, v___y_5113_);
return v___x_5115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5___boxed(lean_object** _args){
lean_object* v_00_u03b1_5116_ = _args[0];
lean_object* v_00_u03b2_5117_ = _args[1];
lean_object* v_00_u03c3_5118_ = _args[2];
lean_object* v_00_u03c3_5119_ = _args[3];
lean_object* v_f_5120_ = _args[4];
lean_object* v_as_5121_ = _args[5];
lean_object* v_i_5122_ = _args[6];
lean_object* v_stop_5123_ = _args[7];
lean_object* v_b_5124_ = _args[8];
lean_object* v___y_5125_ = _args[9];
lean_object* v___y_5126_ = _args[10];
lean_object* v___y_5127_ = _args[11];
lean_object* v___y_5128_ = _args[12];
lean_object* v___y_5129_ = _args[13];
lean_object* v___y_5130_ = _args[14];
lean_object* v___y_5131_ = _args[15];
lean_object* v___y_5132_ = _args[16];
lean_object* v___y_5133_ = _args[17];
lean_object* v___y_5134_ = _args[18];
lean_object* v___y_5135_ = _args[19];
lean_object* v___y_5136_ = _args[20];
_start:
{
size_t v_i_boxed_5137_; size_t v_stop_boxed_5138_; lean_object* v_res_5139_; 
v_i_boxed_5137_ = lean_unbox_usize(v_i_5122_);
lean_dec(v_i_5122_);
v_stop_boxed_5138_ = lean_unbox_usize(v_stop_5123_);
lean_dec(v_stop_5123_);
v_res_5139_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__5(v_00_u03b1_5116_, v_00_u03b2_5117_, v_00_u03c3_5118_, v_00_u03c3_5119_, v_f_5120_, v_as_5121_, v_i_boxed_5137_, v_stop_boxed_5138_, v_b_5124_, v___y_5125_, v___y_5126_, v___y_5127_, v___y_5128_, v___y_5129_, v___y_5130_, v___y_5131_, v___y_5132_, v___y_5133_, v___y_5134_, v___y_5135_);
lean_dec(v___y_5135_);
lean_dec_ref(v___y_5134_);
lean_dec(v___y_5133_);
lean_dec_ref(v___y_5132_);
lean_dec(v___y_5131_);
lean_dec_ref(v___y_5130_);
lean_dec(v___y_5129_);
lean_dec_ref(v___y_5128_);
lean_dec(v___y_5127_);
lean_dec(v___y_5126_);
lean_dec(v___y_5125_);
lean_dec_ref(v_as_5121_);
return v_res_5139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(lean_object* v_00_u03c3_5140_, lean_object* v_00_u03c3_5141_, lean_object* v_00_u03b1_5142_, lean_object* v_00_u03b2_5143_, lean_object* v_f_5144_, lean_object* v_keys_5145_, lean_object* v_vals_5146_, lean_object* v_heq_5147_, lean_object* v_i_5148_, lean_object* v_acc_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_, lean_object* v___y_5155_, lean_object* v___y_5156_, lean_object* v___y_5157_, lean_object* v___y_5158_, lean_object* v___y_5159_, lean_object* v___y_5160_){
_start:
{
lean_object* v___x_5162_; 
v___x_5162_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___redArg(v_f_5144_, v_keys_5145_, v_vals_5146_, v_i_5148_, v_acc_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_, v___y_5159_, v___y_5160_);
return v___x_5162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6___boxed(lean_object** _args){
lean_object* v_00_u03c3_5163_ = _args[0];
lean_object* v_00_u03c3_5164_ = _args[1];
lean_object* v_00_u03b1_5165_ = _args[2];
lean_object* v_00_u03b2_5166_ = _args[3];
lean_object* v_f_5167_ = _args[4];
lean_object* v_keys_5168_ = _args[5];
lean_object* v_vals_5169_ = _args[6];
lean_object* v_heq_5170_ = _args[7];
lean_object* v_i_5171_ = _args[8];
lean_object* v_acc_5172_ = _args[9];
lean_object* v___y_5173_ = _args[10];
lean_object* v___y_5174_ = _args[11];
lean_object* v___y_5175_ = _args[12];
lean_object* v___y_5176_ = _args[13];
lean_object* v___y_5177_ = _args[14];
lean_object* v___y_5178_ = _args[15];
lean_object* v___y_5179_ = _args[16];
lean_object* v___y_5180_ = _args[17];
lean_object* v___y_5181_ = _args[18];
lean_object* v___y_5182_ = _args[19];
lean_object* v___y_5183_ = _args[20];
lean_object* v___y_5184_ = _args[21];
_start:
{
lean_object* v_res_5185_; 
v_res_5185_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update_spec__3_spec__3_spec__4_spec__6(v_00_u03c3_5163_, v_00_u03c3_5164_, v_00_u03b1_5165_, v_00_u03b2_5166_, v_f_5167_, v_keys_5168_, v_vals_5169_, v_heq_5170_, v_i_5171_, v_acc_5172_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_, v___y_5181_, v___y_5182_, v___y_5183_);
lean_dec(v___y_5183_);
lean_dec_ref(v___y_5182_);
lean_dec(v___y_5181_);
lean_dec_ref(v___y_5180_);
lean_dec(v___y_5179_);
lean_dec_ref(v___y_5178_);
lean_dec(v___y_5177_);
lean_dec_ref(v___y_5176_);
lean_dec(v___y_5175_);
lean_dec(v___y_5174_);
lean_dec(v___y_5173_);
lean_dec_ref(v_vals_5169_);
lean_dec_ref(v_keys_5168_);
return v_res_5185_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_addEdge___closed__2(void){
_start:
{
lean_object* v___x_5192_; lean_object* v___x_5193_; lean_object* v___x_5194_; 
v___x_5192_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_5193_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_5194_ = l_Lean_Name_append(v___x_5193_, v___x_5192_);
return v___x_5194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge(lean_object* v_u_5195_, lean_object* v_v_5196_, lean_object* v_k_5197_, lean_object* v_h_5198_, lean_object* v_a_5199_, lean_object* v_a_5200_, lean_object* v_a_5201_, lean_object* v_a_5202_, lean_object* v_a_5203_, lean_object* v_a_5204_, lean_object* v_a_5205_, lean_object* v_a_5206_, lean_object* v_a_5207_, lean_object* v_a_5208_, lean_object* v_a_5209_){
_start:
{
lean_object* v___y_5212_; lean_object* v___y_5213_; lean_object* v___y_5214_; lean_object* v___y_5215_; lean_object* v___y_5216_; lean_object* v___y_5217_; lean_object* v___y_5218_; lean_object* v___y_5219_; lean_object* v___y_5220_; lean_object* v___y_5221_; lean_object* v___y_5222_; lean_object* v___y_5250_; lean_object* v___y_5251_; lean_object* v___y_5252_; lean_object* v___y_5253_; lean_object* v___y_5254_; lean_object* v___y_5255_; lean_object* v___y_5256_; lean_object* v___y_5257_; lean_object* v___y_5258_; lean_object* v___y_5259_; lean_object* v___y_5260_; lean_object* v___x_5287_; 
v___x_5287_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_5200_);
if (lean_obj_tag(v___x_5287_) == 0)
{
lean_object* v_a_5288_; lean_object* v___x_5290_; uint8_t v_isShared_5291_; uint8_t v_isSharedCheck_5365_; 
v_a_5288_ = lean_ctor_get(v___x_5287_, 0);
v_isSharedCheck_5365_ = !lean_is_exclusive(v___x_5287_);
if (v_isSharedCheck_5365_ == 0)
{
v___x_5290_ = v___x_5287_;
v_isShared_5291_ = v_isSharedCheck_5365_;
goto v_resetjp_5289_;
}
else
{
lean_inc(v_a_5288_);
lean_dec(v___x_5287_);
v___x_5290_ = lean_box(0);
v_isShared_5291_ = v_isSharedCheck_5365_;
goto v_resetjp_5289_;
}
v_resetjp_5289_:
{
uint8_t v___x_5292_; 
v___x_5292_ = lean_unbox(v_a_5288_);
lean_dec(v_a_5288_);
if (v___x_5292_ == 0)
{
uint8_t v___x_5293_; 
lean_del_object(v___x_5290_);
v___x_5293_ = lean_nat_dec_eq(v_u_5195_, v_v_5196_);
if (v___x_5293_ == 0)
{
lean_object* v_toCold_5294_; lean_object* v_options_5295_; uint8_t v_hasTrace_5296_; 
v_toCold_5294_ = lean_ctor_get(v_a_5208_, 0);
v_options_5295_ = lean_ctor_get(v_toCold_5294_, 2);
v_hasTrace_5296_ = lean_ctor_get_uint8(v_options_5295_, sizeof(void*)*1);
if (v_hasTrace_5296_ == 0)
{
v___y_5250_ = v_a_5199_;
v___y_5251_ = v_a_5200_;
v___y_5252_ = v_a_5201_;
v___y_5253_ = v_a_5202_;
v___y_5254_ = v_a_5203_;
v___y_5255_ = v_a_5204_;
v___y_5256_ = v_a_5205_;
v___y_5257_ = v_a_5206_;
v___y_5258_ = v_a_5207_;
v___y_5259_ = v_a_5208_;
v___y_5260_ = v_a_5209_;
goto v___jp_5249_;
}
else
{
lean_object* v_inheritedTraceOptions_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; uint8_t v___x_5300_; 
v_inheritedTraceOptions_5297_ = lean_ctor_get(v_toCold_5294_, 11);
v___x_5298_ = ((lean_object*)(l_Lean_Meta_Grind_Order_addEdge___closed__1));
v___x_5299_ = lean_obj_once(&l_Lean_Meta_Grind_Order_addEdge___closed__2, &l_Lean_Meta_Grind_Order_addEdge___closed__2_once, _init_l_Lean_Meta_Grind_Order_addEdge___closed__2);
v___x_5300_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5297_, v_options_5295_, v___x_5299_);
if (v___x_5300_ == 0)
{
v___y_5250_ = v_a_5199_;
v___y_5251_ = v_a_5200_;
v___y_5252_ = v_a_5201_;
v___y_5253_ = v_a_5202_;
v___y_5254_ = v_a_5203_;
v___y_5255_ = v_a_5204_;
v___y_5256_ = v_a_5205_;
v___y_5257_ = v_a_5206_;
v___y_5258_ = v_a_5207_;
v___y_5259_ = v_a_5208_;
v___y_5260_ = v_a_5209_;
goto v___jp_5249_;
}
else
{
lean_object* v___x_5301_; 
v___x_5301_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5195_, v_a_5199_, v_a_5200_, v_a_5208_);
if (lean_obj_tag(v___x_5301_) == 0)
{
lean_object* v_a_5302_; lean_object* v___x_5303_; 
v_a_5302_ = lean_ctor_get(v___x_5301_, 0);
lean_inc(v_a_5302_);
lean_dec_ref_known(v___x_5301_, 1);
v___x_5303_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5196_, v_a_5199_, v_a_5200_, v_a_5208_);
if (lean_obj_tag(v___x_5303_) == 0)
{
lean_object* v_a_5304_; lean_object* v_k_5305_; uint8_t v_strict_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; lean_object* v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5312_; lean_object* v___y_5314_; 
v_a_5304_ = lean_ctor_get(v___x_5303_, 0);
lean_inc(v_a_5304_);
lean_dec_ref_known(v___x_5303_, 1);
v_k_5305_ = lean_ctor_get(v_k_5197_, 0);
v_strict_5306_ = lean_ctor_get_uint8(v_k_5197_, sizeof(void*)*1);
v___x_5307_ = l_Lean_MessageData_ofExpr(v_a_5302_);
v___x_5308_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__4);
v___x_5309_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5309_, 0, v___x_5307_);
lean_ctor_set(v___x_5309_, 1, v___x_5308_);
v___x_5310_ = l_Lean_MessageData_ofExpr(v_a_5304_);
v___x_5311_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5311_, 0, v___x_5309_);
lean_ctor_set(v___x_5311_, 1, v___x_5310_);
v___x_5312_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5312_, 0, v___x_5311_);
lean_ctor_set(v___x_5312_, 1, v___x_5308_);
if (v_strict_5306_ == 0)
{
lean_object* v___x_5319_; 
v___x_5319_ = l_Int_repr(v_k_5305_);
v___y_5314_ = v___x_5319_;
goto v___jp_5313_;
}
else
{
lean_object* v___x_5320_; lean_object* v___x_5321_; lean_object* v___x_5322_; 
v___x_5320_ = l_Int_repr(v_k_5305_);
v___x_5321_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkEqTrue___closed__5));
v___x_5322_ = lean_string_append(v___x_5320_, v___x_5321_);
v___y_5314_ = v___x_5322_;
goto v___jp_5313_;
}
v___jp_5313_:
{
lean_object* v___x_5315_; lean_object* v___x_5316_; lean_object* v___x_5317_; lean_object* v___x_5318_; 
v___x_5315_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5315_, 0, v___y_5314_);
v___x_5316_ = l_Lean_MessageData_ofFormat(v___x_5315_);
v___x_5317_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5317_, 0, v___x_5312_);
lean_ctor_set(v___x_5317_, 1, v___x_5316_);
v___x_5318_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_5298_, v___x_5317_, v_a_5206_, v_a_5207_, v_a_5208_, v_a_5209_);
if (lean_obj_tag(v___x_5318_) == 0)
{
lean_dec_ref_known(v___x_5318_, 1);
v___y_5250_ = v_a_5199_;
v___y_5251_ = v_a_5200_;
v___y_5252_ = v_a_5201_;
v___y_5253_ = v_a_5202_;
v___y_5254_ = v_a_5203_;
v___y_5255_ = v_a_5204_;
v___y_5256_ = v_a_5205_;
v___y_5257_ = v_a_5206_;
v___y_5258_ = v_a_5207_;
v___y_5259_ = v_a_5208_;
v___y_5260_ = v_a_5209_;
goto v___jp_5249_;
}
else
{
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
return v___x_5318_;
}
}
}
else
{
lean_object* v_a_5323_; lean_object* v___x_5325_; uint8_t v_isShared_5326_; uint8_t v_isSharedCheck_5330_; 
lean_dec(v_a_5302_);
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
v_a_5323_ = lean_ctor_get(v___x_5303_, 0);
v_isSharedCheck_5330_ = !lean_is_exclusive(v___x_5303_);
if (v_isSharedCheck_5330_ == 0)
{
v___x_5325_ = v___x_5303_;
v_isShared_5326_ = v_isSharedCheck_5330_;
goto v_resetjp_5324_;
}
else
{
lean_inc(v_a_5323_);
lean_dec(v___x_5303_);
v___x_5325_ = lean_box(0);
v_isShared_5326_ = v_isSharedCheck_5330_;
goto v_resetjp_5324_;
}
v_resetjp_5324_:
{
lean_object* v___x_5328_; 
if (v_isShared_5326_ == 0)
{
v___x_5328_ = v___x_5325_;
goto v_reusejp_5327_;
}
else
{
lean_object* v_reuseFailAlloc_5329_; 
v_reuseFailAlloc_5329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5329_, 0, v_a_5323_);
v___x_5328_ = v_reuseFailAlloc_5329_;
goto v_reusejp_5327_;
}
v_reusejp_5327_:
{
return v___x_5328_;
}
}
}
}
else
{
lean_object* v_a_5331_; lean_object* v___x_5333_; uint8_t v_isShared_5334_; uint8_t v_isSharedCheck_5338_; 
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
v_a_5331_ = lean_ctor_get(v___x_5301_, 0);
v_isSharedCheck_5338_ = !lean_is_exclusive(v___x_5301_);
if (v_isSharedCheck_5338_ == 0)
{
v___x_5333_ = v___x_5301_;
v_isShared_5334_ = v_isSharedCheck_5338_;
goto v_resetjp_5332_;
}
else
{
lean_inc(v_a_5331_);
lean_dec(v___x_5301_);
v___x_5333_ = lean_box(0);
v_isShared_5334_ = v_isSharedCheck_5338_;
goto v_resetjp_5332_;
}
v_resetjp_5332_:
{
lean_object* v___x_5336_; 
if (v_isShared_5334_ == 0)
{
v___x_5336_ = v___x_5333_;
goto v_reusejp_5335_;
}
else
{
lean_object* v_reuseFailAlloc_5337_; 
v_reuseFailAlloc_5337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5337_, 0, v_a_5331_);
v___x_5336_ = v_reuseFailAlloc_5337_;
goto v_reusejp_5335_;
}
v_reusejp_5335_:
{
return v___x_5336_;
}
}
}
}
}
}
else
{
uint8_t v___x_5339_; 
lean_dec(v_v_5196_);
v___x_5339_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v_k_5197_);
if (v___x_5339_ == 0)
{
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_u_5195_);
goto v___jp_5284_;
}
else
{
lean_object* v___x_5340_; 
v___x_5340_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5195_, v_a_5199_, v_a_5200_, v_a_5208_);
lean_dec(v_u_5195_);
if (lean_obj_tag(v___x_5340_) == 0)
{
lean_object* v_a_5341_; lean_object* v___x_5342_; 
v_a_5341_ = lean_ctor_get(v___x_5340_, 0);
lean_inc(v_a_5341_);
lean_dec_ref_known(v___x_5340_, 1);
v___x_5342_ = l_Lean_Meta_Grind_Order_mkSelfUnsatProof(v_a_5341_, v_k_5197_, v_h_5198_, v_a_5199_, v_a_5200_, v_a_5201_, v_a_5202_, v_a_5203_, v_a_5204_, v_a_5205_, v_a_5206_, v_a_5207_, v_a_5208_, v_a_5209_);
lean_dec_ref(v_k_5197_);
if (lean_obj_tag(v___x_5342_) == 0)
{
lean_object* v_a_5343_; lean_object* v___x_5344_; 
v_a_5343_ = lean_ctor_get(v___x_5342_, 0);
lean_inc(v_a_5343_);
lean_dec_ref_known(v___x_5342_, 1);
v___x_5344_ = l_Lean_Meta_Grind_closeGoal(v_a_5343_, v_a_5200_, v_a_5201_, v_a_5202_, v_a_5203_, v_a_5204_, v_a_5205_, v_a_5206_, v_a_5207_, v_a_5208_, v_a_5209_);
if (lean_obj_tag(v___x_5344_) == 0)
{
lean_dec_ref_known(v___x_5344_, 1);
goto v___jp_5284_;
}
else
{
return v___x_5344_;
}
}
else
{
lean_object* v_a_5345_; lean_object* v___x_5347_; uint8_t v_isShared_5348_; uint8_t v_isSharedCheck_5352_; 
v_a_5345_ = lean_ctor_get(v___x_5342_, 0);
v_isSharedCheck_5352_ = !lean_is_exclusive(v___x_5342_);
if (v_isSharedCheck_5352_ == 0)
{
v___x_5347_ = v___x_5342_;
v_isShared_5348_ = v_isSharedCheck_5352_;
goto v_resetjp_5346_;
}
else
{
lean_inc(v_a_5345_);
lean_dec(v___x_5342_);
v___x_5347_ = lean_box(0);
v_isShared_5348_ = v_isSharedCheck_5352_;
goto v_resetjp_5346_;
}
v_resetjp_5346_:
{
lean_object* v___x_5350_; 
if (v_isShared_5348_ == 0)
{
v___x_5350_ = v___x_5347_;
goto v_reusejp_5349_;
}
else
{
lean_object* v_reuseFailAlloc_5351_; 
v_reuseFailAlloc_5351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5351_, 0, v_a_5345_);
v___x_5350_ = v_reuseFailAlloc_5351_;
goto v_reusejp_5349_;
}
v_reusejp_5349_:
{
return v___x_5350_;
}
}
}
}
else
{
lean_object* v_a_5353_; lean_object* v___x_5355_; uint8_t v_isShared_5356_; uint8_t v_isSharedCheck_5360_; 
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
v_a_5353_ = lean_ctor_get(v___x_5340_, 0);
v_isSharedCheck_5360_ = !lean_is_exclusive(v___x_5340_);
if (v_isSharedCheck_5360_ == 0)
{
v___x_5355_ = v___x_5340_;
v_isShared_5356_ = v_isSharedCheck_5360_;
goto v_resetjp_5354_;
}
else
{
lean_inc(v_a_5353_);
lean_dec(v___x_5340_);
v___x_5355_ = lean_box(0);
v_isShared_5356_ = v_isSharedCheck_5360_;
goto v_resetjp_5354_;
}
v_resetjp_5354_:
{
lean_object* v___x_5358_; 
if (v_isShared_5356_ == 0)
{
v___x_5358_ = v___x_5355_;
goto v_reusejp_5357_;
}
else
{
lean_object* v_reuseFailAlloc_5359_; 
v_reuseFailAlloc_5359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5359_, 0, v_a_5353_);
v___x_5358_ = v_reuseFailAlloc_5359_;
goto v_reusejp_5357_;
}
v_reusejp_5357_:
{
return v___x_5358_;
}
}
}
}
}
}
else
{
lean_object* v___x_5361_; lean_object* v___x_5363_; 
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
v___x_5361_ = lean_box(0);
if (v_isShared_5291_ == 0)
{
lean_ctor_set(v___x_5290_, 0, v___x_5361_);
v___x_5363_ = v___x_5290_;
goto v_reusejp_5362_;
}
else
{
lean_object* v_reuseFailAlloc_5364_; 
v_reuseFailAlloc_5364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5364_, 0, v___x_5361_);
v___x_5363_ = v_reuseFailAlloc_5364_;
goto v_reusejp_5362_;
}
v_reusejp_5362_:
{
return v___x_5363_;
}
}
}
}
else
{
lean_object* v_a_5366_; lean_object* v___x_5368_; uint8_t v_isShared_5369_; uint8_t v_isSharedCheck_5373_; 
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
v_a_5366_ = lean_ctor_get(v___x_5287_, 0);
v_isSharedCheck_5373_ = !lean_is_exclusive(v___x_5287_);
if (v_isSharedCheck_5373_ == 0)
{
v___x_5368_ = v___x_5287_;
v_isShared_5369_ = v_isSharedCheck_5373_;
goto v_resetjp_5367_;
}
else
{
lean_inc(v_a_5366_);
lean_dec(v___x_5287_);
v___x_5368_ = lean_box(0);
v_isShared_5369_ = v_isSharedCheck_5373_;
goto v_resetjp_5367_;
}
v_resetjp_5367_:
{
lean_object* v___x_5371_; 
if (v_isShared_5369_ == 0)
{
v___x_5371_ = v___x_5368_;
goto v_reusejp_5370_;
}
else
{
lean_object* v_reuseFailAlloc_5372_; 
v_reuseFailAlloc_5372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5372_, 0, v_a_5366_);
v___x_5371_ = v_reuseFailAlloc_5372_;
goto v_reusejp_5370_;
}
v_reusejp_5370_:
{
return v___x_5371_;
}
}
}
v___jp_5211_:
{
lean_object* v___x_5223_; 
v___x_5223_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_isShorter___redArg(v_u_5195_, v_v_5196_, v_k_5197_, v___y_5212_, v___y_5213_, v___y_5221_);
if (lean_obj_tag(v___x_5223_) == 0)
{
lean_object* v_a_5224_; lean_object* v___x_5226_; uint8_t v_isShared_5227_; uint8_t v_isSharedCheck_5240_; 
v_a_5224_ = lean_ctor_get(v___x_5223_, 0);
v_isSharedCheck_5240_ = !lean_is_exclusive(v___x_5223_);
if (v_isSharedCheck_5240_ == 0)
{
v___x_5226_ = v___x_5223_;
v_isShared_5227_ = v_isSharedCheck_5240_;
goto v_resetjp_5225_;
}
else
{
lean_inc(v_a_5224_);
lean_dec(v___x_5223_);
v___x_5226_ = lean_box(0);
v_isShared_5227_ = v_isSharedCheck_5240_;
goto v_resetjp_5225_;
}
v_resetjp_5225_:
{
uint8_t v___x_5228_; 
v___x_5228_ = lean_unbox(v_a_5224_);
lean_dec(v_a_5224_);
if (v___x_5228_ == 0)
{
lean_object* v___x_5229_; lean_object* v___x_5231_; 
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
v___x_5229_ = lean_box(0);
if (v_isShared_5227_ == 0)
{
lean_ctor_set(v___x_5226_, 0, v___x_5229_);
v___x_5231_ = v___x_5226_;
goto v_reusejp_5230_;
}
else
{
lean_object* v_reuseFailAlloc_5232_; 
v_reuseFailAlloc_5232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5232_, 0, v___x_5229_);
v___x_5231_ = v_reuseFailAlloc_5232_;
goto v_reusejp_5230_;
}
v_reusejp_5230_:
{
return v___x_5231_;
}
}
else
{
lean_object* v___x_5233_; 
lean_del_object(v___x_5226_);
lean_inc_ref(v_k_5197_);
lean_inc(v_v_5196_);
lean_inc(v_u_5195_);
v___x_5233_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setDist___redArg(v_u_5195_, v_v_5196_, v_k_5197_, v___y_5212_, v___y_5213_);
if (lean_obj_tag(v___x_5233_) == 0)
{
lean_object* v___x_5234_; lean_object* v___x_5235_; 
lean_dec_ref_known(v___x_5233_, 1);
lean_inc_ref(v_k_5197_);
lean_inc_n(v_u_5195_, 2);
v___x_5234_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5234_, 0, v_u_5195_);
lean_ctor_set(v___x_5234_, 1, v_k_5197_);
lean_ctor_set(v___x_5234_, 2, v_h_5198_);
lean_inc(v_v_5196_);
v___x_5235_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setProof___redArg(v_u_5195_, v_v_5196_, v___x_5234_, v___y_5212_, v___y_5213_);
if (lean_obj_tag(v___x_5235_) == 0)
{
lean_object* v___x_5236_; 
lean_dec_ref_known(v___x_5235_, 1);
lean_inc(v_v_5196_);
lean_inc(v_u_5195_);
v___x_5236_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagate(v_u_5195_, v_v_5196_, v_k_5197_, v___y_5212_, v___y_5213_, v___y_5214_, v___y_5215_, v___y_5216_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_);
if (lean_obj_tag(v___x_5236_) == 0)
{
lean_object* v___x_5237_; 
lean_dec_ref_known(v___x_5236_, 1);
lean_inc_ref(v_k_5197_);
lean_inc(v_v_5196_);
lean_inc(v_u_5195_);
v___x_5237_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkToPropagateViaZero(v_u_5195_, v_v_5196_, v_k_5197_, v___y_5212_, v___y_5213_, v___y_5214_, v___y_5215_, v___y_5216_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_);
if (lean_obj_tag(v___x_5237_) == 0)
{
lean_object* v___x_5238_; 
lean_dec_ref_known(v___x_5237_, 1);
v___x_5238_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_addEdge_update(v_u_5195_, v_v_5196_, v_k_5197_, v___y_5212_, v___y_5213_, v___y_5214_, v___y_5215_, v___y_5216_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_);
if (lean_obj_tag(v___x_5238_) == 0)
{
lean_object* v___x_5239_; 
lean_dec_ref_known(v___x_5238_, 1);
v___x_5239_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagatePending(v___y_5212_, v___y_5213_, v___y_5214_, v___y_5215_, v___y_5216_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_);
return v___x_5239_;
}
else
{
return v___x_5238_;
}
}
else
{
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
return v___x_5237_;
}
}
else
{
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
return v___x_5236_;
}
}
else
{
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
return v___x_5235_;
}
}
else
{
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
return v___x_5233_;
}
}
}
}
else
{
lean_object* v_a_5241_; lean_object* v___x_5243_; uint8_t v_isShared_5244_; uint8_t v_isSharedCheck_5248_; 
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
v_a_5241_ = lean_ctor_get(v___x_5223_, 0);
v_isSharedCheck_5248_ = !lean_is_exclusive(v___x_5223_);
if (v_isSharedCheck_5248_ == 0)
{
v___x_5243_ = v___x_5223_;
v_isShared_5244_ = v_isSharedCheck_5248_;
goto v_resetjp_5242_;
}
else
{
lean_inc(v_a_5241_);
lean_dec(v___x_5223_);
v___x_5243_ = lean_box(0);
v_isShared_5244_ = v_isSharedCheck_5248_;
goto v_resetjp_5242_;
}
v_resetjp_5242_:
{
lean_object* v___x_5246_; 
if (v_isShared_5244_ == 0)
{
v___x_5246_ = v___x_5243_;
goto v_reusejp_5245_;
}
else
{
lean_object* v_reuseFailAlloc_5247_; 
v_reuseFailAlloc_5247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5247_, 0, v_a_5241_);
v___x_5246_ = v_reuseFailAlloc_5247_;
goto v_reusejp_5245_;
}
v_reusejp_5245_:
{
return v___x_5246_;
}
}
}
}
v___jp_5249_:
{
lean_object* v___x_5261_; 
v___x_5261_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_v_5196_, v_u_5195_, v___y_5250_, v___y_5251_, v___y_5259_);
if (lean_obj_tag(v___x_5261_) == 0)
{
lean_object* v_a_5262_; 
v_a_5262_ = lean_ctor_get(v___x_5261_, 0);
lean_inc(v_a_5262_);
lean_dec_ref_known(v___x_5261_, 1);
if (lean_obj_tag(v_a_5262_) == 1)
{
lean_object* v_val_5263_; lean_object* v___x_5264_; uint8_t v___x_5265_; 
v_val_5263_ = lean_ctor_get(v_a_5262_, 0);
lean_inc_n(v_val_5263_, 2);
lean_dec_ref_known(v_a_5262_, 1);
v___x_5264_ = l_Lean_Meta_Grind_Order_Weight_add(v_k_5197_, v_val_5263_);
v___x_5265_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v___x_5264_);
lean_dec_ref(v___x_5264_);
if (v___x_5265_ == 0)
{
lean_dec(v_val_5263_);
v___y_5212_ = v___y_5250_;
v___y_5213_ = v___y_5251_;
v___y_5214_ = v___y_5252_;
v___y_5215_ = v___y_5253_;
v___y_5216_ = v___y_5254_;
v___y_5217_ = v___y_5255_;
v___y_5218_ = v___y_5256_;
v___y_5219_ = v___y_5257_;
v___y_5220_ = v___y_5258_;
v___y_5221_ = v___y_5259_;
v___y_5222_ = v___y_5260_;
goto v___jp_5211_;
}
else
{
lean_object* v___x_5266_; 
v___x_5266_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_setUnsat(v_u_5195_, v_v_5196_, v_k_5197_, v_h_5198_, v_val_5263_, v___y_5250_, v___y_5251_, v___y_5252_, v___y_5253_, v___y_5254_, v___y_5255_, v___y_5256_, v___y_5257_, v___y_5258_, v___y_5259_, v___y_5260_);
lean_dec(v_val_5263_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
if (lean_obj_tag(v___x_5266_) == 0)
{
lean_object* v___x_5268_; uint8_t v_isShared_5269_; uint8_t v_isSharedCheck_5274_; 
v_isSharedCheck_5274_ = !lean_is_exclusive(v___x_5266_);
if (v_isSharedCheck_5274_ == 0)
{
lean_object* v_unused_5275_; 
v_unused_5275_ = lean_ctor_get(v___x_5266_, 0);
lean_dec(v_unused_5275_);
v___x_5268_ = v___x_5266_;
v_isShared_5269_ = v_isSharedCheck_5274_;
goto v_resetjp_5267_;
}
else
{
lean_dec(v___x_5266_);
v___x_5268_ = lean_box(0);
v_isShared_5269_ = v_isSharedCheck_5274_;
goto v_resetjp_5267_;
}
v_resetjp_5267_:
{
lean_object* v___x_5270_; lean_object* v___x_5272_; 
v___x_5270_ = lean_box(0);
if (v_isShared_5269_ == 0)
{
lean_ctor_set(v___x_5268_, 0, v___x_5270_);
v___x_5272_ = v___x_5268_;
goto v_reusejp_5271_;
}
else
{
lean_object* v_reuseFailAlloc_5273_; 
v_reuseFailAlloc_5273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5273_, 0, v___x_5270_);
v___x_5272_ = v_reuseFailAlloc_5273_;
goto v_reusejp_5271_;
}
v_reusejp_5271_:
{
return v___x_5272_;
}
}
}
else
{
return v___x_5266_;
}
}
}
else
{
lean_dec(v_a_5262_);
v___y_5212_ = v___y_5250_;
v___y_5213_ = v___y_5251_;
v___y_5214_ = v___y_5252_;
v___y_5215_ = v___y_5253_;
v___y_5216_ = v___y_5254_;
v___y_5217_ = v___y_5255_;
v___y_5218_ = v___y_5256_;
v___y_5219_ = v___y_5257_;
v___y_5220_ = v___y_5258_;
v___y_5221_ = v___y_5259_;
v___y_5222_ = v___y_5260_;
goto v___jp_5211_;
}
}
else
{
lean_object* v_a_5276_; lean_object* v___x_5278_; uint8_t v_isShared_5279_; uint8_t v_isSharedCheck_5283_; 
lean_dec_ref(v_h_5198_);
lean_dec_ref(v_k_5197_);
lean_dec(v_v_5196_);
lean_dec(v_u_5195_);
v_a_5276_ = lean_ctor_get(v___x_5261_, 0);
v_isSharedCheck_5283_ = !lean_is_exclusive(v___x_5261_);
if (v_isSharedCheck_5283_ == 0)
{
v___x_5278_ = v___x_5261_;
v_isShared_5279_ = v_isSharedCheck_5283_;
goto v_resetjp_5277_;
}
else
{
lean_inc(v_a_5276_);
lean_dec(v___x_5261_);
v___x_5278_ = lean_box(0);
v_isShared_5279_ = v_isSharedCheck_5283_;
goto v_resetjp_5277_;
}
v_resetjp_5277_:
{
lean_object* v___x_5281_; 
if (v_isShared_5279_ == 0)
{
v___x_5281_ = v___x_5278_;
goto v_reusejp_5280_;
}
else
{
lean_object* v_reuseFailAlloc_5282_; 
v_reuseFailAlloc_5282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5282_, 0, v_a_5276_);
v___x_5281_ = v_reuseFailAlloc_5282_;
goto v_reusejp_5280_;
}
v_reusejp_5280_:
{
return v___x_5281_;
}
}
}
}
v___jp_5284_:
{
lean_object* v___x_5285_; lean_object* v___x_5286_; 
v___x_5285_ = lean_box(0);
v___x_5286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5286_, 0, v___x_5285_);
return v___x_5286_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_addEdge___boxed(lean_object* v_u_5374_, lean_object* v_v_5375_, lean_object* v_k_5376_, lean_object* v_h_5377_, lean_object* v_a_5378_, lean_object* v_a_5379_, lean_object* v_a_5380_, lean_object* v_a_5381_, lean_object* v_a_5382_, lean_object* v_a_5383_, lean_object* v_a_5384_, lean_object* v_a_5385_, lean_object* v_a_5386_, lean_object* v_a_5387_, lean_object* v_a_5388_, lean_object* v_a_5389_){
_start:
{
lean_object* v_res_5390_; 
v_res_5390_ = l_Lean_Meta_Grind_Order_addEdge(v_u_5374_, v_v_5375_, v_k_5376_, v_h_5377_, v_a_5378_, v_a_5379_, v_a_5380_, v_a_5381_, v_a_5382_, v_a_5383_, v_a_5384_, v_a_5385_, v_a_5386_, v_a_5387_, v_a_5388_);
lean_dec(v_a_5388_);
lean_dec_ref(v_a_5387_);
lean_dec(v_a_5386_);
lean_dec_ref(v_a_5385_);
lean_dec(v_a_5384_);
lean_dec_ref(v_a_5383_);
lean_dec(v_a_5382_);
lean_dec_ref(v_a_5381_);
lean_dec(v_a_5380_);
lean_dec(v_a_5379_);
lean_dec(v_a_5378_);
return v_res_5390_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2(void){
_start:
{
lean_object* v___x_5397_; lean_object* v___x_5398_; lean_object* v___x_5399_; 
v___x_5397_ = lean_box(0);
v___x_5398_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__1));
v___x_5399_ = l_Lean_mkConst(v___x_5398_, v___x_5397_);
return v___x_5399_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5(void){
_start:
{
lean_object* v_cls_5405_; lean_object* v___x_5406_; lean_object* v___x_5407_; 
v_cls_5405_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5406_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate___closed__6));
v___x_5407_ = l_Lean_Name_append(v___x_5406_, v_cls_5405_);
return v___x_5407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(lean_object* v_c_5408_, lean_object* v_e_5409_, lean_object* v_he_5410_, lean_object* v_a_5411_, lean_object* v_a_5412_, lean_object* v_a_5413_, lean_object* v_a_5414_, lean_object* v_a_5415_, lean_object* v_a_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_, lean_object* v_a_5419_, lean_object* v_a_5420_, lean_object* v_a_5421_){
_start:
{
lean_object* v___y_5424_; lean_object* v___y_5425_; lean_object* v___y_5426_; lean_object* v___y_5427_; lean_object* v___y_5428_; lean_object* v___y_5429_; lean_object* v___y_5430_; lean_object* v___y_5431_; lean_object* v___y_5432_; lean_object* v___y_5433_; lean_object* v___y_5434_; lean_object* v___y_5435_; lean_object* v___y_5436_; lean_object* v___y_5437_; lean_object* v___y_5438_; uint8_t v___y_5439_; lean_object* v_h_5443_; lean_object* v___y_5444_; lean_object* v___y_5445_; lean_object* v___y_5446_; lean_object* v___y_5447_; lean_object* v___y_5448_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5454_; lean_object* v___y_5465_; lean_object* v___y_5466_; lean_object* v___y_5467_; lean_object* v___y_5468_; lean_object* v___y_5469_; lean_object* v___y_5470_; lean_object* v___y_5471_; lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v___y_5474_; lean_object* v___y_5475_; lean_object* v_toCold_5483_; lean_object* v_options_5484_; uint8_t v_hasTrace_5485_; 
v_toCold_5483_ = lean_ctor_get(v_a_5420_, 0);
v_options_5484_ = lean_ctor_get(v_toCold_5483_, 2);
v_hasTrace_5485_ = lean_ctor_get_uint8(v_options_5484_, sizeof(void*)*1);
if (v_hasTrace_5485_ == 0)
{
v___y_5465_ = v_a_5411_;
v___y_5466_ = v_a_5412_;
v___y_5467_ = v_a_5413_;
v___y_5468_ = v_a_5414_;
v___y_5469_ = v_a_5415_;
v___y_5470_ = v_a_5416_;
v___y_5471_ = v_a_5417_;
v___y_5472_ = v_a_5418_;
v___y_5473_ = v_a_5419_;
v___y_5474_ = v_a_5420_;
v___y_5475_ = v_a_5421_;
goto v___jp_5464_;
}
else
{
lean_object* v_inheritedTraceOptions_5486_; lean_object* v_cls_5487_; lean_object* v___x_5488_; uint8_t v___x_5489_; 
v_inheritedTraceOptions_5486_ = lean_ctor_get(v_toCold_5483_, 11);
v_cls_5487_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_5488_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_5489_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5486_, v_options_5484_, v___x_5488_);
if (v___x_5489_ == 0)
{
v___y_5465_ = v_a_5411_;
v___y_5466_ = v_a_5412_;
v___y_5467_ = v_a_5413_;
v___y_5468_ = v_a_5414_;
v___y_5469_ = v_a_5415_;
v___y_5470_ = v_a_5416_;
v___y_5471_ = v_a_5417_;
v___y_5472_ = v_a_5418_;
v___y_5473_ = v_a_5419_;
v___y_5474_ = v_a_5420_;
v___y_5475_ = v_a_5421_;
goto v___jp_5464_;
}
else
{
lean_object* v___x_5490_; 
v___x_5490_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_5408_, v_a_5411_, v_a_5412_, v_a_5420_);
if (lean_obj_tag(v___x_5490_) == 0)
{
lean_object* v_a_5491_; lean_object* v___x_5492_; 
v_a_5491_ = lean_ctor_get(v___x_5490_, 0);
lean_inc(v_a_5491_);
lean_dec_ref_known(v___x_5490_, 1);
v___x_5492_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v_cls_5487_, v_a_5491_, v_a_5418_, v_a_5419_, v_a_5420_, v_a_5421_);
if (lean_obj_tag(v___x_5492_) == 0)
{
lean_dec_ref_known(v___x_5492_, 1);
v___y_5465_ = v_a_5411_;
v___y_5466_ = v_a_5412_;
v___y_5467_ = v_a_5413_;
v___y_5468_ = v_a_5414_;
v___y_5469_ = v_a_5415_;
v___y_5470_ = v_a_5416_;
v___y_5471_ = v_a_5417_;
v___y_5472_ = v_a_5418_;
v___y_5473_ = v_a_5419_;
v___y_5474_ = v_a_5420_;
v___y_5475_ = v_a_5421_;
goto v___jp_5464_;
}
else
{
lean_dec_ref(v_he_5410_);
lean_dec_ref(v_e_5409_);
lean_dec_ref(v_c_5408_);
return v___x_5492_;
}
}
else
{
lean_object* v_a_5493_; lean_object* v___x_5495_; uint8_t v_isShared_5496_; uint8_t v_isSharedCheck_5500_; 
lean_dec_ref(v_he_5410_);
lean_dec_ref(v_e_5409_);
lean_dec_ref(v_c_5408_);
v_a_5493_ = lean_ctor_get(v___x_5490_, 0);
v_isSharedCheck_5500_ = !lean_is_exclusive(v___x_5490_);
if (v_isSharedCheck_5500_ == 0)
{
v___x_5495_ = v___x_5490_;
v_isShared_5496_ = v_isSharedCheck_5500_;
goto v_resetjp_5494_;
}
else
{
lean_inc(v_a_5493_);
lean_dec(v___x_5490_);
v___x_5495_ = lean_box(0);
v_isShared_5496_ = v_isSharedCheck_5500_;
goto v_resetjp_5494_;
}
v_resetjp_5494_:
{
lean_object* v___x_5498_; 
if (v_isShared_5496_ == 0)
{
v___x_5498_ = v___x_5495_;
goto v_reusejp_5497_;
}
else
{
lean_object* v_reuseFailAlloc_5499_; 
v_reuseFailAlloc_5499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5499_, 0, v_a_5493_);
v___x_5498_ = v_reuseFailAlloc_5499_;
goto v_reusejp_5497_;
}
v_reusejp_5497_:
{
return v___x_5498_;
}
}
}
}
}
v___jp_5423_:
{
lean_object* v___x_5440_; lean_object* v___x_5441_; 
v___x_5440_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5440_, 0, v___y_5430_);
lean_ctor_set_uint8(v___x_5440_, sizeof(void*)*1, v___y_5439_);
v___x_5441_ = l_Lean_Meta_Grind_Order_addEdge(v___y_5434_, v___y_5437_, v___x_5440_, v___y_5438_, v___y_5425_, v___y_5427_, v___y_5432_, v___y_5435_, v___y_5436_, v___y_5431_, v___y_5433_, v___y_5429_, v___y_5424_, v___y_5428_, v___y_5426_);
return v___x_5441_;
}
v___jp_5442_:
{
uint8_t v_kind_5455_; 
v_kind_5455_ = lean_ctor_get_uint8(v_c_5408_, sizeof(void*)*5);
if (v_kind_5455_ == 1)
{
lean_object* v_u_5456_; lean_object* v_v_5457_; lean_object* v_k_5458_; uint8_t v___x_5459_; 
v_u_5456_ = lean_ctor_get(v_c_5408_, 0);
lean_inc(v_u_5456_);
v_v_5457_ = lean_ctor_get(v_c_5408_, 1);
lean_inc(v_v_5457_);
v_k_5458_ = lean_ctor_get(v_c_5408_, 2);
lean_inc(v_k_5458_);
lean_dec_ref(v_c_5408_);
v___x_5459_ = 1;
v___y_5424_ = v___y_5452_;
v___y_5425_ = v___y_5444_;
v___y_5426_ = v___y_5454_;
v___y_5427_ = v___y_5445_;
v___y_5428_ = v___y_5453_;
v___y_5429_ = v___y_5451_;
v___y_5430_ = v_k_5458_;
v___y_5431_ = v___y_5449_;
v___y_5432_ = v___y_5446_;
v___y_5433_ = v___y_5450_;
v___y_5434_ = v_u_5456_;
v___y_5435_ = v___y_5447_;
v___y_5436_ = v___y_5448_;
v___y_5437_ = v_v_5457_;
v___y_5438_ = v_h_5443_;
v___y_5439_ = v___x_5459_;
goto v___jp_5423_;
}
else
{
lean_object* v_u_5460_; lean_object* v_v_5461_; lean_object* v_k_5462_; uint8_t v___x_5463_; 
v_u_5460_ = lean_ctor_get(v_c_5408_, 0);
lean_inc(v_u_5460_);
v_v_5461_ = lean_ctor_get(v_c_5408_, 1);
lean_inc(v_v_5461_);
v_k_5462_ = lean_ctor_get(v_c_5408_, 2);
lean_inc(v_k_5462_);
lean_dec_ref(v_c_5408_);
v___x_5463_ = 0;
v___y_5424_ = v___y_5452_;
v___y_5425_ = v___y_5444_;
v___y_5426_ = v___y_5454_;
v___y_5427_ = v___y_5445_;
v___y_5428_ = v___y_5453_;
v___y_5429_ = v___y_5451_;
v___y_5430_ = v_k_5462_;
v___y_5431_ = v___y_5449_;
v___y_5432_ = v___y_5446_;
v___y_5433_ = v___y_5450_;
v___y_5434_ = v_u_5460_;
v___y_5435_ = v___y_5447_;
v___y_5436_ = v___y_5448_;
v___y_5437_ = v_v_5461_;
v___y_5438_ = v_h_5443_;
v___y_5439_ = v___x_5463_;
goto v___jp_5423_;
}
}
v___jp_5464_:
{
lean_object* v_h_x3f_5476_; 
v_h_x3f_5476_ = lean_ctor_get(v_c_5408_, 4);
if (lean_obj_tag(v_h_x3f_5476_) == 1)
{
lean_object* v_e_5477_; lean_object* v_val_5478_; lean_object* v___x_5479_; lean_object* v___x_5480_; lean_object* v___x_5481_; 
v_e_5477_ = lean_ctor_get(v_c_5408_, 3);
v_val_5478_ = lean_ctor_get(v_h_x3f_5476_, 0);
v___x_5479_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__2);
lean_inc_ref(v_e_5409_);
v___x_5480_ = l_Lean_Meta_mkOfEqTrueCore(v_e_5409_, v_he_5410_);
lean_inc(v_val_5478_);
lean_inc_ref(v_e_5477_);
v___x_5481_ = l_Lean_mkApp4(v___x_5479_, v_e_5409_, v_e_5477_, v_val_5478_, v___x_5480_);
v_h_5443_ = v___x_5481_;
v___y_5444_ = v___y_5465_;
v___y_5445_ = v___y_5466_;
v___y_5446_ = v___y_5467_;
v___y_5447_ = v___y_5468_;
v___y_5448_ = v___y_5469_;
v___y_5449_ = v___y_5470_;
v___y_5450_ = v___y_5471_;
v___y_5451_ = v___y_5472_;
v___y_5452_ = v___y_5473_;
v___y_5453_ = v___y_5474_;
v___y_5454_ = v___y_5475_;
goto v___jp_5442_;
}
else
{
lean_object* v___x_5482_; 
v___x_5482_ = l_Lean_Meta_mkOfEqTrueCore(v_e_5409_, v_he_5410_);
v_h_5443_ = v___x_5482_;
v___y_5444_ = v___y_5465_;
v___y_5445_ = v___y_5466_;
v___y_5446_ = v___y_5467_;
v___y_5447_ = v___y_5468_;
v___y_5448_ = v___y_5469_;
v___y_5449_ = v___y_5470_;
v___y_5450_ = v___y_5471_;
v___y_5451_ = v___y_5472_;
v___y_5452_ = v___y_5473_;
v___y_5453_ = v___y_5474_;
v___y_5454_ = v___y_5475_;
goto v___jp_5442_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___boxed(lean_object* v_c_5501_, lean_object* v_e_5502_, lean_object* v_he_5503_, lean_object* v_a_5504_, lean_object* v_a_5505_, lean_object* v_a_5506_, lean_object* v_a_5507_, lean_object* v_a_5508_, lean_object* v_a_5509_, lean_object* v_a_5510_, lean_object* v_a_5511_, lean_object* v_a_5512_, lean_object* v_a_5513_, lean_object* v_a_5514_, lean_object* v_a_5515_){
_start:
{
lean_object* v_res_5516_; 
v_res_5516_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_c_5501_, v_e_5502_, v_he_5503_, v_a_5504_, v_a_5505_, v_a_5506_, v_a_5507_, v_a_5508_, v_a_5509_, v_a_5510_, v_a_5511_, v_a_5512_, v_a_5513_, v_a_5514_);
lean_dec(v_a_5514_);
lean_dec_ref(v_a_5513_);
lean_dec(v_a_5512_);
lean_dec_ref(v_a_5511_);
lean_dec(v_a_5510_);
lean_dec_ref(v_a_5509_);
lean_dec(v_a_5508_);
lean_dec_ref(v_a_5507_);
lean_dec(v_a_5506_);
lean_dec(v_a_5505_);
lean_dec(v_a_5504_);
return v_res_5516_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2(void){
_start:
{
lean_object* v___x_5523_; lean_object* v___x_5524_; lean_object* v___x_5525_; 
v___x_5523_ = lean_box(0);
v___x_5524_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__1));
v___x_5525_ = l_Lean_mkConst(v___x_5524_, v___x_5523_);
return v___x_5525_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3(void){
_start:
{
lean_object* v___x_5526_; lean_object* v___x_5527_; 
v___x_5526_ = lean_unsigned_to_nat(1u);
v___x_5527_ = lean_nat_to_int(v___x_5526_);
return v___x_5527_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7(void){
_start:
{
lean_object* v___x_5533_; lean_object* v___x_5534_; 
v___x_5533_ = lean_unsigned_to_nat(0u);
v___x_5534_ = l_Lean_Level_ofNat(v___x_5533_);
return v___x_5534_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8(void){
_start:
{
lean_object* v___x_5535_; lean_object* v___x_5536_; lean_object* v___x_5537_; 
v___x_5535_ = lean_box(0);
v___x_5536_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__7);
v___x_5537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5537_, 0, v___x_5536_);
lean_ctor_set(v___x_5537_, 1, v___x_5535_);
return v___x_5537_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9(void){
_start:
{
lean_object* v___x_5538_; lean_object* v___x_5539_; lean_object* v___x_5540_; 
v___x_5538_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__8);
v___x_5539_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__6));
v___x_5540_ = l_Lean_Expr_const___override(v___x_5539_, v___x_5538_);
return v___x_5540_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12(void){
_start:
{
lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; 
v___x_5544_ = lean_box(0);
v___x_5545_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__11));
v___x_5546_ = l_Lean_Expr_const___override(v___x_5545_, v___x_5544_);
return v___x_5546_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15(void){
_start:
{
lean_object* v___x_5551_; lean_object* v___x_5552_; lean_object* v___x_5553_; 
v___x_5551_ = lean_box(0);
v___x_5552_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__14));
v___x_5553_ = l_Lean_Expr_const___override(v___x_5552_, v___x_5551_);
return v___x_5553_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28(void){
_start:
{
lean_object* v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; 
v___x_5590_ = lean_box(0);
v___x_5591_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__27));
v___x_5592_ = l_Lean_mkConst(v___x_5591_, v___x_5590_);
return v___x_5592_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30(void){
_start:
{
lean_object* v___x_5594_; lean_object* v___x_5595_; 
v___x_5594_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__29));
v___x_5595_ = l_Lean_stringToMessageData(v___x_5594_);
return v___x_5595_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(lean_object* v_c_5596_, lean_object* v_e_5597_, lean_object* v_he_5598_, lean_object* v_a_5599_, lean_object* v_a_5600_, lean_object* v_a_5601_, lean_object* v_a_5602_, lean_object* v_a_5603_, lean_object* v_a_5604_, lean_object* v_a_5605_, lean_object* v_a_5606_, lean_object* v_a_5607_, lean_object* v_a_5608_, lean_object* v_a_5609_){
_start:
{
lean_object* v___y_5612_; lean_object* v___y_5613_; lean_object* v_k_x27_5614_; lean_object* v_h_5615_; uint8_t v_strict_5616_; lean_object* v___y_5617_; lean_object* v___y_5618_; lean_object* v___y_5619_; lean_object* v___y_5620_; lean_object* v___y_5621_; lean_object* v___y_5622_; lean_object* v___y_5623_; lean_object* v___y_5624_; lean_object* v___y_5625_; lean_object* v___y_5626_; lean_object* v___y_5627_; lean_object* v___y_5631_; lean_object* v___y_5632_; lean_object* v___y_5633_; lean_object* v___y_5634_; lean_object* v___y_5635_; lean_object* v___y_5636_; lean_object* v___y_5637_; lean_object* v___y_5638_; lean_object* v___y_5639_; lean_object* v___y_5640_; lean_object* v___y_5641_; lean_object* v___y_5642_; lean_object* v___y_5643_; lean_object* v___y_5644_; lean_object* v___y_5645_; lean_object* v___y_5646_; lean_object* v___y_5647_; lean_object* v___y_5648_; lean_object* v___y_5649_; lean_object* v___y_5650_; lean_object* v___y_5651_; lean_object* v___y_5655_; lean_object* v___y_5656_; lean_object* v___y_5657_; lean_object* v___y_5658_; lean_object* v___y_5659_; lean_object* v___y_5660_; lean_object* v___y_5661_; lean_object* v___y_5662_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5666_; lean_object* v___y_5667_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; lean_object* v___y_5671_; uint8_t v___y_5672_; lean_object* v___x_5718_; 
v___x_5718_ = l_Lean_Meta_Grind_Order_isLinearPreorder(v_a_5599_, v_a_5600_, v_a_5601_, v_a_5602_, v_a_5603_, v_a_5604_, v_a_5605_, v_a_5606_, v_a_5607_, v_a_5608_, v_a_5609_);
if (lean_obj_tag(v___x_5718_) == 0)
{
lean_object* v_a_5719_; lean_object* v___x_5721_; uint8_t v_isShared_5722_; uint8_t v_isSharedCheck_6041_; 
v_a_5719_ = lean_ctor_get(v___x_5718_, 0);
v_isSharedCheck_6041_ = !lean_is_exclusive(v___x_5718_);
if (v_isSharedCheck_6041_ == 0)
{
v___x_5721_ = v___x_5718_;
v_isShared_5722_ = v_isSharedCheck_6041_;
goto v_resetjp_5720_;
}
else
{
lean_inc(v_a_5719_);
lean_dec(v___x_5718_);
v___x_5721_ = lean_box(0);
v_isShared_5722_ = v_isSharedCheck_6041_;
goto v_resetjp_5720_;
}
v_resetjp_5720_:
{
lean_object* v___y_5724_; lean_object* v___y_5725_; lean_object* v___y_5726_; lean_object* v___y_5727_; lean_object* v___y_5728_; lean_object* v___y_5729_; lean_object* v___y_5730_; lean_object* v___y_5731_; lean_object* v___y_5732_; lean_object* v___y_5733_; lean_object* v___y_5734_; lean_object* v___y_5735_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___y_5739_; uint8_t v___y_5740_; lean_object* v___y_5741_; lean_object* v___y_5742_; lean_object* v___y_5743_; lean_object* v___y_5744_; lean_object* v___y_5750_; lean_object* v___y_5751_; lean_object* v___y_5752_; lean_object* v___y_5753_; lean_object* v___y_5754_; lean_object* v___y_5755_; lean_object* v___y_5756_; lean_object* v___y_5757_; lean_object* v___y_5758_; lean_object* v___y_5759_; lean_object* v___y_5760_; lean_object* v___y_5761_; lean_object* v___y_5762_; lean_object* v___y_5763_; lean_object* v___y_5764_; uint8_t v___y_5765_; lean_object* v___y_5766_; lean_object* v___y_5767_; lean_object* v___y_5768_; lean_object* v___y_5769_; lean_object* v___y_5782_; lean_object* v___y_5783_; lean_object* v___y_5784_; lean_object* v___y_5785_; lean_object* v___y_5786_; lean_object* v___y_5787_; lean_object* v___y_5788_; lean_object* v___y_5789_; lean_object* v___y_5790_; lean_object* v___y_5791_; lean_object* v___y_5792_; lean_object* v___y_5793_; lean_object* v___y_5794_; uint8_t v___y_5795_; lean_object* v___y_5796_; lean_object* v___y_5797_; lean_object* v___y_5798_; lean_object* v_h_5841_; lean_object* v___y_5842_; lean_object* v___y_5843_; lean_object* v___y_5844_; lean_object* v___y_5845_; lean_object* v___y_5846_; lean_object* v___y_5847_; lean_object* v___y_5848_; lean_object* v___y_5849_; lean_object* v___y_5850_; lean_object* v___y_5851_; lean_object* v___y_5852_; lean_object* v___y_5998_; lean_object* v___y_5999_; lean_object* v___y_6000_; lean_object* v___y_6001_; lean_object* v___y_6002_; lean_object* v___y_6003_; lean_object* v___y_6004_; lean_object* v___y_6005_; lean_object* v___y_6006_; lean_object* v___y_6007_; lean_object* v___y_6008_; uint8_t v___x_6016_; 
v___x_6016_ = lean_unbox(v_a_5719_);
if (v___x_6016_ == 0)
{
lean_object* v___x_6017_; lean_object* v___x_6019_; 
lean_dec(v_a_5719_);
lean_dec_ref(v_he_5598_);
lean_dec_ref(v_e_5597_);
lean_dec_ref(v_c_5596_);
v___x_6017_ = lean_box(0);
if (v_isShared_5722_ == 0)
{
lean_ctor_set(v___x_5721_, 0, v___x_6017_);
v___x_6019_ = v___x_5721_;
goto v_reusejp_6018_;
}
else
{
lean_object* v_reuseFailAlloc_6020_; 
v_reuseFailAlloc_6020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6020_, 0, v___x_6017_);
v___x_6019_ = v_reuseFailAlloc_6020_;
goto v_reusejp_6018_;
}
v_reusejp_6018_:
{
return v___x_6019_;
}
}
else
{
lean_object* v_toCold_6021_; lean_object* v_options_6022_; uint8_t v_hasTrace_6023_; 
lean_del_object(v___x_5721_);
v_toCold_6021_ = lean_ctor_get(v_a_5608_, 0);
v_options_6022_ = lean_ctor_get(v_toCold_6021_, 2);
v_hasTrace_6023_ = lean_ctor_get_uint8(v_options_6022_, sizeof(void*)*1);
if (v_hasTrace_6023_ == 0)
{
v___y_5998_ = v_a_5599_;
v___y_5999_ = v_a_5600_;
v___y_6000_ = v_a_5601_;
v___y_6001_ = v_a_5602_;
v___y_6002_ = v_a_5603_;
v___y_6003_ = v_a_5604_;
v___y_6004_ = v_a_5605_;
v___y_6005_ = v_a_5606_;
v___y_6006_ = v_a_5607_;
v___y_6007_ = v_a_5608_;
v___y_6008_ = v_a_5609_;
goto v___jp_5997_;
}
else
{
lean_object* v_inheritedTraceOptions_6024_; lean_object* v___x_6025_; lean_object* v___x_6026_; uint8_t v___x_6027_; 
v_inheritedTraceOptions_6024_ = lean_ctor_get(v_toCold_6021_, 11);
v___x_6025_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_6026_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_6027_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6024_, v_options_6022_, v___x_6026_);
if (v___x_6027_ == 0)
{
v___y_5998_ = v_a_5599_;
v___y_5999_ = v_a_5600_;
v___y_6000_ = v_a_5601_;
v___y_6001_ = v_a_5602_;
v___y_6002_ = v_a_5603_;
v___y_6003_ = v_a_5604_;
v___y_6004_ = v_a_5605_;
v___y_6005_ = v_a_5606_;
v___y_6006_ = v_a_5607_;
v___y_6007_ = v_a_5608_;
v___y_6008_ = v_a_5609_;
goto v___jp_5997_;
}
else
{
lean_object* v___x_6028_; 
v___x_6028_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_5596_, v_a_5599_, v_a_5600_, v_a_5608_);
if (lean_obj_tag(v___x_6028_) == 0)
{
lean_object* v_a_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; 
v_a_6029_ = lean_ctor_get(v___x_6028_, 0);
lean_inc(v_a_6029_);
lean_dec_ref_known(v___x_6028_, 1);
v___x_6030_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__30);
v___x_6031_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6031_, 0, v___x_6030_);
lean_ctor_set(v___x_6031_, 1, v_a_6029_);
v___x_6032_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_6025_, v___x_6031_, v_a_5606_, v_a_5607_, v_a_5608_, v_a_5609_);
if (lean_obj_tag(v___x_6032_) == 0)
{
lean_dec_ref_known(v___x_6032_, 1);
v___y_5998_ = v_a_5599_;
v___y_5999_ = v_a_5600_;
v___y_6000_ = v_a_5601_;
v___y_6001_ = v_a_5602_;
v___y_6002_ = v_a_5603_;
v___y_6003_ = v_a_5604_;
v___y_6004_ = v_a_5605_;
v___y_6005_ = v_a_5606_;
v___y_6006_ = v_a_5607_;
v___y_6007_ = v_a_5608_;
v___y_6008_ = v_a_5609_;
goto v___jp_5997_;
}
else
{
lean_dec(v_a_5719_);
lean_dec_ref(v_he_5598_);
lean_dec_ref(v_e_5597_);
lean_dec_ref(v_c_5596_);
return v___x_6032_;
}
}
else
{
lean_object* v_a_6033_; lean_object* v___x_6035_; uint8_t v_isShared_6036_; uint8_t v_isSharedCheck_6040_; 
lean_dec(v_a_5719_);
lean_dec_ref(v_he_5598_);
lean_dec_ref(v_e_5597_);
lean_dec_ref(v_c_5596_);
v_a_6033_ = lean_ctor_get(v___x_6028_, 0);
v_isSharedCheck_6040_ = !lean_is_exclusive(v___x_6028_);
if (v_isSharedCheck_6040_ == 0)
{
v___x_6035_ = v___x_6028_;
v_isShared_6036_ = v_isSharedCheck_6040_;
goto v_resetjp_6034_;
}
else
{
lean_inc(v_a_6033_);
lean_dec(v___x_6028_);
v___x_6035_ = lean_box(0);
v_isShared_6036_ = v_isSharedCheck_6040_;
goto v_resetjp_6034_;
}
v_resetjp_6034_:
{
lean_object* v___x_6038_; 
if (v_isShared_6036_ == 0)
{
v___x_6038_ = v___x_6035_;
goto v_reusejp_6037_;
}
else
{
lean_object* v_reuseFailAlloc_6039_; 
v_reuseFailAlloc_6039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6039_, 0, v_a_6033_);
v___x_6038_ = v_reuseFailAlloc_6039_;
goto v_reusejp_6037_;
}
v_reusejp_6037_:
{
return v___x_6038_;
}
}
}
}
}
}
v___jp_5723_:
{
lean_object* v___x_5745_; lean_object* v___x_5746_; 
v___x_5745_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_5744_);
v___x_5746_ = l_Lean_mkApp6(v___y_5736_, v___y_5743_, v___y_5726_, v___y_5728_, v___y_5744_, v___x_5745_, v___y_5739_);
if (v___y_5740_ == 0)
{
uint8_t v___x_5747_; 
v___x_5747_ = lean_unbox(v_a_5719_);
lean_dec(v_a_5719_);
v___y_5655_ = v___y_5724_;
v___y_5656_ = v___y_5725_;
v___y_5657_ = v___y_5727_;
v___y_5658_ = v___y_5729_;
v___y_5659_ = v___y_5744_;
v___y_5660_ = v___y_5730_;
v___y_5661_ = v___y_5731_;
v___y_5662_ = v___y_5732_;
v___y_5663_ = v___y_5733_;
v___y_5664_ = v___y_5734_;
v___y_5665_ = v___y_5735_;
v___y_5666_ = v___x_5745_;
v___y_5667_ = v___y_5737_;
v___y_5668_ = v___y_5738_;
v___y_5669_ = v___y_5742_;
v___y_5670_ = v___x_5746_;
v___y_5671_ = v___y_5741_;
v___y_5672_ = v___x_5747_;
goto v___jp_5654_;
}
else
{
uint8_t v___x_5748_; 
lean_dec(v_a_5719_);
v___x_5748_ = 0;
v___y_5655_ = v___y_5724_;
v___y_5656_ = v___y_5725_;
v___y_5657_ = v___y_5727_;
v___y_5658_ = v___y_5729_;
v___y_5659_ = v___y_5744_;
v___y_5660_ = v___y_5730_;
v___y_5661_ = v___y_5731_;
v___y_5662_ = v___y_5732_;
v___y_5663_ = v___y_5733_;
v___y_5664_ = v___y_5734_;
v___y_5665_ = v___y_5735_;
v___y_5666_ = v___x_5745_;
v___y_5667_ = v___y_5737_;
v___y_5668_ = v___y_5738_;
v___y_5669_ = v___y_5742_;
v___y_5670_ = v___x_5746_;
v___y_5671_ = v___y_5741_;
v___y_5672_ = v___x_5748_;
goto v___jp_5654_;
}
}
v___jp_5749_:
{
lean_object* v___x_5770_; uint8_t v___x_5771_; 
v___x_5770_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5771_ = lean_int_dec_le(v___x_5770_, v___y_5758_);
if (v___x_5771_ == 0)
{
lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5778_; 
v___x_5772_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5773_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5774_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5775_ = lean_int_neg(v___y_5758_);
v___x_5776_ = l_Int_toNat(v___x_5775_);
lean_dec(v___x_5775_);
v___x_5777_ = l_Lean_instToExprInt_mkNat(v___x_5776_);
v___x_5778_ = l_Lean_mkApp3(v___x_5772_, v___x_5773_, v___x_5774_, v___x_5777_);
v___y_5724_ = v___y_5750_;
v___y_5725_ = v___y_5751_;
v___y_5726_ = v___y_5752_;
v___y_5727_ = v___y_5753_;
v___y_5728_ = v___y_5769_;
v___y_5729_ = v___y_5754_;
v___y_5730_ = v___y_5755_;
v___y_5731_ = v___y_5756_;
v___y_5732_ = v___y_5757_;
v___y_5733_ = v___y_5758_;
v___y_5734_ = v___y_5759_;
v___y_5735_ = v___y_5760_;
v___y_5736_ = v___y_5761_;
v___y_5737_ = v___y_5762_;
v___y_5738_ = v___y_5763_;
v___y_5739_ = v___y_5764_;
v___y_5740_ = v___y_5765_;
v___y_5741_ = v___y_5767_;
v___y_5742_ = v___y_5766_;
v___y_5743_ = v___y_5768_;
v___y_5744_ = v___x_5778_;
goto v___jp_5723_;
}
else
{
lean_object* v___x_5779_; lean_object* v___x_5780_; 
v___x_5779_ = l_Int_toNat(v___y_5758_);
v___x_5780_ = l_Lean_instToExprInt_mkNat(v___x_5779_);
v___y_5724_ = v___y_5750_;
v___y_5725_ = v___y_5751_;
v___y_5726_ = v___y_5752_;
v___y_5727_ = v___y_5753_;
v___y_5728_ = v___y_5769_;
v___y_5729_ = v___y_5754_;
v___y_5730_ = v___y_5755_;
v___y_5731_ = v___y_5756_;
v___y_5732_ = v___y_5757_;
v___y_5733_ = v___y_5758_;
v___y_5734_ = v___y_5759_;
v___y_5735_ = v___y_5760_;
v___y_5736_ = v___y_5761_;
v___y_5737_ = v___y_5762_;
v___y_5738_ = v___y_5763_;
v___y_5739_ = v___y_5764_;
v___y_5740_ = v___y_5765_;
v___y_5741_ = v___y_5767_;
v___y_5742_ = v___y_5766_;
v___y_5743_ = v___y_5768_;
v___y_5744_ = v___x_5780_;
goto v___jp_5723_;
}
}
v___jp_5781_:
{
lean_object* v___x_5799_; 
lean_inc(v___y_5798_);
v___x_5799_ = l_Lean_Meta_Grind_Order_mkLinearOrdRingPrefix(v___y_5798_, v___y_5786_, v___y_5782_, v___y_5784_, v___y_5785_, v___y_5787_, v___y_5797_, v___y_5783_, v___y_5792_, v___y_5793_, v___y_5788_, v___y_5790_);
if (lean_obj_tag(v___x_5799_) == 0)
{
lean_object* v_a_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; 
v_a_5800_ = lean_ctor_get(v___x_5799_, 0);
lean_inc(v_a_5800_);
lean_dec_ref_known(v___x_5799_, 1);
v___x_5801_ = lean_int_neg(v___y_5791_);
v___x_5802_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5789_, v___y_5786_, v___y_5782_, v___y_5788_);
if (lean_obj_tag(v___x_5802_) == 0)
{
lean_object* v_a_5803_; lean_object* v___x_5804_; 
v_a_5803_ = lean_ctor_get(v___x_5802_, 0);
lean_inc(v_a_5803_);
lean_dec_ref_known(v___x_5802_, 1);
v___x_5804_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5796_, v___y_5786_, v___y_5782_, v___y_5788_);
if (lean_obj_tag(v___x_5804_) == 0)
{
lean_object* v_a_5805_; lean_object* v___x_5806_; uint8_t v___x_5807_; 
v_a_5805_ = lean_ctor_get(v___x_5804_, 0);
lean_inc(v_a_5805_);
lean_dec_ref_known(v___x_5804_, 1);
v___x_5806_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5807_ = lean_int_dec_le(v___x_5806_, v___y_5791_);
if (v___x_5807_ == 0)
{
lean_object* v___x_5808_; lean_object* v___x_5809_; lean_object* v___x_5810_; lean_object* v___x_5811_; lean_object* v___x_5812_; lean_object* v___x_5813_; 
lean_dec(v___y_5791_);
v___x_5808_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5809_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5810_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5811_ = l_Int_toNat(v___x_5801_);
v___x_5812_ = l_Lean_instToExprInt_mkNat(v___x_5811_);
v___x_5813_ = l_Lean_mkApp3(v___x_5808_, v___x_5809_, v___x_5810_, v___x_5812_);
v___y_5750_ = v___y_5782_;
v___y_5751_ = v___y_5783_;
v___y_5752_ = v_a_5805_;
v___y_5753_ = v___y_5784_;
v___y_5754_ = v___y_5785_;
v___y_5755_ = v___y_5786_;
v___y_5756_ = v___y_5787_;
v___y_5757_ = v___y_5788_;
v___y_5758_ = v___x_5801_;
v___y_5759_ = v___y_5789_;
v___y_5760_ = v___y_5790_;
v___y_5761_ = v_a_5800_;
v___y_5762_ = v___y_5792_;
v___y_5763_ = v___y_5793_;
v___y_5764_ = v___y_5794_;
v___y_5765_ = v___y_5795_;
v___y_5766_ = v___y_5796_;
v___y_5767_ = v___y_5797_;
v___y_5768_ = v_a_5803_;
v___y_5769_ = v___x_5813_;
goto v___jp_5749_;
}
else
{
lean_object* v___x_5814_; lean_object* v___x_5815_; 
v___x_5814_ = l_Int_toNat(v___y_5791_);
lean_dec(v___y_5791_);
v___x_5815_ = l_Lean_instToExprInt_mkNat(v___x_5814_);
v___y_5750_ = v___y_5782_;
v___y_5751_ = v___y_5783_;
v___y_5752_ = v_a_5805_;
v___y_5753_ = v___y_5784_;
v___y_5754_ = v___y_5785_;
v___y_5755_ = v___y_5786_;
v___y_5756_ = v___y_5787_;
v___y_5757_ = v___y_5788_;
v___y_5758_ = v___x_5801_;
v___y_5759_ = v___y_5789_;
v___y_5760_ = v___y_5790_;
v___y_5761_ = v_a_5800_;
v___y_5762_ = v___y_5792_;
v___y_5763_ = v___y_5793_;
v___y_5764_ = v___y_5794_;
v___y_5765_ = v___y_5795_;
v___y_5766_ = v___y_5796_;
v___y_5767_ = v___y_5797_;
v___y_5768_ = v_a_5803_;
v___y_5769_ = v___x_5815_;
goto v___jp_5749_;
}
}
else
{
lean_object* v_a_5816_; lean_object* v___x_5818_; uint8_t v_isShared_5819_; uint8_t v_isSharedCheck_5823_; 
lean_dec(v_a_5803_);
lean_dec(v___x_5801_);
lean_dec(v_a_5800_);
lean_dec(v___y_5796_);
lean_dec_ref(v___y_5794_);
lean_dec(v___y_5791_);
lean_dec(v___y_5789_);
lean_dec(v_a_5719_);
v_a_5816_ = lean_ctor_get(v___x_5804_, 0);
v_isSharedCheck_5823_ = !lean_is_exclusive(v___x_5804_);
if (v_isSharedCheck_5823_ == 0)
{
v___x_5818_ = v___x_5804_;
v_isShared_5819_ = v_isSharedCheck_5823_;
goto v_resetjp_5817_;
}
else
{
lean_inc(v_a_5816_);
lean_dec(v___x_5804_);
v___x_5818_ = lean_box(0);
v_isShared_5819_ = v_isSharedCheck_5823_;
goto v_resetjp_5817_;
}
v_resetjp_5817_:
{
lean_object* v___x_5821_; 
if (v_isShared_5819_ == 0)
{
v___x_5821_ = v___x_5818_;
goto v_reusejp_5820_;
}
else
{
lean_object* v_reuseFailAlloc_5822_; 
v_reuseFailAlloc_5822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5822_, 0, v_a_5816_);
v___x_5821_ = v_reuseFailAlloc_5822_;
goto v_reusejp_5820_;
}
v_reusejp_5820_:
{
return v___x_5821_;
}
}
}
}
else
{
lean_object* v_a_5824_; lean_object* v___x_5826_; uint8_t v_isShared_5827_; uint8_t v_isSharedCheck_5831_; 
lean_dec(v___x_5801_);
lean_dec(v_a_5800_);
lean_dec(v___y_5796_);
lean_dec_ref(v___y_5794_);
lean_dec(v___y_5791_);
lean_dec(v___y_5789_);
lean_dec(v_a_5719_);
v_a_5824_ = lean_ctor_get(v___x_5802_, 0);
v_isSharedCheck_5831_ = !lean_is_exclusive(v___x_5802_);
if (v_isSharedCheck_5831_ == 0)
{
v___x_5826_ = v___x_5802_;
v_isShared_5827_ = v_isSharedCheck_5831_;
goto v_resetjp_5825_;
}
else
{
lean_inc(v_a_5824_);
lean_dec(v___x_5802_);
v___x_5826_ = lean_box(0);
v_isShared_5827_ = v_isSharedCheck_5831_;
goto v_resetjp_5825_;
}
v_resetjp_5825_:
{
lean_object* v___x_5829_; 
if (v_isShared_5827_ == 0)
{
v___x_5829_ = v___x_5826_;
goto v_reusejp_5828_;
}
else
{
lean_object* v_reuseFailAlloc_5830_; 
v_reuseFailAlloc_5830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5830_, 0, v_a_5824_);
v___x_5829_ = v_reuseFailAlloc_5830_;
goto v_reusejp_5828_;
}
v_reusejp_5828_:
{
return v___x_5829_;
}
}
}
}
else
{
lean_object* v_a_5832_; lean_object* v___x_5834_; uint8_t v_isShared_5835_; uint8_t v_isSharedCheck_5839_; 
lean_dec(v___y_5796_);
lean_dec_ref(v___y_5794_);
lean_dec(v___y_5791_);
lean_dec(v___y_5789_);
lean_dec(v_a_5719_);
v_a_5832_ = lean_ctor_get(v___x_5799_, 0);
v_isSharedCheck_5839_ = !lean_is_exclusive(v___x_5799_);
if (v_isSharedCheck_5839_ == 0)
{
v___x_5834_ = v___x_5799_;
v_isShared_5835_ = v_isSharedCheck_5839_;
goto v_resetjp_5833_;
}
else
{
lean_inc(v_a_5832_);
lean_dec(v___x_5799_);
v___x_5834_ = lean_box(0);
v_isShared_5835_ = v_isSharedCheck_5839_;
goto v_resetjp_5833_;
}
v_resetjp_5833_:
{
lean_object* v___x_5837_; 
if (v_isShared_5835_ == 0)
{
v___x_5837_ = v___x_5834_;
goto v_reusejp_5836_;
}
else
{
lean_object* v_reuseFailAlloc_5838_; 
v_reuseFailAlloc_5838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5838_, 0, v_a_5832_);
v___x_5837_ = v_reuseFailAlloc_5838_;
goto v_reusejp_5836_;
}
v_reusejp_5836_:
{
return v___x_5837_;
}
}
}
}
v___jp_5840_:
{
lean_object* v___x_5853_; 
v___x_5853_ = l_Lean_Meta_Grind_Order_isRing(v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
if (lean_obj_tag(v___x_5853_) == 0)
{
lean_object* v_a_5854_; uint8_t v___x_5855_; 
v_a_5854_ = lean_ctor_get(v___x_5853_, 0);
lean_inc(v_a_5854_);
lean_dec_ref_known(v___x_5853_, 1);
v___x_5855_ = lean_unbox(v_a_5854_);
if (v___x_5855_ == 0)
{
uint8_t v_kind_5856_; 
v_kind_5856_ = lean_ctor_get_uint8(v_c_5596_, sizeof(void*)*5);
if (v_kind_5856_ == 1)
{
lean_object* v_u_5857_; lean_object* v_v_5858_; lean_object* v___x_5859_; lean_object* v___x_5860_; 
lean_dec(v_a_5719_);
v_u_5857_ = lean_ctor_get(v_c_5596_, 0);
lean_inc(v_u_5857_);
v_v_5858_ = lean_ctor_get(v_c_5596_, 1);
lean_inc(v_v_5858_);
lean_dec_ref(v_c_5596_);
v___x_5859_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__17));
v___x_5860_ = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_5859_, v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
if (lean_obj_tag(v___x_5860_) == 0)
{
lean_object* v_a_5861_; lean_object* v___x_5862_; 
v_a_5861_ = lean_ctor_get(v___x_5860_, 0);
lean_inc(v_a_5861_);
lean_dec_ref_known(v___x_5860_, 1);
v___x_5862_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5857_, v___y_5842_, v___y_5843_, v___y_5851_);
if (lean_obj_tag(v___x_5862_) == 0)
{
lean_object* v_a_5863_; lean_object* v___x_5864_; 
v_a_5863_ = lean_ctor_get(v___x_5862_, 0);
lean_inc(v_a_5863_);
lean_dec_ref_known(v___x_5862_, 1);
v___x_5864_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5858_, v___y_5842_, v___y_5843_, v___y_5851_);
if (lean_obj_tag(v___x_5864_) == 0)
{
lean_object* v_a_5865_; lean_object* v___x_5866_; lean_object* v___x_5867_; lean_object* v___x_5868_; uint8_t v___x_5869_; lean_object* v___x_5870_; 
v_a_5865_ = lean_ctor_get(v___x_5864_, 0);
lean_inc(v_a_5865_);
lean_dec_ref_known(v___x_5864_, 1);
v___x_5866_ = l_Lean_mkApp3(v_a_5861_, v_a_5863_, v_a_5865_, v_h_5841_);
v___x_5867_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5868_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5868_, 0, v___x_5867_);
v___x_5869_ = lean_unbox(v_a_5854_);
lean_dec(v_a_5854_);
lean_ctor_set_uint8(v___x_5868_, sizeof(void*)*1, v___x_5869_);
v___x_5870_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5858_, v_u_5857_, v___x_5868_, v___x_5866_, v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
return v___x_5870_;
}
else
{
lean_object* v_a_5871_; lean_object* v___x_5873_; uint8_t v_isShared_5874_; uint8_t v_isSharedCheck_5878_; 
lean_dec(v_a_5863_);
lean_dec(v_a_5861_);
lean_dec(v_v_5858_);
lean_dec(v_u_5857_);
lean_dec(v_a_5854_);
lean_dec_ref(v_h_5841_);
v_a_5871_ = lean_ctor_get(v___x_5864_, 0);
v_isSharedCheck_5878_ = !lean_is_exclusive(v___x_5864_);
if (v_isSharedCheck_5878_ == 0)
{
v___x_5873_ = v___x_5864_;
v_isShared_5874_ = v_isSharedCheck_5878_;
goto v_resetjp_5872_;
}
else
{
lean_inc(v_a_5871_);
lean_dec(v___x_5864_);
v___x_5873_ = lean_box(0);
v_isShared_5874_ = v_isSharedCheck_5878_;
goto v_resetjp_5872_;
}
v_resetjp_5872_:
{
lean_object* v___x_5876_; 
if (v_isShared_5874_ == 0)
{
v___x_5876_ = v___x_5873_;
goto v_reusejp_5875_;
}
else
{
lean_object* v_reuseFailAlloc_5877_; 
v_reuseFailAlloc_5877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5877_, 0, v_a_5871_);
v___x_5876_ = v_reuseFailAlloc_5877_;
goto v_reusejp_5875_;
}
v_reusejp_5875_:
{
return v___x_5876_;
}
}
}
}
else
{
lean_object* v_a_5879_; lean_object* v___x_5881_; uint8_t v_isShared_5882_; uint8_t v_isSharedCheck_5886_; 
lean_dec(v_a_5861_);
lean_dec(v_v_5858_);
lean_dec(v_u_5857_);
lean_dec(v_a_5854_);
lean_dec_ref(v_h_5841_);
v_a_5879_ = lean_ctor_get(v___x_5862_, 0);
v_isSharedCheck_5886_ = !lean_is_exclusive(v___x_5862_);
if (v_isSharedCheck_5886_ == 0)
{
v___x_5881_ = v___x_5862_;
v_isShared_5882_ = v_isSharedCheck_5886_;
goto v_resetjp_5880_;
}
else
{
lean_inc(v_a_5879_);
lean_dec(v___x_5862_);
v___x_5881_ = lean_box(0);
v_isShared_5882_ = v_isSharedCheck_5886_;
goto v_resetjp_5880_;
}
v_resetjp_5880_:
{
lean_object* v___x_5884_; 
if (v_isShared_5882_ == 0)
{
v___x_5884_ = v___x_5881_;
goto v_reusejp_5883_;
}
else
{
lean_object* v_reuseFailAlloc_5885_; 
v_reuseFailAlloc_5885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5885_, 0, v_a_5879_);
v___x_5884_ = v_reuseFailAlloc_5885_;
goto v_reusejp_5883_;
}
v_reusejp_5883_:
{
return v___x_5884_;
}
}
}
}
else
{
lean_object* v_a_5887_; lean_object* v___x_5889_; uint8_t v_isShared_5890_; uint8_t v_isSharedCheck_5894_; 
lean_dec(v_v_5858_);
lean_dec(v_u_5857_);
lean_dec(v_a_5854_);
lean_dec_ref(v_h_5841_);
v_a_5887_ = lean_ctor_get(v___x_5860_, 0);
v_isSharedCheck_5894_ = !lean_is_exclusive(v___x_5860_);
if (v_isSharedCheck_5894_ == 0)
{
v___x_5889_ = v___x_5860_;
v_isShared_5890_ = v_isSharedCheck_5894_;
goto v_resetjp_5888_;
}
else
{
lean_inc(v_a_5887_);
lean_dec(v___x_5860_);
v___x_5889_ = lean_box(0);
v_isShared_5890_ = v_isSharedCheck_5894_;
goto v_resetjp_5888_;
}
v_resetjp_5888_:
{
lean_object* v___x_5892_; 
if (v_isShared_5890_ == 0)
{
v___x_5892_ = v___x_5889_;
goto v_reusejp_5891_;
}
else
{
lean_object* v_reuseFailAlloc_5893_; 
v_reuseFailAlloc_5893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5893_, 0, v_a_5887_);
v___x_5892_ = v_reuseFailAlloc_5893_;
goto v_reusejp_5891_;
}
v_reusejp_5891_:
{
return v___x_5892_;
}
}
}
}
else
{
lean_object* v_u_5895_; lean_object* v_v_5896_; lean_object* v___x_5897_; 
lean_dec(v_a_5854_);
v_u_5895_ = lean_ctor_get(v_c_5596_, 0);
lean_inc(v_u_5895_);
v_v_5896_ = lean_ctor_get(v_c_5596_, 1);
lean_inc(v_v_5896_);
lean_dec_ref(v_c_5596_);
v___x_5897_ = l_Lean_Meta_Grind_Order_hasLt(v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
if (lean_obj_tag(v___x_5897_) == 0)
{
lean_object* v_a_5898_; uint8_t v___x_5899_; 
v_a_5898_ = lean_ctor_get(v___x_5897_, 0);
lean_inc(v_a_5898_);
lean_dec_ref_known(v___x_5897_, 1);
v___x_5899_ = lean_unbox(v_a_5898_);
if (v___x_5899_ == 0)
{
lean_object* v___x_5900_; lean_object* v___x_5901_; 
lean_dec(v_a_5719_);
v___x_5900_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__19));
v___x_5901_ = l_Lean_Meta_Grind_Order_mkLeLinearPrefix(v___x_5900_, v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
if (lean_obj_tag(v___x_5901_) == 0)
{
lean_object* v_a_5902_; lean_object* v___x_5903_; 
v_a_5902_ = lean_ctor_get(v___x_5901_, 0);
lean_inc(v_a_5902_);
lean_dec_ref_known(v___x_5901_, 1);
v___x_5903_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5895_, v___y_5842_, v___y_5843_, v___y_5851_);
if (lean_obj_tag(v___x_5903_) == 0)
{
lean_object* v_a_5904_; lean_object* v___x_5905_; 
v_a_5904_ = lean_ctor_get(v___x_5903_, 0);
lean_inc(v_a_5904_);
lean_dec_ref_known(v___x_5903_, 1);
v___x_5905_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5896_, v___y_5842_, v___y_5843_, v___y_5851_);
if (lean_obj_tag(v___x_5905_) == 0)
{
lean_object* v_a_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; lean_object* v___x_5909_; uint8_t v___x_5910_; lean_object* v___x_5911_; 
v_a_5906_ = lean_ctor_get(v___x_5905_, 0);
lean_inc(v_a_5906_);
lean_dec_ref_known(v___x_5905_, 1);
v___x_5907_ = l_Lean_mkApp3(v_a_5902_, v_a_5904_, v_a_5906_, v_h_5841_);
v___x_5908_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5909_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5909_, 0, v___x_5908_);
v___x_5910_ = lean_unbox(v_a_5898_);
lean_dec(v_a_5898_);
lean_ctor_set_uint8(v___x_5909_, sizeof(void*)*1, v___x_5910_);
v___x_5911_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5896_, v_u_5895_, v___x_5909_, v___x_5907_, v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
return v___x_5911_;
}
else
{
lean_object* v_a_5912_; lean_object* v___x_5914_; uint8_t v_isShared_5915_; uint8_t v_isSharedCheck_5919_; 
lean_dec(v_a_5904_);
lean_dec(v_a_5902_);
lean_dec(v_a_5898_);
lean_dec(v_v_5896_);
lean_dec(v_u_5895_);
lean_dec_ref(v_h_5841_);
v_a_5912_ = lean_ctor_get(v___x_5905_, 0);
v_isSharedCheck_5919_ = !lean_is_exclusive(v___x_5905_);
if (v_isSharedCheck_5919_ == 0)
{
v___x_5914_ = v___x_5905_;
v_isShared_5915_ = v_isSharedCheck_5919_;
goto v_resetjp_5913_;
}
else
{
lean_inc(v_a_5912_);
lean_dec(v___x_5905_);
v___x_5914_ = lean_box(0);
v_isShared_5915_ = v_isSharedCheck_5919_;
goto v_resetjp_5913_;
}
v_resetjp_5913_:
{
lean_object* v___x_5917_; 
if (v_isShared_5915_ == 0)
{
v___x_5917_ = v___x_5914_;
goto v_reusejp_5916_;
}
else
{
lean_object* v_reuseFailAlloc_5918_; 
v_reuseFailAlloc_5918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5918_, 0, v_a_5912_);
v___x_5917_ = v_reuseFailAlloc_5918_;
goto v_reusejp_5916_;
}
v_reusejp_5916_:
{
return v___x_5917_;
}
}
}
}
else
{
lean_object* v_a_5920_; lean_object* v___x_5922_; uint8_t v_isShared_5923_; uint8_t v_isSharedCheck_5927_; 
lean_dec(v_a_5902_);
lean_dec(v_a_5898_);
lean_dec(v_v_5896_);
lean_dec(v_u_5895_);
lean_dec_ref(v_h_5841_);
v_a_5920_ = lean_ctor_get(v___x_5903_, 0);
v_isSharedCheck_5927_ = !lean_is_exclusive(v___x_5903_);
if (v_isSharedCheck_5927_ == 0)
{
v___x_5922_ = v___x_5903_;
v_isShared_5923_ = v_isSharedCheck_5927_;
goto v_resetjp_5921_;
}
else
{
lean_inc(v_a_5920_);
lean_dec(v___x_5903_);
v___x_5922_ = lean_box(0);
v_isShared_5923_ = v_isSharedCheck_5927_;
goto v_resetjp_5921_;
}
v_resetjp_5921_:
{
lean_object* v___x_5925_; 
if (v_isShared_5923_ == 0)
{
v___x_5925_ = v___x_5922_;
goto v_reusejp_5924_;
}
else
{
lean_object* v_reuseFailAlloc_5926_; 
v_reuseFailAlloc_5926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5926_, 0, v_a_5920_);
v___x_5925_ = v_reuseFailAlloc_5926_;
goto v_reusejp_5924_;
}
v_reusejp_5924_:
{
return v___x_5925_;
}
}
}
}
else
{
lean_object* v_a_5928_; lean_object* v___x_5930_; uint8_t v_isShared_5931_; uint8_t v_isSharedCheck_5935_; 
lean_dec(v_a_5898_);
lean_dec(v_v_5896_);
lean_dec(v_u_5895_);
lean_dec_ref(v_h_5841_);
v_a_5928_ = lean_ctor_get(v___x_5901_, 0);
v_isSharedCheck_5935_ = !lean_is_exclusive(v___x_5901_);
if (v_isSharedCheck_5935_ == 0)
{
v___x_5930_ = v___x_5901_;
v_isShared_5931_ = v_isSharedCheck_5935_;
goto v_resetjp_5929_;
}
else
{
lean_inc(v_a_5928_);
lean_dec(v___x_5901_);
v___x_5930_ = lean_box(0);
v_isShared_5931_ = v_isSharedCheck_5935_;
goto v_resetjp_5929_;
}
v_resetjp_5929_:
{
lean_object* v___x_5933_; 
if (v_isShared_5931_ == 0)
{
v___x_5933_ = v___x_5930_;
goto v_reusejp_5932_;
}
else
{
lean_object* v_reuseFailAlloc_5934_; 
v_reuseFailAlloc_5934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5934_, 0, v_a_5928_);
v___x_5933_ = v_reuseFailAlloc_5934_;
goto v_reusejp_5932_;
}
v_reusejp_5932_:
{
return v___x_5933_;
}
}
}
}
else
{
lean_object* v___x_5936_; lean_object* v___x_5937_; 
lean_dec(v_a_5898_);
v___x_5936_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__21));
v___x_5937_ = l_Lean_Meta_Grind_Order_mkLeLtLinearPrefix(v___x_5936_, v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
if (lean_obj_tag(v___x_5937_) == 0)
{
lean_object* v_a_5938_; lean_object* v___x_5939_; 
v_a_5938_ = lean_ctor_get(v___x_5937_, 0);
lean_inc(v_a_5938_);
lean_dec_ref_known(v___x_5937_, 1);
v___x_5939_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_5895_, v___y_5842_, v___y_5843_, v___y_5851_);
if (lean_obj_tag(v___x_5939_) == 0)
{
lean_object* v_a_5940_; lean_object* v___x_5941_; 
v_a_5940_ = lean_ctor_get(v___x_5939_, 0);
lean_inc(v_a_5940_);
lean_dec_ref_known(v___x_5939_, 1);
v___x_5941_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_5896_, v___y_5842_, v___y_5843_, v___y_5851_);
if (lean_obj_tag(v___x_5941_) == 0)
{
lean_object* v_a_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; uint8_t v___x_5946_; lean_object* v___x_5947_; 
v_a_5942_ = lean_ctor_get(v___x_5941_, 0);
lean_inc(v_a_5942_);
lean_dec_ref_known(v___x_5941_, 1);
v___x_5943_ = l_Lean_mkApp3(v_a_5938_, v_a_5940_, v_a_5942_, v_h_5841_);
v___x_5944_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5945_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5945_, 0, v___x_5944_);
v___x_5946_ = lean_unbox(v_a_5719_);
lean_dec(v_a_5719_);
lean_ctor_set_uint8(v___x_5945_, sizeof(void*)*1, v___x_5946_);
v___x_5947_ = l_Lean_Meta_Grind_Order_addEdge(v_v_5896_, v_u_5895_, v___x_5945_, v___x_5943_, v___y_5842_, v___y_5843_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
return v___x_5947_;
}
else
{
lean_object* v_a_5948_; lean_object* v___x_5950_; uint8_t v_isShared_5951_; uint8_t v_isSharedCheck_5955_; 
lean_dec(v_a_5940_);
lean_dec(v_a_5938_);
lean_dec(v_v_5896_);
lean_dec(v_u_5895_);
lean_dec_ref(v_h_5841_);
lean_dec(v_a_5719_);
v_a_5948_ = lean_ctor_get(v___x_5941_, 0);
v_isSharedCheck_5955_ = !lean_is_exclusive(v___x_5941_);
if (v_isSharedCheck_5955_ == 0)
{
v___x_5950_ = v___x_5941_;
v_isShared_5951_ = v_isSharedCheck_5955_;
goto v_resetjp_5949_;
}
else
{
lean_inc(v_a_5948_);
lean_dec(v___x_5941_);
v___x_5950_ = lean_box(0);
v_isShared_5951_ = v_isSharedCheck_5955_;
goto v_resetjp_5949_;
}
v_resetjp_5949_:
{
lean_object* v___x_5953_; 
if (v_isShared_5951_ == 0)
{
v___x_5953_ = v___x_5950_;
goto v_reusejp_5952_;
}
else
{
lean_object* v_reuseFailAlloc_5954_; 
v_reuseFailAlloc_5954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5954_, 0, v_a_5948_);
v___x_5953_ = v_reuseFailAlloc_5954_;
goto v_reusejp_5952_;
}
v_reusejp_5952_:
{
return v___x_5953_;
}
}
}
}
else
{
lean_object* v_a_5956_; lean_object* v___x_5958_; uint8_t v_isShared_5959_; uint8_t v_isSharedCheck_5963_; 
lean_dec(v_a_5938_);
lean_dec(v_v_5896_);
lean_dec(v_u_5895_);
lean_dec_ref(v_h_5841_);
lean_dec(v_a_5719_);
v_a_5956_ = lean_ctor_get(v___x_5939_, 0);
v_isSharedCheck_5963_ = !lean_is_exclusive(v___x_5939_);
if (v_isSharedCheck_5963_ == 0)
{
v___x_5958_ = v___x_5939_;
v_isShared_5959_ = v_isSharedCheck_5963_;
goto v_resetjp_5957_;
}
else
{
lean_inc(v_a_5956_);
lean_dec(v___x_5939_);
v___x_5958_ = lean_box(0);
v_isShared_5959_ = v_isSharedCheck_5963_;
goto v_resetjp_5957_;
}
v_resetjp_5957_:
{
lean_object* v___x_5961_; 
if (v_isShared_5959_ == 0)
{
v___x_5961_ = v___x_5958_;
goto v_reusejp_5960_;
}
else
{
lean_object* v_reuseFailAlloc_5962_; 
v_reuseFailAlloc_5962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5962_, 0, v_a_5956_);
v___x_5961_ = v_reuseFailAlloc_5962_;
goto v_reusejp_5960_;
}
v_reusejp_5960_:
{
return v___x_5961_;
}
}
}
}
else
{
lean_object* v_a_5964_; lean_object* v___x_5966_; uint8_t v_isShared_5967_; uint8_t v_isSharedCheck_5971_; 
lean_dec(v_v_5896_);
lean_dec(v_u_5895_);
lean_dec_ref(v_h_5841_);
lean_dec(v_a_5719_);
v_a_5964_ = lean_ctor_get(v___x_5937_, 0);
v_isSharedCheck_5971_ = !lean_is_exclusive(v___x_5937_);
if (v_isSharedCheck_5971_ == 0)
{
v___x_5966_ = v___x_5937_;
v_isShared_5967_ = v_isSharedCheck_5971_;
goto v_resetjp_5965_;
}
else
{
lean_inc(v_a_5964_);
lean_dec(v___x_5937_);
v___x_5966_ = lean_box(0);
v_isShared_5967_ = v_isSharedCheck_5971_;
goto v_resetjp_5965_;
}
v_resetjp_5965_:
{
lean_object* v___x_5969_; 
if (v_isShared_5967_ == 0)
{
v___x_5969_ = v___x_5966_;
goto v_reusejp_5968_;
}
else
{
lean_object* v_reuseFailAlloc_5970_; 
v_reuseFailAlloc_5970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5970_, 0, v_a_5964_);
v___x_5969_ = v_reuseFailAlloc_5970_;
goto v_reusejp_5968_;
}
v_reusejp_5968_:
{
return v___x_5969_;
}
}
}
}
}
else
{
lean_object* v_a_5972_; lean_object* v___x_5974_; uint8_t v_isShared_5975_; uint8_t v_isSharedCheck_5979_; 
lean_dec(v_v_5896_);
lean_dec(v_u_5895_);
lean_dec_ref(v_h_5841_);
lean_dec(v_a_5719_);
v_a_5972_ = lean_ctor_get(v___x_5897_, 0);
v_isSharedCheck_5979_ = !lean_is_exclusive(v___x_5897_);
if (v_isSharedCheck_5979_ == 0)
{
v___x_5974_ = v___x_5897_;
v_isShared_5975_ = v_isSharedCheck_5979_;
goto v_resetjp_5973_;
}
else
{
lean_inc(v_a_5972_);
lean_dec(v___x_5897_);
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
}
else
{
uint8_t v_kind_5980_; 
lean_dec(v_a_5854_);
v_kind_5980_ = lean_ctor_get_uint8(v_c_5596_, sizeof(void*)*5);
if (v_kind_5980_ == 1)
{
lean_object* v_u_5981_; lean_object* v_v_5982_; lean_object* v_k_5983_; lean_object* v___x_5984_; 
v_u_5981_ = lean_ctor_get(v_c_5596_, 0);
lean_inc(v_u_5981_);
v_v_5982_ = lean_ctor_get(v_c_5596_, 1);
lean_inc(v_v_5982_);
v_k_5983_ = lean_ctor_get(v_c_5596_, 2);
lean_inc(v_k_5983_);
lean_dec_ref(v_c_5596_);
v___x_5984_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__23));
v___y_5782_ = v___y_5843_;
v___y_5783_ = v___y_5848_;
v___y_5784_ = v___y_5844_;
v___y_5785_ = v___y_5845_;
v___y_5786_ = v___y_5842_;
v___y_5787_ = v___y_5846_;
v___y_5788_ = v___y_5851_;
v___y_5789_ = v_u_5981_;
v___y_5790_ = v___y_5852_;
v___y_5791_ = v_k_5983_;
v___y_5792_ = v___y_5849_;
v___y_5793_ = v___y_5850_;
v___y_5794_ = v_h_5841_;
v___y_5795_ = v_kind_5980_;
v___y_5796_ = v_v_5982_;
v___y_5797_ = v___y_5847_;
v___y_5798_ = v___x_5984_;
goto v___jp_5781_;
}
else
{
lean_object* v_u_5985_; lean_object* v_v_5986_; lean_object* v_k_5987_; lean_object* v___x_5988_; 
v_u_5985_ = lean_ctor_get(v_c_5596_, 0);
lean_inc(v_u_5985_);
v_v_5986_ = lean_ctor_get(v_c_5596_, 1);
lean_inc(v_v_5986_);
v_k_5987_ = lean_ctor_get(v_c_5596_, 2);
lean_inc(v_k_5987_);
lean_dec_ref(v_c_5596_);
v___x_5988_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__25));
v___y_5782_ = v___y_5843_;
v___y_5783_ = v___y_5848_;
v___y_5784_ = v___y_5844_;
v___y_5785_ = v___y_5845_;
v___y_5786_ = v___y_5842_;
v___y_5787_ = v___y_5846_;
v___y_5788_ = v___y_5851_;
v___y_5789_ = v_u_5985_;
v___y_5790_ = v___y_5852_;
v___y_5791_ = v_k_5987_;
v___y_5792_ = v___y_5849_;
v___y_5793_ = v___y_5850_;
v___y_5794_ = v_h_5841_;
v___y_5795_ = v_kind_5980_;
v___y_5796_ = v_v_5986_;
v___y_5797_ = v___y_5847_;
v___y_5798_ = v___x_5988_;
goto v___jp_5781_;
}
}
}
else
{
lean_object* v_a_5989_; lean_object* v___x_5991_; uint8_t v_isShared_5992_; uint8_t v_isSharedCheck_5996_; 
lean_dec_ref(v_h_5841_);
lean_dec(v_a_5719_);
lean_dec_ref(v_c_5596_);
v_a_5989_ = lean_ctor_get(v___x_5853_, 0);
v_isSharedCheck_5996_ = !lean_is_exclusive(v___x_5853_);
if (v_isSharedCheck_5996_ == 0)
{
v___x_5991_ = v___x_5853_;
v_isShared_5992_ = v_isSharedCheck_5996_;
goto v_resetjp_5990_;
}
else
{
lean_inc(v_a_5989_);
lean_dec(v___x_5853_);
v___x_5991_ = lean_box(0);
v_isShared_5992_ = v_isSharedCheck_5996_;
goto v_resetjp_5990_;
}
v_resetjp_5990_:
{
lean_object* v___x_5994_; 
if (v_isShared_5992_ == 0)
{
v___x_5994_ = v___x_5991_;
goto v_reusejp_5993_;
}
else
{
lean_object* v_reuseFailAlloc_5995_; 
v_reuseFailAlloc_5995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5995_, 0, v_a_5989_);
v___x_5994_ = v_reuseFailAlloc_5995_;
goto v_reusejp_5993_;
}
v_reusejp_5993_:
{
return v___x_5994_;
}
}
}
}
v___jp_5997_:
{
lean_object* v_h_x3f_6009_; 
v_h_x3f_6009_ = lean_ctor_get(v_c_5596_, 4);
if (lean_obj_tag(v_h_x3f_6009_) == 1)
{
lean_object* v_e_6010_; lean_object* v_val_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; 
v_e_6010_ = lean_ctor_get(v_c_5596_, 3);
v_val_6011_ = lean_ctor_get(v_h_x3f_6009_, 0);
v___x_6012_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__28);
lean_inc_ref(v_e_5597_);
v___x_6013_ = l_Lean_Meta_mkOfEqFalseCore(v_e_5597_, v_he_5598_);
lean_inc(v_val_6011_);
lean_inc_ref(v_e_6010_);
v___x_6014_ = l_Lean_mkApp4(v___x_6012_, v_e_5597_, v_e_6010_, v_val_6011_, v___x_6013_);
v_h_5841_ = v___x_6014_;
v___y_5842_ = v___y_5998_;
v___y_5843_ = v___y_5999_;
v___y_5844_ = v___y_6000_;
v___y_5845_ = v___y_6001_;
v___y_5846_ = v___y_6002_;
v___y_5847_ = v___y_6003_;
v___y_5848_ = v___y_6004_;
v___y_5849_ = v___y_6005_;
v___y_5850_ = v___y_6006_;
v___y_5851_ = v___y_6007_;
v___y_5852_ = v___y_6008_;
goto v___jp_5840_;
}
else
{
lean_object* v___x_6015_; 
v___x_6015_ = l_Lean_Meta_mkOfEqFalseCore(v_e_5597_, v_he_5598_);
v_h_5841_ = v___x_6015_;
v___y_5842_ = v___y_5998_;
v___y_5843_ = v___y_5999_;
v___y_5844_ = v___y_6000_;
v___y_5845_ = v___y_6001_;
v___y_5846_ = v___y_6002_;
v___y_5847_ = v___y_6003_;
v___y_5848_ = v___y_6004_;
v___y_5849_ = v___y_6005_;
v___y_5850_ = v___y_6006_;
v___y_5851_ = v___y_6007_;
v___y_5852_ = v___y_6008_;
goto v___jp_5840_;
}
}
}
}
else
{
lean_object* v_a_6042_; lean_object* v___x_6044_; uint8_t v_isShared_6045_; uint8_t v_isSharedCheck_6049_; 
lean_dec_ref(v_he_5598_);
lean_dec_ref(v_e_5597_);
lean_dec_ref(v_c_5596_);
v_a_6042_ = lean_ctor_get(v___x_5718_, 0);
v_isSharedCheck_6049_ = !lean_is_exclusive(v___x_5718_);
if (v_isSharedCheck_6049_ == 0)
{
v___x_6044_ = v___x_5718_;
v_isShared_6045_ = v_isSharedCheck_6049_;
goto v_resetjp_6043_;
}
else
{
lean_inc(v_a_6042_);
lean_dec(v___x_5718_);
v___x_6044_ = lean_box(0);
v_isShared_6045_ = v_isSharedCheck_6049_;
goto v_resetjp_6043_;
}
v_resetjp_6043_:
{
lean_object* v___x_6047_; 
if (v_isShared_6045_ == 0)
{
v___x_6047_ = v___x_6044_;
goto v_reusejp_6046_;
}
else
{
lean_object* v_reuseFailAlloc_6048_; 
v_reuseFailAlloc_6048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6048_, 0, v_a_6042_);
v___x_6047_ = v_reuseFailAlloc_6048_;
goto v_reusejp_6046_;
}
v_reusejp_6046_:
{
return v___x_6047_;
}
}
}
v___jp_5611_:
{
lean_object* v___x_5628_; lean_object* v___x_5629_; 
v___x_5628_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5628_, 0, v_k_x27_5614_);
lean_ctor_set_uint8(v___x_5628_, sizeof(void*)*1, v_strict_5616_);
v___x_5629_ = l_Lean_Meta_Grind_Order_addEdge(v___y_5613_, v___y_5612_, v___x_5628_, v_h_5615_, v___y_5617_, v___y_5618_, v___y_5619_, v___y_5620_, v___y_5621_, v___y_5622_, v___y_5623_, v___y_5624_, v___y_5625_, v___y_5626_, v___y_5627_);
return v___x_5629_;
}
v___jp_5630_:
{
lean_object* v___x_5652_; uint8_t v___x_5653_; 
lean_inc_ref(v___y_5647_);
v___x_5652_ = l_Lean_mkApp6(v___y_5647_, v___y_5641_, v___y_5635_, v___y_5637_, v___y_5651_, v___y_5644_, v___y_5649_);
v___x_5653_ = 0;
v___y_5612_ = v___y_5640_;
v___y_5613_ = v___y_5648_;
v_k_x27_5614_ = v___y_5643_;
v_h_5615_ = v___x_5652_;
v_strict_5616_ = v___x_5653_;
v___y_5617_ = v___y_5638_;
v___y_5618_ = v___y_5632_;
v___y_5619_ = v___y_5633_;
v___y_5620_ = v___y_5634_;
v___y_5621_ = v___y_5639_;
v___y_5622_ = v___y_5650_;
v___y_5623_ = v___y_5631_;
v___y_5624_ = v___y_5645_;
v___y_5625_ = v___y_5646_;
v___y_5626_ = v___y_5636_;
v___y_5627_ = v___y_5642_;
goto v___jp_5611_;
}
v___jp_5654_:
{
lean_object* v___x_5673_; 
v___x_5673_ = l_Lean_Meta_Grind_Order_isInt(v___y_5660_, v___y_5655_, v___y_5657_, v___y_5658_, v___y_5661_, v___y_5671_, v___y_5656_, v___y_5667_, v___y_5668_, v___y_5662_, v___y_5665_);
if (lean_obj_tag(v___x_5673_) == 0)
{
lean_object* v_a_5674_; uint8_t v___x_5675_; 
v_a_5674_ = lean_ctor_get(v___x_5673_, 0);
lean_inc(v_a_5674_);
lean_dec_ref_known(v___x_5673_, 1);
v___x_5675_ = lean_unbox(v_a_5674_);
lean_dec(v_a_5674_);
if (v___x_5675_ == 0)
{
lean_dec_ref(v___y_5666_);
lean_dec_ref(v___y_5659_);
v___y_5612_ = v___y_5664_;
v___y_5613_ = v___y_5669_;
v_k_x27_5614_ = v___y_5663_;
v_h_5615_ = v___y_5670_;
v_strict_5616_ = v___y_5672_;
v___y_5617_ = v___y_5660_;
v___y_5618_ = v___y_5655_;
v___y_5619_ = v___y_5657_;
v___y_5620_ = v___y_5658_;
v___y_5621_ = v___y_5661_;
v___y_5622_ = v___y_5671_;
v___y_5623_ = v___y_5656_;
v___y_5624_ = v___y_5667_;
v___y_5625_ = v___y_5668_;
v___y_5626_ = v___y_5662_;
v___y_5627_ = v___y_5665_;
goto v___jp_5611_;
}
else
{
if (v___y_5672_ == 0)
{
lean_dec_ref(v___y_5666_);
lean_dec_ref(v___y_5659_);
v___y_5612_ = v___y_5664_;
v___y_5613_ = v___y_5669_;
v_k_x27_5614_ = v___y_5663_;
v_h_5615_ = v___y_5670_;
v_strict_5616_ = v___y_5672_;
v___y_5617_ = v___y_5660_;
v___y_5618_ = v___y_5655_;
v___y_5619_ = v___y_5657_;
v___y_5620_ = v___y_5658_;
v___y_5621_ = v___y_5661_;
v___y_5622_ = v___y_5671_;
v___y_5623_ = v___y_5656_;
v___y_5624_ = v___y_5667_;
v___y_5625_ = v___y_5668_;
v___y_5626_ = v___y_5662_;
v___y_5627_ = v___y_5665_;
goto v___jp_5611_;
}
else
{
lean_object* v___x_5676_; 
v___x_5676_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5669_, v___y_5660_, v___y_5655_, v___y_5662_);
if (lean_obj_tag(v___x_5676_) == 0)
{
lean_object* v_a_5677_; lean_object* v___x_5678_; 
v_a_5677_ = lean_ctor_get(v___x_5676_, 0);
lean_inc(v_a_5677_);
lean_dec_ref_known(v___x_5676_, 1);
v___x_5678_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v___y_5664_, v___y_5660_, v___y_5655_, v___y_5662_);
if (lean_obj_tag(v___x_5678_) == 0)
{
lean_object* v_a_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; lean_object* v___x_5683_; uint8_t v___x_5684_; 
v_a_5679_ = lean_ctor_get(v___x_5678_, 0);
lean_inc(v_a_5679_);
lean_dec_ref_known(v___x_5678_, 1);
v___x_5680_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__2);
v___x_5681_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__3);
v___x_5682_ = lean_int_sub(v___y_5663_, v___x_5681_);
lean_dec(v___y_5663_);
v___x_5683_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_5684_ = lean_int_dec_le(v___x_5683_, v___x_5682_);
if (v___x_5684_ == 0)
{
lean_object* v___x_5685_; lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; 
v___x_5685_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__9);
v___x_5686_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__12);
v___x_5687_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___closed__15);
v___x_5688_ = lean_int_neg(v___x_5682_);
v___x_5689_ = l_Int_toNat(v___x_5688_);
lean_dec(v___x_5688_);
v___x_5690_ = l_Lean_instToExprInt_mkNat(v___x_5689_);
v___x_5691_ = l_Lean_mkApp3(v___x_5685_, v___x_5686_, v___x_5687_, v___x_5690_);
v___y_5631_ = v___y_5656_;
v___y_5632_ = v___y_5655_;
v___y_5633_ = v___y_5657_;
v___y_5634_ = v___y_5658_;
v___y_5635_ = v_a_5679_;
v___y_5636_ = v___y_5662_;
v___y_5637_ = v___y_5659_;
v___y_5638_ = v___y_5660_;
v___y_5639_ = v___y_5661_;
v___y_5640_ = v___y_5664_;
v___y_5641_ = v_a_5677_;
v___y_5642_ = v___y_5665_;
v___y_5643_ = v___x_5682_;
v___y_5644_ = v___y_5666_;
v___y_5645_ = v___y_5667_;
v___y_5646_ = v___y_5668_;
v___y_5647_ = v___x_5680_;
v___y_5648_ = v___y_5669_;
v___y_5649_ = v___y_5670_;
v___y_5650_ = v___y_5671_;
v___y_5651_ = v___x_5691_;
goto v___jp_5630_;
}
else
{
lean_object* v___x_5692_; lean_object* v___x_5693_; 
v___x_5692_ = l_Int_toNat(v___x_5682_);
v___x_5693_ = l_Lean_instToExprInt_mkNat(v___x_5692_);
v___y_5631_ = v___y_5656_;
v___y_5632_ = v___y_5655_;
v___y_5633_ = v___y_5657_;
v___y_5634_ = v___y_5658_;
v___y_5635_ = v_a_5679_;
v___y_5636_ = v___y_5662_;
v___y_5637_ = v___y_5659_;
v___y_5638_ = v___y_5660_;
v___y_5639_ = v___y_5661_;
v___y_5640_ = v___y_5664_;
v___y_5641_ = v_a_5677_;
v___y_5642_ = v___y_5665_;
v___y_5643_ = v___x_5682_;
v___y_5644_ = v___y_5666_;
v___y_5645_ = v___y_5667_;
v___y_5646_ = v___y_5668_;
v___y_5647_ = v___x_5680_;
v___y_5648_ = v___y_5669_;
v___y_5649_ = v___y_5670_;
v___y_5650_ = v___y_5671_;
v___y_5651_ = v___x_5693_;
goto v___jp_5630_;
}
}
else
{
lean_object* v_a_5694_; lean_object* v___x_5696_; uint8_t v_isShared_5697_; uint8_t v_isSharedCheck_5701_; 
lean_dec(v_a_5677_);
lean_dec_ref(v___y_5670_);
lean_dec(v___y_5669_);
lean_dec_ref(v___y_5666_);
lean_dec(v___y_5664_);
lean_dec(v___y_5663_);
lean_dec_ref(v___y_5659_);
v_a_5694_ = lean_ctor_get(v___x_5678_, 0);
v_isSharedCheck_5701_ = !lean_is_exclusive(v___x_5678_);
if (v_isSharedCheck_5701_ == 0)
{
v___x_5696_ = v___x_5678_;
v_isShared_5697_ = v_isSharedCheck_5701_;
goto v_resetjp_5695_;
}
else
{
lean_inc(v_a_5694_);
lean_dec(v___x_5678_);
v___x_5696_ = lean_box(0);
v_isShared_5697_ = v_isSharedCheck_5701_;
goto v_resetjp_5695_;
}
v_resetjp_5695_:
{
lean_object* v___x_5699_; 
if (v_isShared_5697_ == 0)
{
v___x_5699_ = v___x_5696_;
goto v_reusejp_5698_;
}
else
{
lean_object* v_reuseFailAlloc_5700_; 
v_reuseFailAlloc_5700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5700_, 0, v_a_5694_);
v___x_5699_ = v_reuseFailAlloc_5700_;
goto v_reusejp_5698_;
}
v_reusejp_5698_:
{
return v___x_5699_;
}
}
}
}
else
{
lean_object* v_a_5702_; lean_object* v___x_5704_; uint8_t v_isShared_5705_; uint8_t v_isSharedCheck_5709_; 
lean_dec_ref(v___y_5670_);
lean_dec(v___y_5669_);
lean_dec_ref(v___y_5666_);
lean_dec(v___y_5664_);
lean_dec(v___y_5663_);
lean_dec_ref(v___y_5659_);
v_a_5702_ = lean_ctor_get(v___x_5676_, 0);
v_isSharedCheck_5709_ = !lean_is_exclusive(v___x_5676_);
if (v_isSharedCheck_5709_ == 0)
{
v___x_5704_ = v___x_5676_;
v_isShared_5705_ = v_isSharedCheck_5709_;
goto v_resetjp_5703_;
}
else
{
lean_inc(v_a_5702_);
lean_dec(v___x_5676_);
v___x_5704_ = lean_box(0);
v_isShared_5705_ = v_isSharedCheck_5709_;
goto v_resetjp_5703_;
}
v_resetjp_5703_:
{
lean_object* v___x_5707_; 
if (v_isShared_5705_ == 0)
{
v___x_5707_ = v___x_5704_;
goto v_reusejp_5706_;
}
else
{
lean_object* v_reuseFailAlloc_5708_; 
v_reuseFailAlloc_5708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5708_, 0, v_a_5702_);
v___x_5707_ = v_reuseFailAlloc_5708_;
goto v_reusejp_5706_;
}
v_reusejp_5706_:
{
return v___x_5707_;
}
}
}
}
}
}
else
{
lean_object* v_a_5710_; lean_object* v___x_5712_; uint8_t v_isShared_5713_; uint8_t v_isSharedCheck_5717_; 
lean_dec_ref(v___y_5670_);
lean_dec(v___y_5669_);
lean_dec_ref(v___y_5666_);
lean_dec(v___y_5664_);
lean_dec(v___y_5663_);
lean_dec_ref(v___y_5659_);
v_a_5710_ = lean_ctor_get(v___x_5673_, 0);
v_isSharedCheck_5717_ = !lean_is_exclusive(v___x_5673_);
if (v_isSharedCheck_5717_ == 0)
{
v___x_5712_ = v___x_5673_;
v_isShared_5713_ = v_isSharedCheck_5717_;
goto v_resetjp_5711_;
}
else
{
lean_inc(v_a_5710_);
lean_dec(v___x_5673_);
v___x_5712_ = lean_box(0);
v_isShared_5713_ = v_isSharedCheck_5717_;
goto v_resetjp_5711_;
}
v_resetjp_5711_:
{
lean_object* v___x_5715_; 
if (v_isShared_5713_ == 0)
{
v___x_5715_ = v___x_5712_;
goto v_reusejp_5714_;
}
else
{
lean_object* v_reuseFailAlloc_5716_; 
v_reuseFailAlloc_5716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5716_, 0, v_a_5710_);
v___x_5715_ = v_reuseFailAlloc_5716_;
goto v_reusejp_5714_;
}
v_reusejp_5714_:
{
return v___x_5715_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse___boxed(lean_object* v_c_6050_, lean_object* v_e_6051_, lean_object* v_he_6052_, lean_object* v_a_6053_, lean_object* v_a_6054_, lean_object* v_a_6055_, lean_object* v_a_6056_, lean_object* v_a_6057_, lean_object* v_a_6058_, lean_object* v_a_6059_, lean_object* v_a_6060_, lean_object* v_a_6061_, lean_object* v_a_6062_, lean_object* v_a_6063_, lean_object* v_a_6064_){
_start:
{
lean_object* v_res_6065_; 
v_res_6065_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_c_6050_, v_e_6051_, v_he_6052_, v_a_6053_, v_a_6054_, v_a_6055_, v_a_6056_, v_a_6057_, v_a_6058_, v_a_6059_, v_a_6060_, v_a_6061_, v_a_6062_, v_a_6063_);
lean_dec(v_a_6063_);
lean_dec_ref(v_a_6062_);
lean_dec(v_a_6061_);
lean_dec_ref(v_a_6060_);
lean_dec(v_a_6059_);
lean_dec_ref(v_a_6058_);
lean_dec(v_a_6057_);
lean_dec_ref(v_a_6056_);
lean_dec(v_a_6055_);
lean_dec(v_a_6054_);
lean_dec(v_a_6053_);
return v_res_6065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(lean_object* v_e_6066_, lean_object* v_a_6067_, lean_object* v_a_6068_){
_start:
{
lean_object* v___x_6070_; 
v___x_6070_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6067_, v_a_6068_);
if (lean_obj_tag(v___x_6070_) == 0)
{
lean_object* v_a_6071_; lean_object* v___x_6073_; uint8_t v_isShared_6074_; uint8_t v_isSharedCheck_6080_; 
v_a_6071_ = lean_ctor_get(v___x_6070_, 0);
v_isSharedCheck_6080_ = !lean_is_exclusive(v___x_6070_);
if (v_isSharedCheck_6080_ == 0)
{
v___x_6073_ = v___x_6070_;
v_isShared_6074_ = v_isSharedCheck_6080_;
goto v_resetjp_6072_;
}
else
{
lean_inc(v_a_6071_);
lean_dec(v___x_6070_);
v___x_6073_ = lean_box(0);
v_isShared_6074_ = v_isSharedCheck_6080_;
goto v_resetjp_6072_;
}
v_resetjp_6072_:
{
lean_object* v_exprToStructId_6075_; lean_object* v___x_6076_; lean_object* v___x_6078_; 
v_exprToStructId_6075_ = lean_ctor_get(v_a_6071_, 2);
lean_inc_ref(v_exprToStructId_6075_);
lean_dec(v_a_6071_);
v___x_6076_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_exprToStructId_6075_, v_e_6066_);
lean_dec_ref(v_exprToStructId_6075_);
if (v_isShared_6074_ == 0)
{
lean_ctor_set(v___x_6073_, 0, v___x_6076_);
v___x_6078_ = v___x_6073_;
goto v_reusejp_6077_;
}
else
{
lean_object* v_reuseFailAlloc_6079_; 
v_reuseFailAlloc_6079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6079_, 0, v___x_6076_);
v___x_6078_ = v_reuseFailAlloc_6079_;
goto v_reusejp_6077_;
}
v_reusejp_6077_:
{
return v___x_6078_;
}
}
}
else
{
lean_object* v_a_6081_; lean_object* v___x_6083_; uint8_t v_isShared_6084_; uint8_t v_isSharedCheck_6088_; 
v_a_6081_ = lean_ctor_get(v___x_6070_, 0);
v_isSharedCheck_6088_ = !lean_is_exclusive(v___x_6070_);
if (v_isSharedCheck_6088_ == 0)
{
v___x_6083_ = v___x_6070_;
v_isShared_6084_ = v_isSharedCheck_6088_;
goto v_resetjp_6082_;
}
else
{
lean_inc(v_a_6081_);
lean_dec(v___x_6070_);
v___x_6083_ = lean_box(0);
v_isShared_6084_ = v_isSharedCheck_6088_;
goto v_resetjp_6082_;
}
v_resetjp_6082_:
{
lean_object* v___x_6086_; 
if (v_isShared_6084_ == 0)
{
v___x_6086_ = v___x_6083_;
goto v_reusejp_6085_;
}
else
{
lean_object* v_reuseFailAlloc_6087_; 
v_reuseFailAlloc_6087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6087_, 0, v_a_6081_);
v___x_6086_ = v_reuseFailAlloc_6087_;
goto v_reusejp_6085_;
}
v_reusejp_6085_:
{
return v___x_6086_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg___boxed(lean_object* v_e_6089_, lean_object* v_a_6090_, lean_object* v_a_6091_, lean_object* v_a_6092_){
_start:
{
lean_object* v_res_6093_; 
v_res_6093_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_6089_, v_a_6090_, v_a_6091_);
lean_dec_ref(v_a_6091_);
lean_dec(v_a_6090_);
lean_dec_ref(v_e_6089_);
return v_res_6093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(lean_object* v_e_6094_, lean_object* v_a_6095_, lean_object* v_a_6096_, lean_object* v_a_6097_, lean_object* v_a_6098_, lean_object* v_a_6099_, lean_object* v_a_6100_, lean_object* v_a_6101_, lean_object* v_a_6102_, lean_object* v_a_6103_, lean_object* v_a_6104_){
_start:
{
lean_object* v___x_6106_; 
v___x_6106_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_6094_, v_a_6095_, v_a_6103_);
return v___x_6106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___boxed(lean_object* v_e_6107_, lean_object* v_a_6108_, lean_object* v_a_6109_, lean_object* v_a_6110_, lean_object* v_a_6111_, lean_object* v_a_6112_, lean_object* v_a_6113_, lean_object* v_a_6114_, lean_object* v_a_6115_, lean_object* v_a_6116_, lean_object* v_a_6117_, lean_object* v_a_6118_){
_start:
{
lean_object* v_res_6119_; 
v_res_6119_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f(v_e_6107_, v_a_6108_, v_a_6109_, v_a_6110_, v_a_6111_, v_a_6112_, v_a_6113_, v_a_6114_, v_a_6115_, v_a_6116_, v_a_6117_);
lean_dec(v_a_6117_);
lean_dec_ref(v_a_6116_);
lean_dec(v_a_6115_);
lean_dec_ref(v_a_6114_);
lean_dec(v_a_6113_);
lean_dec_ref(v_a_6112_);
lean_dec(v_a_6111_);
lean_dec_ref(v_a_6110_);
lean_dec(v_a_6109_);
lean_dec(v_a_6108_);
lean_dec_ref(v_e_6107_);
return v_res_6119_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2(void){
_start:
{
lean_object* v___x_6126_; lean_object* v___x_6127_; lean_object* v___x_6128_; 
v___x_6126_ = lean_box(0);
v___x_6127_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__1));
v___x_6128_ = l_Lean_mkConst(v___x_6127_, v___x_6126_);
return v___x_6128_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5(void){
_start:
{
lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v___x_6137_; 
v___x_6135_ = lean_box(0);
v___x_6136_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__4));
v___x_6137_ = l_Lean_mkConst(v___x_6136_, v___x_6135_);
return v___x_6137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(lean_object* v_e_6138_, lean_object* v_e_x27_6139_, lean_object* v_he_x3f_6140_, lean_object* v_a_6141_, lean_object* v_a_6142_, lean_object* v_a_6143_, lean_object* v_a_6144_, lean_object* v_a_6145_, lean_object* v_a_6146_, lean_object* v_a_6147_, lean_object* v_a_6148_, lean_object* v_a_6149_, lean_object* v_a_6150_){
_start:
{
lean_object* v___x_6152_; 
v___x_6152_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_e_x27_6139_, v_a_6141_, v_a_6149_);
if (lean_obj_tag(v___x_6152_) == 0)
{
lean_object* v_a_6153_; lean_object* v___x_6155_; uint8_t v_isShared_6156_; uint8_t v_isSharedCheck_6243_; 
v_a_6153_ = lean_ctor_get(v___x_6152_, 0);
v_isSharedCheck_6243_ = !lean_is_exclusive(v___x_6152_);
if (v_isSharedCheck_6243_ == 0)
{
v___x_6155_ = v___x_6152_;
v_isShared_6156_ = v_isSharedCheck_6243_;
goto v_resetjp_6154_;
}
else
{
lean_inc(v_a_6153_);
lean_dec(v___x_6152_);
v___x_6155_ = lean_box(0);
v_isShared_6156_ = v_isSharedCheck_6243_;
goto v_resetjp_6154_;
}
v_resetjp_6154_:
{
if (lean_obj_tag(v_a_6153_) == 1)
{
lean_object* v_val_6157_; lean_object* v___x_6158_; 
lean_del_object(v___x_6155_);
v_val_6157_ = lean_ctor_get(v_a_6153_, 0);
lean_inc(v_val_6157_);
lean_dec_ref_known(v_a_6153_, 1);
v___x_6158_ = l_Lean_Meta_Grind_Order_getCnstr_x3f___redArg(v_e_x27_6139_, v_val_6157_, v_a_6141_, v_a_6149_);
if (lean_obj_tag(v___x_6158_) == 0)
{
lean_object* v_a_6159_; lean_object* v___x_6161_; uint8_t v_isShared_6162_; uint8_t v_isSharedCheck_6230_; 
v_a_6159_ = lean_ctor_get(v___x_6158_, 0);
v_isSharedCheck_6230_ = !lean_is_exclusive(v___x_6158_);
if (v_isSharedCheck_6230_ == 0)
{
v___x_6161_ = v___x_6158_;
v_isShared_6162_ = v_isSharedCheck_6230_;
goto v_resetjp_6160_;
}
else
{
lean_inc(v_a_6159_);
lean_dec(v___x_6158_);
v___x_6161_ = lean_box(0);
v_isShared_6162_ = v_isSharedCheck_6230_;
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
lean_inc_ref(v_e_6138_);
v___x_6164_ = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_6138_, v_a_6141_, v_a_6145_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
if (lean_obj_tag(v___x_6164_) == 0)
{
lean_object* v_a_6165_; uint8_t v___x_6166_; 
v_a_6165_ = lean_ctor_get(v___x_6164_, 0);
lean_inc(v_a_6165_);
lean_dec_ref_known(v___x_6164_, 1);
v___x_6166_ = lean_unbox(v_a_6165_);
lean_dec(v_a_6165_);
if (v___x_6166_ == 0)
{
lean_object* v___x_6167_; 
lean_inc_ref(v_e_6138_);
v___x_6167_ = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_6138_, v_a_6141_, v_a_6145_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
if (lean_obj_tag(v___x_6167_) == 0)
{
lean_object* v_a_6168_; lean_object* v___x_6170_; uint8_t v_isShared_6171_; uint8_t v_isSharedCheck_6193_; 
v_a_6168_ = lean_ctor_get(v___x_6167_, 0);
v_isSharedCheck_6193_ = !lean_is_exclusive(v___x_6167_);
if (v_isSharedCheck_6193_ == 0)
{
v___x_6170_ = v___x_6167_;
v_isShared_6171_ = v_isSharedCheck_6193_;
goto v_resetjp_6169_;
}
else
{
lean_inc(v_a_6168_);
lean_dec(v___x_6167_);
v___x_6170_ = lean_box(0);
v_isShared_6171_ = v_isSharedCheck_6193_;
goto v_resetjp_6169_;
}
v_resetjp_6169_:
{
uint8_t v___x_6172_; 
v___x_6172_ = lean_unbox(v_a_6168_);
lean_dec(v_a_6168_);
if (v___x_6172_ == 0)
{
lean_object* v___x_6173_; lean_object* v___x_6175_; 
lean_dec(v_val_6163_);
lean_dec(v_val_6157_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v___x_6173_ = lean_box(0);
if (v_isShared_6171_ == 0)
{
lean_ctor_set(v___x_6170_, 0, v___x_6173_);
v___x_6175_ = v___x_6170_;
goto v_reusejp_6174_;
}
else
{
lean_object* v_reuseFailAlloc_6176_; 
v_reuseFailAlloc_6176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6176_, 0, v___x_6173_);
v___x_6175_ = v_reuseFailAlloc_6176_;
goto v_reusejp_6174_;
}
v_reusejp_6174_:
{
return v___x_6175_;
}
}
else
{
lean_object* v___x_6177_; 
lean_del_object(v___x_6170_);
lean_inc_ref(v_e_6138_);
v___x_6177_ = l_Lean_Meta_Grind_mkEqFalseProof(v_e_6138_, v_a_6141_, v_a_6142_, v_a_6143_, v_a_6144_, v_a_6145_, v_a_6146_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
if (lean_obj_tag(v___x_6177_) == 0)
{
if (lean_obj_tag(v_he_x3f_6140_) == 1)
{
lean_object* v_a_6178_; lean_object* v_val_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; lean_object* v___x_6182_; 
v_a_6178_ = lean_ctor_get(v___x_6177_, 0);
lean_inc(v_a_6178_);
lean_dec_ref_known(v___x_6177_, 1);
v_val_6179_ = lean_ctor_get(v_he_x3f_6140_, 0);
lean_inc(v_val_6179_);
lean_dec_ref_known(v_he_x3f_6140_, 1);
v___x_6180_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__2);
lean_inc_ref(v_e_x27_6139_);
v___x_6181_ = l_Lean_mkApp4(v___x_6180_, v_e_6138_, v_e_x27_6139_, v_val_6179_, v_a_6178_);
v___x_6182_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_6163_, v_e_x27_6139_, v___x_6181_, v_val_6157_, v_a_6141_, v_a_6142_, v_a_6143_, v_a_6144_, v_a_6145_, v_a_6146_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
lean_dec(v_val_6157_);
return v___x_6182_;
}
else
{
lean_object* v_a_6183_; lean_object* v___x_6184_; 
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_6138_);
v_a_6183_ = lean_ctor_get(v___x_6177_, 0);
lean_inc(v_a_6183_);
lean_dec_ref_known(v___x_6177_, 1);
v___x_6184_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqFalse(v_val_6163_, v_e_x27_6139_, v_a_6183_, v_val_6157_, v_a_6141_, v_a_6142_, v_a_6143_, v_a_6144_, v_a_6145_, v_a_6146_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
lean_dec(v_val_6157_);
return v___x_6184_;
}
}
else
{
lean_object* v_a_6185_; lean_object* v___x_6187_; uint8_t v_isShared_6188_; uint8_t v_isSharedCheck_6192_; 
lean_dec(v_val_6163_);
lean_dec(v_val_6157_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v_a_6185_ = lean_ctor_get(v___x_6177_, 0);
v_isSharedCheck_6192_ = !lean_is_exclusive(v___x_6177_);
if (v_isSharedCheck_6192_ == 0)
{
v___x_6187_ = v___x_6177_;
v_isShared_6188_ = v_isSharedCheck_6192_;
goto v_resetjp_6186_;
}
else
{
lean_inc(v_a_6185_);
lean_dec(v___x_6177_);
v___x_6187_ = lean_box(0);
v_isShared_6188_ = v_isSharedCheck_6192_;
goto v_resetjp_6186_;
}
v_resetjp_6186_:
{
lean_object* v___x_6190_; 
if (v_isShared_6188_ == 0)
{
v___x_6190_ = v___x_6187_;
goto v_reusejp_6189_;
}
else
{
lean_object* v_reuseFailAlloc_6191_; 
v_reuseFailAlloc_6191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6191_, 0, v_a_6185_);
v___x_6190_ = v_reuseFailAlloc_6191_;
goto v_reusejp_6189_;
}
v_reusejp_6189_:
{
return v___x_6190_;
}
}
}
}
}
}
else
{
lean_object* v_a_6194_; lean_object* v___x_6196_; uint8_t v_isShared_6197_; uint8_t v_isSharedCheck_6201_; 
lean_dec(v_val_6163_);
lean_dec(v_val_6157_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v_a_6194_ = lean_ctor_get(v___x_6167_, 0);
v_isSharedCheck_6201_ = !lean_is_exclusive(v___x_6167_);
if (v_isSharedCheck_6201_ == 0)
{
v___x_6196_ = v___x_6167_;
v_isShared_6197_ = v_isSharedCheck_6201_;
goto v_resetjp_6195_;
}
else
{
lean_inc(v_a_6194_);
lean_dec(v___x_6167_);
v___x_6196_ = lean_box(0);
v_isShared_6197_ = v_isSharedCheck_6201_;
goto v_resetjp_6195_;
}
v_resetjp_6195_:
{
lean_object* v___x_6199_; 
if (v_isShared_6197_ == 0)
{
v___x_6199_ = v___x_6196_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6200_; 
v_reuseFailAlloc_6200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6200_, 0, v_a_6194_);
v___x_6199_ = v_reuseFailAlloc_6200_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
return v___x_6199_;
}
}
}
}
else
{
lean_object* v___x_6202_; 
lean_inc_ref(v_e_6138_);
v___x_6202_ = l_Lean_Meta_Grind_mkEqTrueProof(v_e_6138_, v_a_6141_, v_a_6142_, v_a_6143_, v_a_6144_, v_a_6145_, v_a_6146_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
if (lean_obj_tag(v___x_6202_) == 0)
{
if (lean_obj_tag(v_he_x3f_6140_) == 1)
{
lean_object* v_a_6203_; lean_object* v_val_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; 
v_a_6203_ = lean_ctor_get(v___x_6202_, 0);
lean_inc(v_a_6203_);
lean_dec_ref_known(v___x_6202_, 1);
v_val_6204_ = lean_ctor_get(v_he_x3f_6140_, 0);
lean_inc(v_val_6204_);
lean_dec_ref_known(v_he_x3f_6140_, 1);
v___x_6205_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___closed__5);
lean_inc_ref(v_e_x27_6139_);
v___x_6206_ = l_Lean_mkApp4(v___x_6205_, v_e_6138_, v_e_x27_6139_, v_val_6204_, v_a_6203_);
v___x_6207_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_6163_, v_e_x27_6139_, v___x_6206_, v_val_6157_, v_a_6141_, v_a_6142_, v_a_6143_, v_a_6144_, v_a_6145_, v_a_6146_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
lean_dec(v_val_6157_);
return v___x_6207_;
}
else
{
lean_object* v_a_6208_; lean_object* v___x_6209_; 
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_6138_);
v_a_6208_ = lean_ctor_get(v___x_6202_, 0);
lean_inc(v_a_6208_);
lean_dec_ref_known(v___x_6202_, 1);
v___x_6209_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue(v_val_6163_, v_e_x27_6139_, v_a_6208_, v_val_6157_, v_a_6141_, v_a_6142_, v_a_6143_, v_a_6144_, v_a_6145_, v_a_6146_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_);
lean_dec(v_val_6157_);
return v___x_6209_;
}
}
else
{
lean_object* v_a_6210_; lean_object* v___x_6212_; uint8_t v_isShared_6213_; uint8_t v_isSharedCheck_6217_; 
lean_dec(v_val_6163_);
lean_dec(v_val_6157_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v_a_6210_ = lean_ctor_get(v___x_6202_, 0);
v_isSharedCheck_6217_ = !lean_is_exclusive(v___x_6202_);
if (v_isSharedCheck_6217_ == 0)
{
v___x_6212_ = v___x_6202_;
v_isShared_6213_ = v_isSharedCheck_6217_;
goto v_resetjp_6211_;
}
else
{
lean_inc(v_a_6210_);
lean_dec(v___x_6202_);
v___x_6212_ = lean_box(0);
v_isShared_6213_ = v_isSharedCheck_6217_;
goto v_resetjp_6211_;
}
v_resetjp_6211_:
{
lean_object* v___x_6215_; 
if (v_isShared_6213_ == 0)
{
v___x_6215_ = v___x_6212_;
goto v_reusejp_6214_;
}
else
{
lean_object* v_reuseFailAlloc_6216_; 
v_reuseFailAlloc_6216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6216_, 0, v_a_6210_);
v___x_6215_ = v_reuseFailAlloc_6216_;
goto v_reusejp_6214_;
}
v_reusejp_6214_:
{
return v___x_6215_;
}
}
}
}
}
else
{
lean_object* v_a_6218_; lean_object* v___x_6220_; uint8_t v_isShared_6221_; uint8_t v_isSharedCheck_6225_; 
lean_dec(v_val_6163_);
lean_dec(v_val_6157_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v_a_6218_ = lean_ctor_get(v___x_6164_, 0);
v_isSharedCheck_6225_ = !lean_is_exclusive(v___x_6164_);
if (v_isSharedCheck_6225_ == 0)
{
v___x_6220_ = v___x_6164_;
v_isShared_6221_ = v_isSharedCheck_6225_;
goto v_resetjp_6219_;
}
else
{
lean_inc(v_a_6218_);
lean_dec(v___x_6164_);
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
lean_object* v___x_6226_; lean_object* v___x_6228_; 
lean_dec(v_a_6159_);
lean_dec(v_val_6157_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v___x_6226_ = lean_box(0);
if (v_isShared_6162_ == 0)
{
lean_ctor_set(v___x_6161_, 0, v___x_6226_);
v___x_6228_ = v___x_6161_;
goto v_reusejp_6227_;
}
else
{
lean_object* v_reuseFailAlloc_6229_; 
v_reuseFailAlloc_6229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6229_, 0, v___x_6226_);
v___x_6228_ = v_reuseFailAlloc_6229_;
goto v_reusejp_6227_;
}
v_reusejp_6227_:
{
return v___x_6228_;
}
}
}
}
else
{
lean_object* v_a_6231_; lean_object* v___x_6233_; uint8_t v_isShared_6234_; uint8_t v_isSharedCheck_6238_; 
lean_dec(v_val_6157_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v_a_6231_ = lean_ctor_get(v___x_6158_, 0);
v_isSharedCheck_6238_ = !lean_is_exclusive(v___x_6158_);
if (v_isSharedCheck_6238_ == 0)
{
v___x_6233_ = v___x_6158_;
v_isShared_6234_ = v_isSharedCheck_6238_;
goto v_resetjp_6232_;
}
else
{
lean_inc(v_a_6231_);
lean_dec(v___x_6158_);
v___x_6233_ = lean_box(0);
v_isShared_6234_ = v_isSharedCheck_6238_;
goto v_resetjp_6232_;
}
v_resetjp_6232_:
{
lean_object* v___x_6236_; 
if (v_isShared_6234_ == 0)
{
v___x_6236_ = v___x_6233_;
goto v_reusejp_6235_;
}
else
{
lean_object* v_reuseFailAlloc_6237_; 
v_reuseFailAlloc_6237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6237_, 0, v_a_6231_);
v___x_6236_ = v_reuseFailAlloc_6237_;
goto v_reusejp_6235_;
}
v_reusejp_6235_:
{
return v___x_6236_;
}
}
}
}
else
{
lean_object* v___x_6239_; lean_object* v___x_6241_; 
lean_dec(v_a_6153_);
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v___x_6239_ = lean_box(0);
if (v_isShared_6156_ == 0)
{
lean_ctor_set(v___x_6155_, 0, v___x_6239_);
v___x_6241_ = v___x_6155_;
goto v_reusejp_6240_;
}
else
{
lean_object* v_reuseFailAlloc_6242_; 
v_reuseFailAlloc_6242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6242_, 0, v___x_6239_);
v___x_6241_ = v_reuseFailAlloc_6242_;
goto v_reusejp_6240_;
}
v_reusejp_6240_:
{
return v___x_6241_;
}
}
}
}
else
{
lean_object* v_a_6244_; lean_object* v___x_6246_; uint8_t v_isShared_6247_; uint8_t v_isSharedCheck_6251_; 
lean_dec(v_he_x3f_6140_);
lean_dec_ref(v_e_x27_6139_);
lean_dec_ref(v_e_6138_);
v_a_6244_ = lean_ctor_get(v___x_6152_, 0);
v_isSharedCheck_6251_ = !lean_is_exclusive(v___x_6152_);
if (v_isSharedCheck_6251_ == 0)
{
v___x_6246_ = v___x_6152_;
v_isShared_6247_ = v_isSharedCheck_6251_;
goto v_resetjp_6245_;
}
else
{
lean_inc(v_a_6244_);
lean_dec(v___x_6152_);
v___x_6246_ = lean_box(0);
v_isShared_6247_ = v_isSharedCheck_6251_;
goto v_resetjp_6245_;
}
v_resetjp_6245_:
{
lean_object* v___x_6249_; 
if (v_isShared_6247_ == 0)
{
v___x_6249_ = v___x_6246_;
goto v_reusejp_6248_;
}
else
{
lean_object* v_reuseFailAlloc_6250_; 
v_reuseFailAlloc_6250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6250_, 0, v_a_6244_);
v___x_6249_ = v_reuseFailAlloc_6250_;
goto v_reusejp_6248_;
}
v_reusejp_6248_:
{
return v___x_6249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go___boxed(lean_object* v_e_6252_, lean_object* v_e_x27_6253_, lean_object* v_he_x3f_6254_, lean_object* v_a_6255_, lean_object* v_a_6256_, lean_object* v_a_6257_, lean_object* v_a_6258_, lean_object* v_a_6259_, lean_object* v_a_6260_, lean_object* v_a_6261_, lean_object* v_a_6262_, lean_object* v_a_6263_, lean_object* v_a_6264_, lean_object* v_a_6265_){
_start:
{
lean_object* v_res_6266_; 
v_res_6266_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6252_, v_e_x27_6253_, v_he_x3f_6254_, v_a_6255_, v_a_6256_, v_a_6257_, v_a_6258_, v_a_6259_, v_a_6260_, v_a_6261_, v_a_6262_, v_a_6263_, v_a_6264_);
lean_dec(v_a_6264_);
lean_dec_ref(v_a_6263_);
lean_dec(v_a_6262_);
lean_dec_ref(v_a_6261_);
lean_dec(v_a_6260_);
lean_dec_ref(v_a_6259_);
lean_dec(v_a_6258_);
lean_dec_ref(v_a_6257_);
lean_dec(v_a_6256_);
lean_dec(v_a_6255_);
return v_res_6266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(lean_object* v_e_6267_, lean_object* v_a_6268_, lean_object* v_a_6269_, lean_object* v_a_6270_, lean_object* v_a_6271_, lean_object* v_a_6272_, lean_object* v_a_6273_, lean_object* v_a_6274_, lean_object* v_a_6275_, lean_object* v_a_6276_, lean_object* v_a_6277_){
_start:
{
lean_object* v___x_6279_; 
v___x_6279_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6268_, v_a_6276_);
if (lean_obj_tag(v___x_6279_) == 0)
{
lean_object* v_a_6280_; lean_object* v_termMap_6281_; lean_object* v___x_6282_; 
v_a_6280_ = lean_ctor_get(v___x_6279_, 0);
lean_inc(v_a_6280_);
lean_dec_ref_known(v___x_6279_, 1);
v_termMap_6281_ = lean_ctor_get(v_a_6280_, 3);
lean_inc_ref(v_termMap_6281_);
lean_dec(v_a_6280_);
v___x_6282_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_6281_, v_e_6267_);
lean_dec_ref(v_termMap_6281_);
if (lean_obj_tag(v___x_6282_) == 1)
{
lean_object* v_val_6283_; lean_object* v___x_6285_; uint8_t v_isShared_6286_; uint8_t v_isSharedCheck_6293_; 
v_val_6283_ = lean_ctor_get(v___x_6282_, 0);
v_isSharedCheck_6293_ = !lean_is_exclusive(v___x_6282_);
if (v_isSharedCheck_6293_ == 0)
{
v___x_6285_ = v___x_6282_;
v_isShared_6286_ = v_isSharedCheck_6293_;
goto v_resetjp_6284_;
}
else
{
lean_inc(v_val_6283_);
lean_dec(v___x_6282_);
v___x_6285_ = lean_box(0);
v_isShared_6286_ = v_isSharedCheck_6293_;
goto v_resetjp_6284_;
}
v_resetjp_6284_:
{
lean_object* v_e_6287_; lean_object* v_h_6288_; lean_object* v___x_6290_; 
v_e_6287_ = lean_ctor_get(v_val_6283_, 0);
lean_inc_ref(v_e_6287_);
v_h_6288_ = lean_ctor_get(v_val_6283_, 1);
lean_inc_ref(v_h_6288_);
lean_dec(v_val_6283_);
if (v_isShared_6286_ == 0)
{
lean_ctor_set(v___x_6285_, 0, v_h_6288_);
v___x_6290_ = v___x_6285_;
goto v_reusejp_6289_;
}
else
{
lean_object* v_reuseFailAlloc_6292_; 
v_reuseFailAlloc_6292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6292_, 0, v_h_6288_);
v___x_6290_ = v_reuseFailAlloc_6292_;
goto v_reusejp_6289_;
}
v_reusejp_6289_:
{
lean_object* v___x_6291_; 
v___x_6291_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6267_, v_e_6287_, v___x_6290_, v_a_6268_, v_a_6269_, v_a_6270_, v_a_6271_, v_a_6272_, v_a_6273_, v_a_6274_, v_a_6275_, v_a_6276_, v_a_6277_);
return v___x_6291_;
}
}
}
else
{
lean_object* v___x_6294_; lean_object* v___x_6295_; 
lean_dec(v___x_6282_);
v___x_6294_ = lean_box(0);
lean_inc_ref(v_e_6267_);
v___x_6295_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq_go(v_e_6267_, v_e_6267_, v___x_6294_, v_a_6268_, v_a_6269_, v_a_6270_, v_a_6271_, v_a_6272_, v_a_6273_, v_a_6274_, v_a_6275_, v_a_6276_, v_a_6277_);
return v___x_6295_;
}
}
else
{
lean_object* v_a_6296_; lean_object* v___x_6298_; uint8_t v_isShared_6299_; uint8_t v_isSharedCheck_6303_; 
lean_dec_ref(v_e_6267_);
v_a_6296_ = lean_ctor_get(v___x_6279_, 0);
v_isSharedCheck_6303_ = !lean_is_exclusive(v___x_6279_);
if (v_isSharedCheck_6303_ == 0)
{
v___x_6298_ = v___x_6279_;
v_isShared_6299_ = v_isSharedCheck_6303_;
goto v_resetjp_6297_;
}
else
{
lean_inc(v_a_6296_);
lean_dec(v___x_6279_);
v___x_6298_ = lean_box(0);
v_isShared_6299_ = v_isSharedCheck_6303_;
goto v_resetjp_6297_;
}
v_resetjp_6297_:
{
lean_object* v___x_6301_; 
if (v_isShared_6299_ == 0)
{
v___x_6301_ = v___x_6298_;
goto v_reusejp_6300_;
}
else
{
lean_object* v_reuseFailAlloc_6302_; 
v_reuseFailAlloc_6302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6302_, 0, v_a_6296_);
v___x_6301_ = v_reuseFailAlloc_6302_;
goto v_reusejp_6300_;
}
v_reusejp_6300_:
{
return v___x_6301_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq___boxed(lean_object* v_e_6304_, lean_object* v_a_6305_, lean_object* v_a_6306_, lean_object* v_a_6307_, lean_object* v_a_6308_, lean_object* v_a_6309_, lean_object* v_a_6310_, lean_object* v_a_6311_, lean_object* v_a_6312_, lean_object* v_a_6313_, lean_object* v_a_6314_, lean_object* v_a_6315_){
_start:
{
lean_object* v_res_6316_; 
v_res_6316_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6304_, v_a_6305_, v_a_6306_, v_a_6307_, v_a_6308_, v_a_6309_, v_a_6310_, v_a_6311_, v_a_6312_, v_a_6313_, v_a_6314_);
lean_dec(v_a_6314_);
lean_dec_ref(v_a_6313_);
lean_dec(v_a_6312_);
lean_dec_ref(v_a_6311_);
lean_dec(v_a_6310_);
lean_dec_ref(v_a_6309_);
lean_dec(v_a_6308_);
lean_dec_ref(v_a_6307_);
lean_dec(v_a_6306_);
lean_dec(v_a_6305_);
return v_res_6316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(lean_object* v_e_6317_, lean_object* v_a_6318_, lean_object* v_a_6319_, lean_object* v_a_6320_, lean_object* v_a_6321_, lean_object* v_a_6322_, lean_object* v_a_6323_, lean_object* v_a_6324_, lean_object* v_a_6325_, lean_object* v_a_6326_, lean_object* v_a_6327_){
_start:
{
lean_object* v___x_6329_; 
v___x_6329_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6317_, v_a_6318_, v_a_6319_, v_a_6320_, v_a_6321_, v_a_6322_, v_a_6323_, v_a_6324_, v_a_6325_, v_a_6326_, v_a_6327_);
return v___x_6329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___boxed(lean_object* v_e_6330_, lean_object* v_a_6331_, lean_object* v_a_6332_, lean_object* v_a_6333_, lean_object* v_a_6334_, lean_object* v_a_6335_, lean_object* v_a_6336_, lean_object* v_a_6337_, lean_object* v_a_6338_, lean_object* v_a_6339_, lean_object* v_a_6340_, lean_object* v_a_6341_){
_start:
{
lean_object* v_res_6342_; 
v_res_6342_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE(v_e_6330_, v_a_6331_, v_a_6332_, v_a_6333_, v_a_6334_, v_a_6335_, v_a_6336_, v_a_6337_, v_a_6338_, v_a_6339_, v_a_6340_);
lean_dec(v_a_6340_);
lean_dec_ref(v_a_6339_);
lean_dec(v_a_6338_);
lean_dec_ref(v_a_6337_);
lean_dec(v_a_6336_);
lean_dec_ref(v_a_6335_);
lean_dec(v_a_6334_);
lean_dec_ref(v_a_6333_);
lean_dec(v_a_6332_);
lean_dec(v_a_6331_);
return v_res_6342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_6350_; lean_object* v___x_6351_; lean_object* v___x_6352_; 
v___f_6350_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6351_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__3_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6352_ = l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_6351_, v___f_6350_);
return v___x_6352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9____boxed(lean_object* v_a_6353_){
_start:
{
lean_object* v_res_6354_; 
v_res_6354_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_();
return v_res_6354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(lean_object* v_e_6355_, lean_object* v_a_6356_, lean_object* v_a_6357_, lean_object* v_a_6358_, lean_object* v_a_6359_, lean_object* v_a_6360_, lean_object* v_a_6361_, lean_object* v_a_6362_, lean_object* v_a_6363_, lean_object* v_a_6364_, lean_object* v_a_6365_){
_start:
{
lean_object* v___x_6367_; 
v___x_6367_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateIneq(v_e_6355_, v_a_6356_, v_a_6357_, v_a_6358_, v_a_6359_, v_a_6360_, v_a_6361_, v_a_6362_, v_a_6363_, v_a_6364_, v_a_6365_);
return v___x_6367_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___boxed(lean_object* v_e_6368_, lean_object* v_a_6369_, lean_object* v_a_6370_, lean_object* v_a_6371_, lean_object* v_a_6372_, lean_object* v_a_6373_, lean_object* v_a_6374_, lean_object* v_a_6375_, lean_object* v_a_6376_, lean_object* v_a_6377_, lean_object* v_a_6378_, lean_object* v_a_6379_){
_start:
{
lean_object* v_res_6380_; 
v_res_6380_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT(v_e_6368_, v_a_6369_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_, v_a_6374_, v_a_6375_, v_a_6376_, v_a_6377_, v_a_6378_);
lean_dec(v_a_6378_);
lean_dec_ref(v_a_6377_);
lean_dec(v_a_6376_);
lean_dec_ref(v_a_6375_);
lean_dec(v_a_6374_);
lean_dec_ref(v_a_6373_);
lean_dec(v_a_6372_);
lean_dec_ref(v_a_6371_);
lean_dec(v_a_6370_);
lean_dec(v_a_6369_);
return v_res_6380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_(){
_start:
{
lean_object* v___f_6387_; lean_object* v___x_6388_; lean_object* v___x_6389_; 
v___f_6387_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_4281489886____hygCtx___hyg_9_));
v___x_6388_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1___closed__2_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_));
v___x_6389_ = l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_6388_, v___f_6387_);
return v___x_6389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9____boxed(lean_object* v_a_6390_){
_start:
{
lean_object* v_res_6391_; 
v_res_6391_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT___regBuiltin___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_propagateLT_declare__1_00___x40_Lean_Meta_Tactic_Grind_Order_Assert_1204040634____hygCtx___hyg_9_();
return v_res_6391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(lean_object* v_e_6392_, lean_object* v_a_6393_, lean_object* v_a_6394_){
_start:
{
lean_object* v___x_6396_; 
v___x_6396_ = l_Lean_Meta_Grind_Order_get_x27___redArg(v_a_6393_, v_a_6394_);
if (lean_obj_tag(v___x_6396_) == 0)
{
lean_object* v_a_6397_; lean_object* v___x_6399_; uint8_t v_isShared_6400_; uint8_t v_isSharedCheck_6406_; 
v_a_6397_ = lean_ctor_get(v___x_6396_, 0);
v_isSharedCheck_6406_ = !lean_is_exclusive(v___x_6396_);
if (v_isSharedCheck_6406_ == 0)
{
v___x_6399_ = v___x_6396_;
v_isShared_6400_ = v_isSharedCheck_6406_;
goto v_resetjp_6398_;
}
else
{
lean_inc(v_a_6397_);
lean_dec(v___x_6396_);
v___x_6399_ = lean_box(0);
v_isShared_6400_ = v_isSharedCheck_6406_;
goto v_resetjp_6398_;
}
v_resetjp_6398_:
{
lean_object* v_termMap_6401_; lean_object* v___x_6402_; lean_object* v___x_6404_; 
v_termMap_6401_ = lean_ctor_get(v_a_6397_, 3);
lean_inc_ref(v_termMap_6401_);
lean_dec(v_a_6397_);
v___x_6402_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_propagateEqTrue_spec__0___redArg(v_termMap_6401_, v_e_6392_);
lean_dec_ref(v_termMap_6401_);
if (v_isShared_6400_ == 0)
{
lean_ctor_set(v___x_6399_, 0, v___x_6402_);
v___x_6404_ = v___x_6399_;
goto v_reusejp_6403_;
}
else
{
lean_object* v_reuseFailAlloc_6405_; 
v_reuseFailAlloc_6405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6405_, 0, v___x_6402_);
v___x_6404_ = v_reuseFailAlloc_6405_;
goto v_reusejp_6403_;
}
v_reusejp_6403_:
{
return v___x_6404_;
}
}
}
else
{
lean_object* v_a_6407_; lean_object* v___x_6409_; uint8_t v_isShared_6410_; uint8_t v_isSharedCheck_6414_; 
v_a_6407_ = lean_ctor_get(v___x_6396_, 0);
v_isSharedCheck_6414_ = !lean_is_exclusive(v___x_6396_);
if (v_isSharedCheck_6414_ == 0)
{
v___x_6409_ = v___x_6396_;
v_isShared_6410_ = v_isSharedCheck_6414_;
goto v_resetjp_6408_;
}
else
{
lean_inc(v_a_6407_);
lean_dec(v___x_6396_);
v___x_6409_ = lean_box(0);
v_isShared_6410_ = v_isSharedCheck_6414_;
goto v_resetjp_6408_;
}
v_resetjp_6408_:
{
lean_object* v___x_6412_; 
if (v_isShared_6410_ == 0)
{
v___x_6412_ = v___x_6409_;
goto v_reusejp_6411_;
}
else
{
lean_object* v_reuseFailAlloc_6413_; 
v_reuseFailAlloc_6413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6413_, 0, v_a_6407_);
v___x_6412_ = v_reuseFailAlloc_6413_;
goto v_reusejp_6411_;
}
v_reusejp_6411_:
{
return v___x_6412_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg___boxed(lean_object* v_e_6415_, lean_object* v_a_6416_, lean_object* v_a_6417_, lean_object* v_a_6418_){
_start:
{
lean_object* v_res_6419_; 
v_res_6419_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_6415_, v_a_6416_, v_a_6417_);
lean_dec_ref(v_a_6417_);
lean_dec(v_a_6416_);
lean_dec_ref(v_e_6415_);
return v_res_6419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(lean_object* v_e_6420_, lean_object* v_a_6421_, lean_object* v_a_6422_, lean_object* v_a_6423_, lean_object* v_a_6424_, lean_object* v_a_6425_, lean_object* v_a_6426_, lean_object* v_a_6427_, lean_object* v_a_6428_, lean_object* v_a_6429_, lean_object* v_a_6430_){
_start:
{
lean_object* v___x_6432_; 
v___x_6432_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_e_6420_, v_a_6421_, v_a_6429_);
return v___x_6432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___boxed(lean_object* v_e_6433_, lean_object* v_a_6434_, lean_object* v_a_6435_, lean_object* v_a_6436_, lean_object* v_a_6437_, lean_object* v_a_6438_, lean_object* v_a_6439_, lean_object* v_a_6440_, lean_object* v_a_6441_, lean_object* v_a_6442_, lean_object* v_a_6443_, lean_object* v_a_6444_){
_start:
{
lean_object* v_res_6445_; 
v_res_6445_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f(v_e_6433_, v_a_6434_, v_a_6435_, v_a_6436_, v_a_6437_, v_a_6438_, v_a_6439_, v_a_6440_, v_a_6441_, v_a_6442_, v_a_6443_);
lean_dec(v_a_6443_);
lean_dec_ref(v_a_6442_);
lean_dec(v_a_6441_);
lean_dec_ref(v_a_6440_);
lean_dec(v_a_6439_);
lean_dec_ref(v_a_6438_);
lean_dec(v_a_6437_);
lean_dec_ref(v_a_6436_);
lean_dec(v_a_6435_);
lean_dec(v_a_6434_);
lean_dec_ref(v_e_6433_);
return v_res_6445_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8(void){
_start:
{
uint8_t v___x_6470_; lean_object* v___x_6471_; lean_object* v___x_6472_; 
v___x_6470_ = 0;
v___x_6471_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_6472_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6472_, 0, v___x_6471_);
lean_ctor_set_uint8(v___x_6472_, sizeof(void*)*1, v___x_6470_);
return v___x_6472_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10(void){
_start:
{
lean_object* v___x_6474_; lean_object* v___x_6475_; 
v___x_6474_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__9));
v___x_6475_ = l_Lean_stringToMessageData(v___x_6474_);
return v___x_6475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(lean_object* v_a_6476_, lean_object* v_b_6477_, lean_object* v_h_6478_, lean_object* v_a_6479_, lean_object* v_a_6480_, lean_object* v_a_6481_, lean_object* v_a_6482_, lean_object* v_a_6483_, lean_object* v_a_6484_, lean_object* v_a_6485_, lean_object* v_a_6486_, lean_object* v_a_6487_, lean_object* v_a_6488_){
_start:
{
lean_object* v___y_6491_; lean_object* v___y_6492_; lean_object* v___y_6493_; lean_object* v___y_6494_; lean_object* v___y_6495_; lean_object* v___y_6496_; lean_object* v___y_6497_; lean_object* v___y_6498_; lean_object* v___y_6499_; lean_object* v___y_6500_; lean_object* v___y_6501_; lean_object* v___x_6589_; 
v___x_6589_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_a_6476_, v_a_6479_, v_a_6487_);
if (lean_obj_tag(v___x_6589_) == 0)
{
lean_object* v_a_6590_; lean_object* v___x_6592_; uint8_t v_isShared_6593_; uint8_t v_isSharedCheck_6636_; 
v_a_6590_ = lean_ctor_get(v___x_6589_, 0);
v_isSharedCheck_6636_ = !lean_is_exclusive(v___x_6589_);
if (v_isSharedCheck_6636_ == 0)
{
v___x_6592_ = v___x_6589_;
v_isShared_6593_ = v_isSharedCheck_6636_;
goto v_resetjp_6591_;
}
else
{
lean_inc(v_a_6590_);
lean_dec(v___x_6589_);
v___x_6592_ = lean_box(0);
v_isShared_6593_ = v_isSharedCheck_6636_;
goto v_resetjp_6591_;
}
v_resetjp_6591_:
{
if (lean_obj_tag(v_a_6590_) == 1)
{
lean_object* v_val_6594_; lean_object* v___x_6595_; 
lean_del_object(v___x_6592_);
v_val_6594_ = lean_ctor_get(v_a_6590_, 0);
lean_inc(v_val_6594_);
lean_dec_ref_known(v_a_6590_, 1);
v___x_6595_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_getStructIdOf_x3f___redArg(v_b_6477_, v_a_6479_, v_a_6487_);
if (lean_obj_tag(v___x_6595_) == 0)
{
lean_object* v_a_6596_; lean_object* v___x_6598_; uint8_t v_isShared_6599_; uint8_t v_isSharedCheck_6623_; 
v_a_6596_ = lean_ctor_get(v___x_6595_, 0);
v_isSharedCheck_6623_ = !lean_is_exclusive(v___x_6595_);
if (v_isSharedCheck_6623_ == 0)
{
v___x_6598_ = v___x_6595_;
v_isShared_6599_ = v_isSharedCheck_6623_;
goto v_resetjp_6597_;
}
else
{
lean_inc(v_a_6596_);
lean_dec(v___x_6595_);
v___x_6598_ = lean_box(0);
v_isShared_6599_ = v_isSharedCheck_6623_;
goto v_resetjp_6597_;
}
v_resetjp_6597_:
{
if (lean_obj_tag(v_a_6596_) == 1)
{
lean_object* v_val_6600_; uint8_t v___x_6601_; 
v_val_6600_ = lean_ctor_get(v_a_6596_, 0);
lean_inc(v_val_6600_);
lean_dec_ref_known(v_a_6596_, 1);
v___x_6601_ = lean_nat_dec_eq(v_val_6594_, v_val_6600_);
lean_dec(v_val_6600_);
if (v___x_6601_ == 0)
{
lean_object* v___x_6602_; lean_object* v___x_6604_; 
lean_dec(v_val_6594_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v___x_6602_ = lean_box(0);
if (v_isShared_6599_ == 0)
{
lean_ctor_set(v___x_6598_, 0, v___x_6602_);
v___x_6604_ = v___x_6598_;
goto v_reusejp_6603_;
}
else
{
lean_object* v_reuseFailAlloc_6605_; 
v_reuseFailAlloc_6605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6605_, 0, v___x_6602_);
v___x_6604_ = v_reuseFailAlloc_6605_;
goto v_reusejp_6603_;
}
v_reusejp_6603_:
{
return v___x_6604_;
}
}
else
{
lean_object* v_toCold_6606_; lean_object* v_options_6607_; uint8_t v_hasTrace_6608_; 
lean_del_object(v___x_6598_);
v_toCold_6606_ = lean_ctor_get(v_a_6487_, 0);
v_options_6607_ = lean_ctor_get(v_toCold_6606_, 2);
v_hasTrace_6608_ = lean_ctor_get_uint8(v_options_6607_, sizeof(void*)*1);
if (v_hasTrace_6608_ == 0)
{
v___y_6491_ = v_val_6594_;
v___y_6492_ = v_a_6479_;
v___y_6493_ = v_a_6480_;
v___y_6494_ = v_a_6481_;
v___y_6495_ = v_a_6482_;
v___y_6496_ = v_a_6483_;
v___y_6497_ = v_a_6484_;
v___y_6498_ = v_a_6485_;
v___y_6499_ = v_a_6486_;
v___y_6500_ = v_a_6487_;
v___y_6501_ = v_a_6488_;
goto v___jp_6490_;
}
else
{
lean_object* v_inheritedTraceOptions_6609_; lean_object* v___x_6610_; lean_object* v___x_6611_; uint8_t v___x_6612_; 
v_inheritedTraceOptions_6609_ = lean_ctor_get(v_toCold_6606_, 11);
v___x_6610_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__4));
v___x_6611_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_assertIneqTrue___closed__5);
v___x_6612_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6609_, v_options_6607_, v___x_6611_);
if (v___x_6612_ == 0)
{
v___y_6491_ = v_val_6594_;
v___y_6492_ = v_a_6479_;
v___y_6493_ = v_a_6480_;
v___y_6494_ = v_a_6481_;
v___y_6495_ = v_a_6482_;
v___y_6496_ = v_a_6483_;
v___y_6497_ = v_a_6484_;
v___y_6498_ = v_a_6485_;
v___y_6499_ = v_a_6486_;
v___y_6500_ = v_a_6487_;
v___y_6501_ = v_a_6488_;
goto v___jp_6490_;
}
else
{
lean_object* v___x_6613_; lean_object* v___x_6614_; lean_object* v___x_6615_; lean_object* v___x_6616_; lean_object* v___x_6617_; lean_object* v___x_6618_; 
lean_inc_ref(v_a_6476_);
v___x_6613_ = l_Lean_MessageData_ofExpr(v_a_6476_);
v___x_6614_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__10);
v___x_6615_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6615_, 0, v___x_6613_);
lean_ctor_set(v___x_6615_, 1, v___x_6614_);
lean_inc_ref(v_b_6477_);
v___x_6616_ = l_Lean_MessageData_ofExpr(v_b_6477_);
v___x_6617_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6617_, 0, v___x_6615_);
lean_ctor_set(v___x_6617_, 1, v___x_6616_);
v___x_6618_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_pushToPropagate_spec__0___redArg(v___x_6610_, v___x_6617_, v_a_6485_, v_a_6486_, v_a_6487_, v_a_6488_);
if (lean_obj_tag(v___x_6618_) == 0)
{
lean_dec_ref_known(v___x_6618_, 1);
v___y_6491_ = v_val_6594_;
v___y_6492_ = v_a_6479_;
v___y_6493_ = v_a_6480_;
v___y_6494_ = v_a_6481_;
v___y_6495_ = v_a_6482_;
v___y_6496_ = v_a_6483_;
v___y_6497_ = v_a_6484_;
v___y_6498_ = v_a_6485_;
v___y_6499_ = v_a_6486_;
v___y_6500_ = v_a_6487_;
v___y_6501_ = v_a_6488_;
goto v___jp_6490_;
}
else
{
lean_dec(v_val_6594_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
return v___x_6618_;
}
}
}
}
}
else
{
lean_object* v___x_6619_; lean_object* v___x_6621_; 
lean_dec(v_a_6596_);
lean_dec(v_val_6594_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v___x_6619_ = lean_box(0);
if (v_isShared_6599_ == 0)
{
lean_ctor_set(v___x_6598_, 0, v___x_6619_);
v___x_6621_ = v___x_6598_;
goto v_reusejp_6620_;
}
else
{
lean_object* v_reuseFailAlloc_6622_; 
v_reuseFailAlloc_6622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6622_, 0, v___x_6619_);
v___x_6621_ = v_reuseFailAlloc_6622_;
goto v_reusejp_6620_;
}
v_reusejp_6620_:
{
return v___x_6621_;
}
}
}
}
else
{
lean_object* v_a_6624_; lean_object* v___x_6626_; uint8_t v_isShared_6627_; uint8_t v_isSharedCheck_6631_; 
lean_dec(v_val_6594_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6624_ = lean_ctor_get(v___x_6595_, 0);
v_isSharedCheck_6631_ = !lean_is_exclusive(v___x_6595_);
if (v_isSharedCheck_6631_ == 0)
{
v___x_6626_ = v___x_6595_;
v_isShared_6627_ = v_isSharedCheck_6631_;
goto v_resetjp_6625_;
}
else
{
lean_inc(v_a_6624_);
lean_dec(v___x_6595_);
v___x_6626_ = lean_box(0);
v_isShared_6627_ = v_isSharedCheck_6631_;
goto v_resetjp_6625_;
}
v_resetjp_6625_:
{
lean_object* v___x_6629_; 
if (v_isShared_6627_ == 0)
{
v___x_6629_ = v___x_6626_;
goto v_reusejp_6628_;
}
else
{
lean_object* v_reuseFailAlloc_6630_; 
v_reuseFailAlloc_6630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6630_, 0, v_a_6624_);
v___x_6629_ = v_reuseFailAlloc_6630_;
goto v_reusejp_6628_;
}
v_reusejp_6628_:
{
return v___x_6629_;
}
}
}
}
else
{
lean_object* v___x_6632_; lean_object* v___x_6634_; 
lean_dec(v_a_6590_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v___x_6632_ = lean_box(0);
if (v_isShared_6593_ == 0)
{
lean_ctor_set(v___x_6592_, 0, v___x_6632_);
v___x_6634_ = v___x_6592_;
goto v_reusejp_6633_;
}
else
{
lean_object* v_reuseFailAlloc_6635_; 
v_reuseFailAlloc_6635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6635_, 0, v___x_6632_);
v___x_6634_ = v_reuseFailAlloc_6635_;
goto v_reusejp_6633_;
}
v_reusejp_6633_:
{
return v___x_6634_;
}
}
}
}
else
{
lean_object* v_a_6637_; lean_object* v___x_6639_; uint8_t v_isShared_6640_; uint8_t v_isSharedCheck_6644_; 
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6637_ = lean_ctor_get(v___x_6589_, 0);
v_isSharedCheck_6644_ = !lean_is_exclusive(v___x_6589_);
if (v_isSharedCheck_6644_ == 0)
{
v___x_6639_ = v___x_6589_;
v_isShared_6640_ = v_isSharedCheck_6644_;
goto v_resetjp_6638_;
}
else
{
lean_inc(v_a_6637_);
lean_dec(v___x_6589_);
v___x_6639_ = lean_box(0);
v_isShared_6640_ = v_isSharedCheck_6644_;
goto v_resetjp_6638_;
}
v_resetjp_6638_:
{
lean_object* v___x_6642_; 
if (v_isShared_6640_ == 0)
{
v___x_6642_ = v___x_6639_;
goto v_reusejp_6641_;
}
else
{
lean_object* v_reuseFailAlloc_6643_; 
v_reuseFailAlloc_6643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6643_, 0, v_a_6637_);
v___x_6642_ = v_reuseFailAlloc_6643_;
goto v_reusejp_6641_;
}
v_reusejp_6641_:
{
return v___x_6642_;
}
}
}
v___jp_6490_:
{
lean_object* v___x_6502_; 
lean_inc_ref(v_a_6476_);
v___x_6502_ = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_a_6476_, v___y_6491_, v___y_6492_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6502_) == 0)
{
lean_object* v_a_6503_; lean_object* v___x_6504_; 
v_a_6503_ = lean_ctor_get(v___x_6502_, 0);
lean_inc(v_a_6503_);
lean_dec_ref_known(v___x_6502_, 1);
lean_inc_ref(v_b_6477_);
v___x_6504_ = l_Lean_Meta_Grind_Order_getNodeId___redArg(v_b_6477_, v___y_6491_, v___y_6492_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6504_) == 0)
{
lean_object* v_a_6505_; lean_object* v___x_6506_; 
v_a_6505_ = lean_ctor_get(v___x_6504_, 0);
lean_inc(v_a_6505_);
lean_dec_ref_known(v___x_6504_, 1);
v___x_6506_ = l_Lean_Meta_Grind_Order_isRing(v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6506_) == 0)
{
lean_object* v_a_6507_; uint8_t v___x_6508_; 
v_a_6507_ = lean_ctor_get(v___x_6506_, 0);
lean_inc(v_a_6507_);
lean_dec_ref_known(v___x_6506_, 1);
v___x_6508_ = lean_unbox(v_a_6507_);
if (v___x_6508_ == 0)
{
lean_object* v___x_6509_; lean_object* v___x_6510_; 
v___x_6509_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__1));
v___x_6510_ = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_6509_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6510_) == 0)
{
lean_object* v_a_6511_; lean_object* v___x_6512_; lean_object* v___x_6513_; lean_object* v___x_6514_; 
v_a_6511_ = lean_ctor_get(v___x_6510_, 0);
lean_inc(v_a_6511_);
lean_dec_ref_known(v___x_6510_, 1);
lean_inc_ref(v_h_6478_);
lean_inc_ref(v_b_6477_);
lean_inc_ref(v_a_6476_);
v___x_6512_ = l_Lean_mkApp3(v_a_6511_, v_a_6476_, v_b_6477_, v_h_6478_);
v___x_6513_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__3));
v___x_6514_ = l_Lean_Meta_Grind_Order_mkLePreorderPrefix(v___x_6513_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6514_) == 0)
{
lean_object* v_a_6515_; lean_object* v___x_6516_; lean_object* v___x_6517_; lean_object* v___x_6518_; uint8_t v___x_6519_; lean_object* v___x_6520_; 
v_a_6515_ = lean_ctor_get(v___x_6514_, 0);
lean_inc(v_a_6515_);
lean_dec_ref_known(v___x_6514_, 1);
v___x_6516_ = l_Lean_mkApp3(v_a_6515_, v_a_6476_, v_b_6477_, v_h_6478_);
v___x_6517_ = lean_obj_once(&l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0, &l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_checkFixed_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_6518_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_6518_, 0, v___x_6517_);
v___x_6519_ = lean_unbox(v_a_6507_);
lean_dec(v_a_6507_);
lean_ctor_set_uint8(v___x_6518_, sizeof(void*)*1, v___x_6519_);
lean_inc_ref(v___x_6518_);
lean_inc(v_a_6505_);
lean_inc(v_a_6503_);
v___x_6520_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6503_, v_a_6505_, v___x_6518_, v___x_6512_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6520_) == 0)
{
lean_object* v___x_6521_; 
lean_dec_ref_known(v___x_6520_, 1);
v___x_6521_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6505_, v_a_6503_, v___x_6518_, v___x_6516_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
lean_dec(v___y_6491_);
return v___x_6521_;
}
else
{
lean_dec_ref_known(v___x_6518_, 1);
lean_dec_ref(v___x_6516_);
lean_dec(v_a_6505_);
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
return v___x_6520_;
}
}
else
{
lean_object* v_a_6522_; lean_object* v___x_6524_; uint8_t v_isShared_6525_; uint8_t v_isSharedCheck_6529_; 
lean_dec_ref(v___x_6512_);
lean_dec(v_a_6507_);
lean_dec(v_a_6505_);
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6522_ = lean_ctor_get(v___x_6514_, 0);
v_isSharedCheck_6529_ = !lean_is_exclusive(v___x_6514_);
if (v_isSharedCheck_6529_ == 0)
{
v___x_6524_ = v___x_6514_;
v_isShared_6525_ = v_isSharedCheck_6529_;
goto v_resetjp_6523_;
}
else
{
lean_inc(v_a_6522_);
lean_dec(v___x_6514_);
v___x_6524_ = lean_box(0);
v_isShared_6525_ = v_isSharedCheck_6529_;
goto v_resetjp_6523_;
}
v_resetjp_6523_:
{
lean_object* v___x_6527_; 
if (v_isShared_6525_ == 0)
{
v___x_6527_ = v___x_6524_;
goto v_reusejp_6526_;
}
else
{
lean_object* v_reuseFailAlloc_6528_; 
v_reuseFailAlloc_6528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6528_, 0, v_a_6522_);
v___x_6527_ = v_reuseFailAlloc_6528_;
goto v_reusejp_6526_;
}
v_reusejp_6526_:
{
return v___x_6527_;
}
}
}
}
else
{
lean_object* v_a_6530_; lean_object* v___x_6532_; uint8_t v_isShared_6533_; uint8_t v_isSharedCheck_6537_; 
lean_dec(v_a_6507_);
lean_dec(v_a_6505_);
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6530_ = lean_ctor_get(v___x_6510_, 0);
v_isSharedCheck_6537_ = !lean_is_exclusive(v___x_6510_);
if (v_isSharedCheck_6537_ == 0)
{
v___x_6532_ = v___x_6510_;
v_isShared_6533_ = v_isSharedCheck_6537_;
goto v_resetjp_6531_;
}
else
{
lean_inc(v_a_6530_);
lean_dec(v___x_6510_);
v___x_6532_ = lean_box(0);
v_isShared_6533_ = v_isSharedCheck_6537_;
goto v_resetjp_6531_;
}
v_resetjp_6531_:
{
lean_object* v___x_6535_; 
if (v_isShared_6533_ == 0)
{
v___x_6535_ = v___x_6532_;
goto v_reusejp_6534_;
}
else
{
lean_object* v_reuseFailAlloc_6536_; 
v_reuseFailAlloc_6536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6536_, 0, v_a_6530_);
v___x_6535_ = v_reuseFailAlloc_6536_;
goto v_reusejp_6534_;
}
v_reusejp_6534_:
{
return v___x_6535_;
}
}
}
}
else
{
lean_object* v___x_6538_; lean_object* v___x_6539_; 
lean_dec(v_a_6507_);
v___x_6538_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__5));
v___x_6539_ = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_6538_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6539_) == 0)
{
lean_object* v_a_6540_; lean_object* v___x_6541_; lean_object* v___x_6542_; lean_object* v___x_6543_; 
v_a_6540_ = lean_ctor_get(v___x_6539_, 0);
lean_inc(v_a_6540_);
lean_dec_ref_known(v___x_6539_, 1);
lean_inc_ref(v_h_6478_);
lean_inc_ref(v_b_6477_);
lean_inc_ref(v_a_6476_);
v___x_6541_ = l_Lean_mkApp3(v_a_6540_, v_a_6476_, v_b_6477_, v_h_6478_);
v___x_6542_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__7));
v___x_6543_ = l_Lean_Meta_Grind_Order_mkOrdRingPrefix(v___x_6542_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6543_) == 0)
{
lean_object* v_a_6544_; lean_object* v___x_6545_; lean_object* v___x_6546_; lean_object* v___x_6547_; 
v_a_6544_ = lean_ctor_get(v___x_6543_, 0);
lean_inc(v_a_6544_);
lean_dec_ref_known(v___x_6543_, 1);
v___x_6545_ = l_Lean_mkApp3(v_a_6544_, v_a_6476_, v_b_6477_, v_h_6478_);
v___x_6546_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8, &l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___closed__8);
lean_inc(v_a_6505_);
lean_inc(v_a_6503_);
v___x_6547_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6503_, v_a_6505_, v___x_6546_, v___x_6541_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
if (lean_obj_tag(v___x_6547_) == 0)
{
lean_object* v___x_6548_; 
lean_dec_ref_known(v___x_6547_, 1);
v___x_6548_ = l_Lean_Meta_Grind_Order_addEdge(v_a_6505_, v_a_6503_, v___x_6546_, v___x_6545_, v___y_6491_, v___y_6492_, v___y_6493_, v___y_6494_, v___y_6495_, v___y_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_);
lean_dec(v___y_6491_);
return v___x_6548_;
}
else
{
lean_dec_ref(v___x_6545_);
lean_dec(v_a_6505_);
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
return v___x_6547_;
}
}
else
{
lean_object* v_a_6549_; lean_object* v___x_6551_; uint8_t v_isShared_6552_; uint8_t v_isSharedCheck_6556_; 
lean_dec_ref(v___x_6541_);
lean_dec(v_a_6505_);
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6549_ = lean_ctor_get(v___x_6543_, 0);
v_isSharedCheck_6556_ = !lean_is_exclusive(v___x_6543_);
if (v_isSharedCheck_6556_ == 0)
{
v___x_6551_ = v___x_6543_;
v_isShared_6552_ = v_isSharedCheck_6556_;
goto v_resetjp_6550_;
}
else
{
lean_inc(v_a_6549_);
lean_dec(v___x_6543_);
v___x_6551_ = lean_box(0);
v_isShared_6552_ = v_isSharedCheck_6556_;
goto v_resetjp_6550_;
}
v_resetjp_6550_:
{
lean_object* v___x_6554_; 
if (v_isShared_6552_ == 0)
{
v___x_6554_ = v___x_6551_;
goto v_reusejp_6553_;
}
else
{
lean_object* v_reuseFailAlloc_6555_; 
v_reuseFailAlloc_6555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6555_, 0, v_a_6549_);
v___x_6554_ = v_reuseFailAlloc_6555_;
goto v_reusejp_6553_;
}
v_reusejp_6553_:
{
return v___x_6554_;
}
}
}
}
else
{
lean_object* v_a_6557_; lean_object* v___x_6559_; uint8_t v_isShared_6560_; uint8_t v_isSharedCheck_6564_; 
lean_dec(v_a_6505_);
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6557_ = lean_ctor_get(v___x_6539_, 0);
v_isSharedCheck_6564_ = !lean_is_exclusive(v___x_6539_);
if (v_isSharedCheck_6564_ == 0)
{
v___x_6559_ = v___x_6539_;
v_isShared_6560_ = v_isSharedCheck_6564_;
goto v_resetjp_6558_;
}
else
{
lean_inc(v_a_6557_);
lean_dec(v___x_6539_);
v___x_6559_ = lean_box(0);
v_isShared_6560_ = v_isSharedCheck_6564_;
goto v_resetjp_6558_;
}
v_resetjp_6558_:
{
lean_object* v___x_6562_; 
if (v_isShared_6560_ == 0)
{
v___x_6562_ = v___x_6559_;
goto v_reusejp_6561_;
}
else
{
lean_object* v_reuseFailAlloc_6563_; 
v_reuseFailAlloc_6563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6563_, 0, v_a_6557_);
v___x_6562_ = v_reuseFailAlloc_6563_;
goto v_reusejp_6561_;
}
v_reusejp_6561_:
{
return v___x_6562_;
}
}
}
}
}
else
{
lean_object* v_a_6565_; lean_object* v___x_6567_; uint8_t v_isShared_6568_; uint8_t v_isSharedCheck_6572_; 
lean_dec(v_a_6505_);
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6565_ = lean_ctor_get(v___x_6506_, 0);
v_isSharedCheck_6572_ = !lean_is_exclusive(v___x_6506_);
if (v_isSharedCheck_6572_ == 0)
{
v___x_6567_ = v___x_6506_;
v_isShared_6568_ = v_isSharedCheck_6572_;
goto v_resetjp_6566_;
}
else
{
lean_inc(v_a_6565_);
lean_dec(v___x_6506_);
v___x_6567_ = lean_box(0);
v_isShared_6568_ = v_isSharedCheck_6572_;
goto v_resetjp_6566_;
}
v_resetjp_6566_:
{
lean_object* v___x_6570_; 
if (v_isShared_6568_ == 0)
{
v___x_6570_ = v___x_6567_;
goto v_reusejp_6569_;
}
else
{
lean_object* v_reuseFailAlloc_6571_; 
v_reuseFailAlloc_6571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6571_, 0, v_a_6565_);
v___x_6570_ = v_reuseFailAlloc_6571_;
goto v_reusejp_6569_;
}
v_reusejp_6569_:
{
return v___x_6570_;
}
}
}
}
else
{
lean_object* v_a_6573_; lean_object* v___x_6575_; uint8_t v_isShared_6576_; uint8_t v_isSharedCheck_6580_; 
lean_dec(v_a_6503_);
lean_dec(v___y_6491_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6573_ = lean_ctor_get(v___x_6504_, 0);
v_isSharedCheck_6580_ = !lean_is_exclusive(v___x_6504_);
if (v_isSharedCheck_6580_ == 0)
{
v___x_6575_ = v___x_6504_;
v_isShared_6576_ = v_isSharedCheck_6580_;
goto v_resetjp_6574_;
}
else
{
lean_inc(v_a_6573_);
lean_dec(v___x_6504_);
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
lean_dec(v___y_6491_);
lean_dec_ref(v_h_6478_);
lean_dec_ref(v_b_6477_);
lean_dec_ref(v_a_6476_);
v_a_6581_ = lean_ctor_get(v___x_6502_, 0);
v_isSharedCheck_6588_ = !lean_is_exclusive(v___x_6502_);
if (v_isSharedCheck_6588_ == 0)
{
v___x_6583_ = v___x_6502_;
v_isShared_6584_ = v_isSharedCheck_6588_;
goto v_resetjp_6582_;
}
else
{
lean_inc(v_a_6581_);
lean_dec(v___x_6502_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go___boxed(lean_object* v_a_6645_, lean_object* v_b_6646_, lean_object* v_h_6647_, lean_object* v_a_6648_, lean_object* v_a_6649_, lean_object* v_a_6650_, lean_object* v_a_6651_, lean_object* v_a_6652_, lean_object* v_a_6653_, lean_object* v_a_6654_, lean_object* v_a_6655_, lean_object* v_a_6656_, lean_object* v_a_6657_, lean_object* v_a_6658_){
_start:
{
lean_object* v_res_6659_; 
v_res_6659_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_6645_, v_b_6646_, v_h_6647_, v_a_6648_, v_a_6649_, v_a_6650_, v_a_6651_, v_a_6652_, v_a_6653_, v_a_6654_, v_a_6655_, v_a_6656_, v_a_6657_);
lean_dec(v_a_6657_);
lean_dec_ref(v_a_6656_);
lean_dec(v_a_6655_);
lean_dec_ref(v_a_6654_);
lean_dec(v_a_6653_);
lean_dec_ref(v_a_6652_);
lean_dec(v_a_6651_);
lean_dec_ref(v_a_6650_);
lean_dec(v_a_6649_);
lean_dec(v_a_6648_);
return v_res_6659_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6(void){
_start:
{
lean_object* v___x_6675_; lean_object* v___x_6676_; lean_object* v___x_6677_; 
v___x_6675_ = lean_box(0);
v___x_6676_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__5));
v___x_6677_ = l_Lean_mkConst(v___x_6676_, v___x_6675_);
return v___x_6677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq(lean_object* v_a_6678_, lean_object* v_b_6679_, lean_object* v_a_6680_, lean_object* v_a_6681_, lean_object* v_a_6682_, lean_object* v_a_6683_, lean_object* v_a_6684_, lean_object* v_a_6685_, lean_object* v_a_6686_, lean_object* v_a_6687_, lean_object* v_a_6688_, lean_object* v_a_6689_){
_start:
{
size_t v___x_6691_; size_t v___x_6692_; uint8_t v___x_6693_; 
v___x_6691_ = lean_ptr_addr(v_a_6678_);
v___x_6692_ = lean_ptr_addr(v_b_6679_);
v___x_6693_ = lean_usize_dec_eq(v___x_6691_, v___x_6692_);
if (v___x_6693_ == 0)
{
lean_object* v___x_6694_; 
lean_inc(v_a_6689_);
lean_inc_ref(v_a_6688_);
lean_inc(v_a_6687_);
lean_inc_ref(v_a_6686_);
lean_inc(v_a_6685_);
lean_inc_ref(v_a_6684_);
lean_inc(v_a_6683_);
lean_inc_ref(v_a_6682_);
lean_inc(v_a_6681_);
lean_inc(v_a_6680_);
lean_inc_ref(v_b_6679_);
lean_inc_ref(v_a_6678_);
v___x_6694_ = lean_grind_mk_eq_proof(v_a_6678_, v_b_6679_, v_a_6680_, v_a_6681_, v_a_6682_, v_a_6683_, v_a_6684_, v_a_6685_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_);
if (lean_obj_tag(v___x_6694_) == 0)
{
lean_object* v_a_6695_; lean_object* v___x_6696_; 
v_a_6695_ = lean_ctor_get(v___x_6694_, 0);
lean_inc(v_a_6695_);
lean_dec_ref_known(v___x_6694_, 1);
v___x_6696_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_a_6678_, v_a_6680_, v_a_6688_);
if (lean_obj_tag(v___x_6696_) == 0)
{
lean_object* v_a_6697_; 
v_a_6697_ = lean_ctor_get(v___x_6696_, 0);
lean_inc(v_a_6697_);
lean_dec_ref_known(v___x_6696_, 1);
if (lean_obj_tag(v_a_6697_) == 1)
{
lean_object* v_val_6698_; lean_object* v_e_6699_; lean_object* v_h_6700_; lean_object* v_00_u03b1_6701_; lean_object* v___x_6702_; 
v_val_6698_ = lean_ctor_get(v_a_6697_, 0);
lean_inc(v_val_6698_);
lean_dec_ref_known(v_a_6697_, 1);
v_e_6699_ = lean_ctor_get(v_val_6698_, 0);
lean_inc_ref(v_e_6699_);
v_h_6700_ = lean_ctor_get(v_val_6698_, 1);
lean_inc_ref(v_h_6700_);
v_00_u03b1_6701_ = lean_ctor_get(v_val_6698_, 2);
lean_inc_ref(v_00_u03b1_6701_);
lean_dec(v_val_6698_);
v___x_6702_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_getAuxTerm_x3f___redArg(v_b_6679_, v_a_6680_, v_a_6688_);
if (lean_obj_tag(v___x_6702_) == 0)
{
lean_object* v_a_6703_; lean_object* v___x_6705_; uint8_t v_isShared_6706_; uint8_t v_isSharedCheck_6748_; 
v_a_6703_ = lean_ctor_get(v___x_6702_, 0);
v_isSharedCheck_6748_ = !lean_is_exclusive(v___x_6702_);
if (v_isSharedCheck_6748_ == 0)
{
v___x_6705_ = v___x_6702_;
v_isShared_6706_ = v_isSharedCheck_6748_;
goto v_resetjp_6704_;
}
else
{
lean_inc(v_a_6703_);
lean_dec(v___x_6702_);
v___x_6705_ = lean_box(0);
v_isShared_6706_ = v_isSharedCheck_6748_;
goto v_resetjp_6704_;
}
v_resetjp_6704_:
{
if (lean_obj_tag(v_a_6703_) == 1)
{
lean_object* v_val_6707_; lean_object* v_e_6708_; lean_object* v_h_6709_; lean_object* v___x_6710_; uint8_t v___x_6711_; 
lean_del_object(v___x_6705_);
v_val_6707_ = lean_ctor_get(v_a_6703_, 0);
lean_inc(v_val_6707_);
lean_dec_ref_known(v_a_6703_, 1);
v_e_6708_ = lean_ctor_get(v_val_6707_, 0);
lean_inc_ref(v_e_6708_);
v_h_6709_ = lean_ctor_get(v_val_6707_, 1);
lean_inc_ref(v_h_6709_);
lean_dec(v_val_6707_);
v___x_6710_ = l_Lean_Int_mkType;
v___x_6711_ = lean_expr_eqv(v_00_u03b1_6701_, v___x_6710_);
if (v___x_6711_ == 0)
{
lean_object* v___x_6712_; 
lean_inc_ref(v_00_u03b1_6701_);
v___x_6712_ = l_Lean_Meta_getDecLevel(v_00_u03b1_6701_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_);
if (lean_obj_tag(v___x_6712_) == 0)
{
lean_object* v_a_6713_; lean_object* v___x_6714_; lean_object* v___x_6715_; lean_object* v___x_6716_; lean_object* v___x_6717_; lean_object* v___x_6718_; lean_object* v___x_6719_; 
v_a_6713_ = lean_ctor_get(v___x_6712_, 0);
lean_inc(v_a_6713_);
lean_dec_ref_known(v___x_6712_, 1);
v___x_6714_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__1));
v___x_6715_ = lean_box(0);
v___x_6716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6716_, 0, v_a_6713_);
lean_ctor_set(v___x_6716_, 1, v___x_6715_);
lean_inc_ref(v___x_6716_);
v___x_6717_ = l_Lean_mkConst(v___x_6714_, v___x_6716_);
lean_inc_ref(v_00_u03b1_6701_);
v___x_6718_ = l_Lean_Expr_app___override(v___x_6717_, v_00_u03b1_6701_);
v___x_6719_ = l_Lean_Meta_Sym_synthInstance(v___x_6718_, v_a_6684_, v_a_6685_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_);
if (lean_obj_tag(v___x_6719_) == 0)
{
lean_object* v_a_6720_; lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; 
v_a_6720_ = lean_ctor_get(v___x_6719_, 0);
lean_inc(v_a_6720_);
lean_dec_ref_known(v___x_6719_, 1);
v___x_6721_ = ((lean_object*)(l_Lean_Meta_Grind_Order_processNewEq___closed__3));
v___x_6722_ = l_Lean_mkConst(v___x_6721_, v___x_6716_);
lean_inc_ref(v_e_6708_);
lean_inc_ref(v_e_6699_);
v___x_6723_ = l_Lean_mkApp9(v___x_6722_, v_00_u03b1_6701_, v_a_6720_, v_a_6678_, v_b_6679_, v_e_6699_, v_e_6708_, v_h_6700_, v_h_6709_, v_a_6695_);
v___x_6724_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_6699_, v_e_6708_, v___x_6723_, v_a_6680_, v_a_6681_, v_a_6682_, v_a_6683_, v_a_6684_, v_a_6685_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_);
return v___x_6724_;
}
else
{
lean_object* v_a_6725_; lean_object* v___x_6727_; uint8_t v_isShared_6728_; uint8_t v_isSharedCheck_6732_; 
lean_dec_ref_known(v___x_6716_, 2);
lean_dec_ref(v_h_6709_);
lean_dec_ref(v_e_6708_);
lean_dec_ref(v_00_u03b1_6701_);
lean_dec_ref(v_h_6700_);
lean_dec_ref(v_e_6699_);
lean_dec(v_a_6695_);
lean_dec_ref(v_b_6679_);
lean_dec_ref(v_a_6678_);
v_a_6725_ = lean_ctor_get(v___x_6719_, 0);
v_isSharedCheck_6732_ = !lean_is_exclusive(v___x_6719_);
if (v_isSharedCheck_6732_ == 0)
{
v___x_6727_ = v___x_6719_;
v_isShared_6728_ = v_isSharedCheck_6732_;
goto v_resetjp_6726_;
}
else
{
lean_inc(v_a_6725_);
lean_dec(v___x_6719_);
v___x_6727_ = lean_box(0);
v_isShared_6728_ = v_isSharedCheck_6732_;
goto v_resetjp_6726_;
}
v_resetjp_6726_:
{
lean_object* v___x_6730_; 
if (v_isShared_6728_ == 0)
{
v___x_6730_ = v___x_6727_;
goto v_reusejp_6729_;
}
else
{
lean_object* v_reuseFailAlloc_6731_; 
v_reuseFailAlloc_6731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6731_, 0, v_a_6725_);
v___x_6730_ = v_reuseFailAlloc_6731_;
goto v_reusejp_6729_;
}
v_reusejp_6729_:
{
return v___x_6730_;
}
}
}
}
else
{
lean_object* v_a_6733_; lean_object* v___x_6735_; uint8_t v_isShared_6736_; uint8_t v_isSharedCheck_6740_; 
lean_dec_ref(v_h_6709_);
lean_dec_ref(v_e_6708_);
lean_dec_ref(v_00_u03b1_6701_);
lean_dec_ref(v_h_6700_);
lean_dec_ref(v_e_6699_);
lean_dec(v_a_6695_);
lean_dec_ref(v_b_6679_);
lean_dec_ref(v_a_6678_);
v_a_6733_ = lean_ctor_get(v___x_6712_, 0);
v_isSharedCheck_6740_ = !lean_is_exclusive(v___x_6712_);
if (v_isSharedCheck_6740_ == 0)
{
v___x_6735_ = v___x_6712_;
v_isShared_6736_ = v_isSharedCheck_6740_;
goto v_resetjp_6734_;
}
else
{
lean_inc(v_a_6733_);
lean_dec(v___x_6712_);
v___x_6735_ = lean_box(0);
v_isShared_6736_ = v_isSharedCheck_6740_;
goto v_resetjp_6734_;
}
v_resetjp_6734_:
{
lean_object* v___x_6738_; 
if (v_isShared_6736_ == 0)
{
v___x_6738_ = v___x_6735_;
goto v_reusejp_6737_;
}
else
{
lean_object* v_reuseFailAlloc_6739_; 
v_reuseFailAlloc_6739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6739_, 0, v_a_6733_);
v___x_6738_ = v_reuseFailAlloc_6739_;
goto v_reusejp_6737_;
}
v_reusejp_6737_:
{
return v___x_6738_;
}
}
}
}
else
{
lean_object* v___x_6741_; lean_object* v___x_6742_; lean_object* v___x_6743_; 
lean_dec_ref(v_00_u03b1_6701_);
v___x_6741_ = lean_obj_once(&l_Lean_Meta_Grind_Order_processNewEq___closed__6, &l_Lean_Meta_Grind_Order_processNewEq___closed__6_once, _init_l_Lean_Meta_Grind_Order_processNewEq___closed__6);
lean_inc_ref(v_e_6708_);
lean_inc_ref(v_e_6699_);
v___x_6742_ = l_Lean_mkApp7(v___x_6741_, v_a_6678_, v_b_6679_, v_e_6699_, v_e_6708_, v_h_6700_, v_h_6709_, v_a_6695_);
v___x_6743_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_e_6699_, v_e_6708_, v___x_6742_, v_a_6680_, v_a_6681_, v_a_6682_, v_a_6683_, v_a_6684_, v_a_6685_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_);
return v___x_6743_;
}
}
else
{
lean_object* v___x_6744_; lean_object* v___x_6746_; 
lean_dec(v_a_6703_);
lean_dec_ref(v_00_u03b1_6701_);
lean_dec_ref(v_h_6700_);
lean_dec_ref(v_e_6699_);
lean_dec(v_a_6695_);
lean_dec_ref(v_b_6679_);
lean_dec_ref(v_a_6678_);
v___x_6744_ = lean_box(0);
if (v_isShared_6706_ == 0)
{
lean_ctor_set(v___x_6705_, 0, v___x_6744_);
v___x_6746_ = v___x_6705_;
goto v_reusejp_6745_;
}
else
{
lean_object* v_reuseFailAlloc_6747_; 
v_reuseFailAlloc_6747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6747_, 0, v___x_6744_);
v___x_6746_ = v_reuseFailAlloc_6747_;
goto v_reusejp_6745_;
}
v_reusejp_6745_:
{
return v___x_6746_;
}
}
}
}
else
{
lean_object* v_a_6749_; lean_object* v___x_6751_; uint8_t v_isShared_6752_; uint8_t v_isSharedCheck_6756_; 
lean_dec_ref(v_00_u03b1_6701_);
lean_dec_ref(v_h_6700_);
lean_dec_ref(v_e_6699_);
lean_dec(v_a_6695_);
lean_dec_ref(v_b_6679_);
lean_dec_ref(v_a_6678_);
v_a_6749_ = lean_ctor_get(v___x_6702_, 0);
v_isSharedCheck_6756_ = !lean_is_exclusive(v___x_6702_);
if (v_isSharedCheck_6756_ == 0)
{
v___x_6751_ = v___x_6702_;
v_isShared_6752_ = v_isSharedCheck_6756_;
goto v_resetjp_6750_;
}
else
{
lean_inc(v_a_6749_);
lean_dec(v___x_6702_);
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
lean_object* v___x_6757_; 
lean_dec(v_a_6697_);
v___x_6757_ = l___private_Lean_Meta_Tactic_Grind_Order_Assert_0__Lean_Meta_Grind_Order_processNewEq_go(v_a_6678_, v_b_6679_, v_a_6695_, v_a_6680_, v_a_6681_, v_a_6682_, v_a_6683_, v_a_6684_, v_a_6685_, v_a_6686_, v_a_6687_, v_a_6688_, v_a_6689_);
return v___x_6757_;
}
}
else
{
lean_object* v_a_6758_; lean_object* v___x_6760_; uint8_t v_isShared_6761_; uint8_t v_isSharedCheck_6765_; 
lean_dec(v_a_6695_);
lean_dec_ref(v_b_6679_);
lean_dec_ref(v_a_6678_);
v_a_6758_ = lean_ctor_get(v___x_6696_, 0);
v_isSharedCheck_6765_ = !lean_is_exclusive(v___x_6696_);
if (v_isSharedCheck_6765_ == 0)
{
v___x_6760_ = v___x_6696_;
v_isShared_6761_ = v_isSharedCheck_6765_;
goto v_resetjp_6759_;
}
else
{
lean_inc(v_a_6758_);
lean_dec(v___x_6696_);
v___x_6760_ = lean_box(0);
v_isShared_6761_ = v_isSharedCheck_6765_;
goto v_resetjp_6759_;
}
v_resetjp_6759_:
{
lean_object* v___x_6763_; 
if (v_isShared_6761_ == 0)
{
v___x_6763_ = v___x_6760_;
goto v_reusejp_6762_;
}
else
{
lean_object* v_reuseFailAlloc_6764_; 
v_reuseFailAlloc_6764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6764_, 0, v_a_6758_);
v___x_6763_ = v_reuseFailAlloc_6764_;
goto v_reusejp_6762_;
}
v_reusejp_6762_:
{
return v___x_6763_;
}
}
}
}
else
{
lean_object* v_a_6766_; lean_object* v___x_6768_; uint8_t v_isShared_6769_; uint8_t v_isSharedCheck_6773_; 
lean_dec_ref(v_b_6679_);
lean_dec_ref(v_a_6678_);
v_a_6766_ = lean_ctor_get(v___x_6694_, 0);
v_isSharedCheck_6773_ = !lean_is_exclusive(v___x_6694_);
if (v_isSharedCheck_6773_ == 0)
{
v___x_6768_ = v___x_6694_;
v_isShared_6769_ = v_isSharedCheck_6773_;
goto v_resetjp_6767_;
}
else
{
lean_inc(v_a_6766_);
lean_dec(v___x_6694_);
v___x_6768_ = lean_box(0);
v_isShared_6769_ = v_isSharedCheck_6773_;
goto v_resetjp_6767_;
}
v_resetjp_6767_:
{
lean_object* v___x_6771_; 
if (v_isShared_6769_ == 0)
{
v___x_6771_ = v___x_6768_;
goto v_reusejp_6770_;
}
else
{
lean_object* v_reuseFailAlloc_6772_; 
v_reuseFailAlloc_6772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6772_, 0, v_a_6766_);
v___x_6771_ = v_reuseFailAlloc_6772_;
goto v_reusejp_6770_;
}
v_reusejp_6770_:
{
return v___x_6771_;
}
}
}
}
else
{
lean_object* v___x_6774_; lean_object* v___x_6775_; 
lean_dec_ref(v_b_6679_);
lean_dec_ref(v_a_6678_);
v___x_6774_ = lean_box(0);
v___x_6775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6775_, 0, v___x_6774_);
return v___x_6775_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_processNewEq___boxed(lean_object* v_a_6776_, lean_object* v_b_6777_, lean_object* v_a_6778_, lean_object* v_a_6779_, lean_object* v_a_6780_, lean_object* v_a_6781_, lean_object* v_a_6782_, lean_object* v_a_6783_, lean_object* v_a_6784_, lean_object* v_a_6785_, lean_object* v_a_6786_, lean_object* v_a_6787_, lean_object* v_a_6788_){
_start:
{
lean_object* v_res_6789_; 
v_res_6789_ = l_Lean_Meta_Grind_Order_processNewEq(v_a_6776_, v_b_6777_, v_a_6778_, v_a_6779_, v_a_6780_, v_a_6781_, v_a_6782_, v_a_6783_, v_a_6784_, v_a_6785_, v_a_6786_, v_a_6787_);
lean_dec(v_a_6787_);
lean_dec_ref(v_a_6786_);
lean_dec(v_a_6785_);
lean_dec_ref(v_a_6784_);
lean_dec(v_a_6783_);
lean_dec_ref(v_a_6782_);
lean_dec(v_a_6781_);
lean_dec_ref(v_a_6780_);
lean_dec(v_a_6779_);
lean_dec(v_a_6778_);
return v_res_6789_;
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
