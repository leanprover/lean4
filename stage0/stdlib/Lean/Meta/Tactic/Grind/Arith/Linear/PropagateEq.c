// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.LinearM import Lean.Meta.Tactic.Grind.Arith.CommRing.Reify import Lean.Meta.Tactic.Grind.Arith.Linear.Den import Lean.Meta.Tactic.Grind.Arith.Linear.Reify import Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr import Lean.Meta.Tactic.Grind.Arith.Linear.Proof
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Grind_Linarith_Poly_coeff(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArray_default___redArg();
lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_combine(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_setInconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_RingEqCnstr_cleanupDenominators(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_toIntModuleExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_reify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Expr_norm(lean_object*);
uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_RingDiseqCnstr_cleanupDenominators(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_div(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateImpEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "linarith"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "subst"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 101, 68, 215, 12, 32, 3, 85)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__3_value),LEAN_SCALAR_PTR_LITERAL(205, 1, 87, 68, 102, 24, 231, 71)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__3_value),LEAN_SCALAR_PTR_LITERAL(206, 233, 164, 186, 216, 210, 242, 163)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__1(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 101, .m_capacity = 101, .m_length = 100, .m_data = "_private.Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq.0.Lean.Meta.Grind.Arith.Linear.EqCnstr.norm"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind linarith` internal error, structure is not an ordered int module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`grind linarith` internal error, structure is not an ordered module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1;
static const lean_array_object l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ignored"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 36, 82, 219, 127, 154, 201, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 67, 1, 106, 4, 67, 211, 43)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "unsat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 205, 246, 167, 183, 132, 208, 174)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "store"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 36, 82, 219, 127, 154, 201, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__3_value),LEAN_SCALAR_PTR_LITERAL(108, 151, 24, 43, 11, 190, 144, 191)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 36, 82, 219, 127, 154, 201, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1;
static const lean_array_object l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = ">> "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trivial"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__2_value),LEAN_SCALAR_PTR_LITERAL(111, 219, 223, 129, 16, 82, 214, 104)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__1_value),LEAN_SCALAR_PTR_LITERAL(96, 234, 54, 186, 23, 232, 175, 83)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(1u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(lean_object* v_k_3_, lean_object* v_x_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v___x_19_; 
v___x_17_ = l_Lean_instInhabitedExpr;
v___x_18_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_19_ = lean_int_dec_eq(v_k_3_, v___x_18_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; 
v___x_20_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
if (lean_ptr_tag(v___x_20_) == 0)
{
lean_object* v_a_21_; lean_object* v___x_22_; 
v_a_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_20_, 1);
v___x_22_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_40_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
v_isSharedCheck_40_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_40_ == 0)
{
v___x_25_ = v___x_22_;
v_isShared_26_ = v_isSharedCheck_40_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_a_23_);
lean_dec(v___x_22_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_40_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v_vars_27_; lean_object* v_zsmulFn_28_; lean_object* v_size_29_; lean_object* v___x_30_; lean_object* v___y_32_; uint8_t v___x_37_; 
v_vars_27_ = lean_ctor_get(v_a_23_, 30);
lean_inc_ref(v_vars_27_);
lean_dec(v_a_23_);
v_zsmulFn_28_ = lean_ctor_get(v_a_21_, 23);
lean_inc_ref(v_zsmulFn_28_);
lean_dec(v_a_21_);
v_size_29_ = lean_ctor_get(v_vars_27_, 2);
v___x_30_ = l_Lean_mkIntLit(v_k_3_);
v___x_37_ = lean_nat_dec_lt(v_x_4_, v_size_29_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; 
lean_dec_ref(v_vars_27_);
v___x_38_ = l_outOfBounds___redArg(v___x_17_);
v___y_32_ = v___x_38_;
goto v___jp_31_;
}
else
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_PersistentArray_get_x21___redArg(v___x_17_, v_vars_27_, v_x_4_);
lean_dec_ref(v_vars_27_);
v___y_32_ = v___x_39_;
goto v___jp_31_;
}
v___jp_31_:
{
lean_object* v___x_33_; lean_object* v___x_35_; 
v___x_33_ = l_Lean_mkAppB(v_zsmulFn_28_, v___x_30_, v___y_32_);
if (v_isShared_26_ == 0)
{
lean_ctor_set(v___x_25_, 0, v___x_33_);
v___x_35_ = v___x_25_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v___x_33_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
}
}
else
{
lean_object* v_a_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_48_; 
lean_dec(v_a_21_);
v_a_41_ = lean_ctor_get(v___x_22_, 0);
v_isSharedCheck_48_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_48_ == 0)
{
v___x_43_ = v___x_22_;
v_isShared_44_ = v_isSharedCheck_48_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_a_41_);
lean_dec(v___x_22_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_48_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v___x_46_; 
if (v_isShared_44_ == 0)
{
v___x_46_ = v___x_43_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v_a_41_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
}
}
else
{
lean_object* v_a_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_56_; 
v_a_49_ = lean_ctor_get(v___x_20_, 0);
v_isSharedCheck_56_ = !lean_is_exclusive(v___x_20_);
if (v_isSharedCheck_56_ == 0)
{
v___x_51_ = v___x_20_;
v_isShared_52_ = v_isSharedCheck_56_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_a_49_);
lean_dec(v___x_20_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_56_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v___x_54_; 
if (v_isShared_52_ == 0)
{
v___x_54_ = v___x_51_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v_a_49_);
v___x_54_ = v_reuseFailAlloc_55_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
return v___x_54_;
}
}
}
}
else
{
lean_object* v___x_57_; 
v___x_57_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
if (lean_ptr_tag(v___x_57_) == 0)
{
lean_object* v_a_58_; lean_object* v___x_60_; uint8_t v_isShared_61_; uint8_t v_isSharedCheck_73_; 
v_a_58_ = lean_ctor_get(v___x_57_, 0);
v_isSharedCheck_73_ = !lean_is_exclusive(v___x_57_);
if (v_isSharedCheck_73_ == 0)
{
v___x_60_ = v___x_57_;
v_isShared_61_ = v_isSharedCheck_73_;
goto v_resetjp_59_;
}
else
{
lean_inc(v_a_58_);
lean_dec(v___x_57_);
v___x_60_ = lean_box(0);
v_isShared_61_ = v_isSharedCheck_73_;
goto v_resetjp_59_;
}
v_resetjp_59_:
{
lean_object* v_vars_62_; lean_object* v_size_63_; uint8_t v___x_64_; 
v_vars_62_ = lean_ctor_get(v_a_58_, 30);
lean_inc_ref(v_vars_62_);
lean_dec(v_a_58_);
v_size_63_ = lean_ctor_get(v_vars_62_, 2);
v___x_64_ = lean_nat_dec_lt(v_x_4_, v_size_63_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; lean_object* v___x_67_; 
lean_dec_ref(v_vars_62_);
v___x_65_ = l_outOfBounds___redArg(v___x_17_);
if (v_isShared_61_ == 0)
{
lean_ctor_set(v___x_60_, 0, v___x_65_);
v___x_67_ = v___x_60_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v___x_65_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
else
{
lean_object* v___x_69_; lean_object* v___x_71_; 
v___x_69_ = l_Lean_PersistentArray_get_x21___redArg(v___x_17_, v_vars_62_, v_x_4_);
lean_dec_ref(v_vars_62_);
if (v_isShared_61_ == 0)
{
lean_ctor_set(v___x_60_, 0, v___x_69_);
v___x_71_ = v___x_60_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v___x_69_);
v___x_71_ = v_reuseFailAlloc_72_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
return v___x_71_;
}
}
}
}
else
{
lean_object* v_a_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_81_; 
v_a_74_ = lean_ctor_get(v___x_57_, 0);
v_isSharedCheck_81_ = !lean_is_exclusive(v___x_57_);
if (v_isSharedCheck_81_ == 0)
{
v___x_76_ = v___x_57_;
v_isShared_77_ = v_isSharedCheck_81_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_a_74_);
lean_dec(v___x_57_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_81_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_79_; 
if (v_isShared_77_ == 0)
{
v___x_79_ = v___x_76_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v_a_74_);
v___x_79_ = v_reuseFailAlloc_80_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
return v___x_79_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___boxed(lean_object* v_k_82_, lean_object* v_x_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_82_, v_x_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec(v___y_85_);
lean_dec(v___y_84_);
lean_dec(v_x_83_);
lean_dec(v_k_82_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(lean_object* v_p_97_, lean_object* v_acc_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
if (!lean_is_scalar(v_p_97_))
{
lean_object* v_k_112_; lean_object* v_v_113_; lean_object* v_p_114_; lean_object* v___x_115_; 
v_k_112_ = lean_ctor_get(v_p_97_, 0);
v_v_113_ = lean_ctor_get(v_p_97_, 1);
v_p_114_ = lean_ctor_get(v_p_97_, 2);
v___x_115_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
if (lean_ptr_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; lean_object* v___x_117_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_a_116_);
lean_dec_ref_known(v___x_115_, 1);
v___x_117_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_112_, v_v_113_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
if (lean_ptr_tag(v___x_117_) == 0)
{
lean_object* v_a_118_; lean_object* v_addFn_119_; lean_object* v___x_120_; 
v_a_118_ = lean_ctor_get(v___x_117_, 0);
lean_inc(v_a_118_);
lean_dec_ref_known(v___x_117_, 1);
v_addFn_119_ = lean_ctor_get(v_a_116_, 22);
lean_inc_ref(v_addFn_119_);
lean_dec(v_a_116_);
v___x_120_ = l_Lean_mkAppB(v_addFn_119_, v_acc_98_, v_a_118_);
v_p_97_ = v_p_114_;
v_acc_98_ = v___x_120_;
goto _start;
}
else
{
lean_dec(v_a_116_);
lean_dec_ref(v_acc_98_);
return v___x_117_;
}
}
else
{
lean_object* v_a_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_129_; 
lean_dec_ref(v_acc_98_);
v_a_122_ = lean_ctor_get(v___x_115_, 0);
v_isSharedCheck_129_ = !lean_is_exclusive(v___x_115_);
if (v_isSharedCheck_129_ == 0)
{
v___x_124_ = v___x_115_;
v_isShared_125_ = v_isSharedCheck_129_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_a_122_);
lean_dec(v___x_115_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_129_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___x_127_; 
if (v_isShared_125_ == 0)
{
v___x_127_ = v___x_124_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_a_122_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
}
}
else
{
lean_object* v___x_111_; 
v___x_111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_111_, 0, v_acc_98_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1___boxed(lean_object* v_p_130_, lean_object* v_acc_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(v_p_130_, v_acc_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
lean_dec(v___y_140_);
lean_dec_ref(v___y_139_);
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec(v___y_133_);
lean_dec(v___y_132_);
lean_dec(v_p_130_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(lean_object* v_p_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
if (!lean_is_scalar(v_p_145_))
{
lean_object* v_k_176_; lean_object* v_v_177_; lean_object* v_p_178_; lean_object* v___x_179_; 
v_k_176_ = lean_ctor_get(v_p_145_, 0);
v_v_177_ = lean_ctor_get(v_p_145_, 1);
v_p_178_ = lean_ctor_get(v_p_145_, 2);
v___x_179_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_176_, v_v_177_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
if (lean_ptr_tag(v___x_179_) == 0)
{
lean_object* v_a_180_; lean_object* v___x_181_; 
v_a_180_ = lean_ctor_get(v___x_179_, 0);
lean_inc(v_a_180_);
lean_dec_ref_known(v___x_179_, 1);
v___x_181_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(v_p_178_, v_a_180_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
return v___x_181_;
}
else
{
return v___x_179_;
}
}
else
{
lean_object* v___x_158_; 
v___x_158_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
if (lean_ptr_tag(v___x_158_) == 0)
{
lean_object* v_a_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_167_; 
v_a_159_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_167_ == 0)
{
v___x_161_ = v___x_158_;
v_isShared_162_ = v_isSharedCheck_167_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_a_159_);
lean_dec(v___x_158_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_167_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v_zero_163_; lean_object* v___x_165_; 
v_zero_163_ = lean_ctor_get(v_a_159_, 17);
lean_inc_ref(v_zero_163_);
lean_dec(v_a_159_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 0, v_zero_163_);
v___x_165_ = v___x_161_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_zero_163_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
}
else
{
lean_object* v_a_168_; lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_175_; 
v_a_168_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_175_ == 0)
{
v___x_170_ = v___x_158_;
v_isShared_171_ = v_isSharedCheck_175_;
goto v_resetjp_169_;
}
else
{
lean_inc(v_a_168_);
lean_dec(v___x_158_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_175_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___x_173_; 
if (v_isShared_171_ == 0)
{
v___x_173_ = v___x_170_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_a_168_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0___boxed(lean_object* v_p_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec(v___y_184_);
lean_dec(v___y_183_);
lean_dec(v_p_182_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(lean_object* v_a_199_, lean_object* v_b_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
if (lean_ptr_tag(v___x_213_) == 0)
{
lean_object* v_a_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_229_; 
v_a_214_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_229_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_229_ == 0)
{
v___x_216_ = v___x_213_;
v_isShared_217_ = v_isSharedCheck_229_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_a_214_);
lean_dec(v___x_213_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_229_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v_type_218_; lean_object* v_u_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_227_; 
v_type_218_ = lean_ctor_get(v_a_214_, 2);
lean_inc_ref(v_type_218_);
v_u_219_ = lean_ctor_get(v_a_214_, 3);
lean_inc(v_u_219_);
lean_dec(v_a_214_);
v___x_220_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1));
v___x_221_ = l_Lean_Level_succ___override(v_u_219_);
v___x_222_ = lean_box(0);
v___x_223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_221_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
v___x_224_ = l_Lean_mkConst(v___x_220_, v___x_223_);
v___x_225_ = l_Lean_mkApp3(v___x_224_, v_type_218_, v_a_199_, v_b_200_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 0, v___x_225_);
v___x_227_ = v___x_216_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v___x_225_);
v___x_227_ = v_reuseFailAlloc_228_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
return v___x_227_;
}
}
}
else
{
lean_object* v_a_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_237_; 
lean_dec_ref(v_b_200_);
lean_dec_ref(v_a_199_);
v_a_230_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_237_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_237_ == 0)
{
v___x_232_ = v___x_213_;
v_isShared_233_ = v_isSharedCheck_237_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_a_230_);
lean_dec(v___x_213_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_237_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_235_; 
if (v_isShared_233_ == 0)
{
v___x_235_ = v___x_232_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_a_230_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___boxed(lean_object* v_a_238_, lean_object* v_b_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(v_a_238_, v_b_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
lean_dec(v___y_250_);
lean_dec_ref(v___y_249_);
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec(v___y_241_);
lean_dec(v___y_240_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(lean_object* v_c_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v_p_266_; lean_object* v___x_267_; 
v_p_266_ = lean_ctor_get(v_c_253_, 0);
v___x_267_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_266_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
if (lean_ptr_tag(v___x_267_) == 0)
{
lean_object* v_a_268_; lean_object* v___x_269_; 
v_a_268_ = lean_ctor_get(v___x_267_, 0);
lean_inc(v_a_268_);
lean_dec_ref_known(v___x_267_, 1);
v___x_269_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
if (lean_ptr_tag(v___x_269_) == 0)
{
lean_object* v_a_270_; lean_object* v_ofNatZero_271_; lean_object* v___x_272_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_a_270_);
lean_dec_ref_known(v___x_269_, 1);
v_ofNatZero_271_ = lean_ctor_get(v_a_270_, 18);
lean_inc_ref(v_ofNatZero_271_);
lean_dec(v_a_270_);
v___x_272_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(v_a_268_, v_ofNatZero_271_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
return v___x_272_;
}
else
{
lean_object* v_a_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_280_; 
lean_dec(v_a_268_);
v_a_273_ = lean_ctor_get(v___x_269_, 0);
v_isSharedCheck_280_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_280_ == 0)
{
v___x_275_ = v___x_269_;
v_isShared_276_ = v_isSharedCheck_280_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_a_273_);
lean_dec(v___x_269_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_280_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_278_; 
if (v_isShared_276_ == 0)
{
v___x_278_ = v___x_275_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v_a_273_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
}
else
{
return v___x_267_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1___boxed(lean_object* v_c_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_281_, v___y_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_);
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
lean_dec(v___y_284_);
lean_dec(v___y_283_);
lean_dec(v___y_282_);
lean_dec_ref(v_c_281_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(lean_object* v_msgData_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v___x_301_; lean_object* v_env_302_; uint8_t v___x_303_; lean_object* v_env_304_; lean_object* v___x_305_; lean_object* v_toCold_306_; lean_object* v_mctx_307_; lean_object* v_lctx_308_; lean_object* v_options_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_301_ = lean_st_ref_get(v___y_299_);
v_env_302_ = lean_ctor_get(v___x_301_, 0);
lean_inc_ref(v_env_302_);
lean_dec(v___x_301_);
v___x_303_ = 0;
v_env_304_ = l_Lean_Environment_setRecordingDeps(v_env_302_, v___x_303_);
v___x_305_ = lean_st_ref_get(v___y_297_);
v_toCold_306_ = lean_ctor_get(v___y_298_, 0);
v_mctx_307_ = lean_ctor_get(v___x_305_, 0);
lean_inc_ref(v_mctx_307_);
lean_dec(v___x_305_);
v_lctx_308_ = lean_ctor_get(v___y_296_, 2);
v_options_309_ = lean_ctor_get(v_toCold_306_, 2);
lean_inc_ref(v_options_309_);
lean_inc_ref(v_lctx_308_);
v___x_310_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_310_, 0, v_env_304_);
lean_ctor_set(v___x_310_, 1, v_mctx_307_);
lean_ctor_set(v___x_310_, 2, v_lctx_308_);
lean_ctor_set(v___x_310_, 3, v_options_309_);
v___x_311_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
lean_ctor_set(v___x_311_, 1, v_msgData_295_);
v___x_312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5___boxed(lean_object* v_msgData_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msgData_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(lean_object* v_cls_323_, lean_object* v_msg_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_){
_start:
{
lean_object* v_ref_330_; lean_object* v___x_331_; lean_object* v_a_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_377_; 
v_ref_330_ = lean_ctor_get(v___y_327_, 2);
v___x_331_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msg_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_);
v_a_332_ = lean_ctor_get(v___x_331_, 0);
v_isSharedCheck_377_ = !lean_is_exclusive(v___x_331_);
if (v_isSharedCheck_377_ == 0)
{
v___x_334_ = v___x_331_;
v_isShared_335_ = v_isSharedCheck_377_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_a_332_);
lean_dec(v___x_331_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_377_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; lean_object* v_traceState_337_; lean_object* v_env_338_; lean_object* v_nextMacroScope_339_; lean_object* v_ngen_340_; lean_object* v_auxDeclNGen_341_; lean_object* v_cache_342_; lean_object* v_recordedDeps_343_; lean_object* v_messages_344_; lean_object* v_infoState_345_; lean_object* v_snapshotTasks_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_376_; 
v___x_336_ = lean_st_ref_take(v___y_328_);
v_traceState_337_ = lean_ctor_get(v___x_336_, 4);
v_env_338_ = lean_ctor_get(v___x_336_, 0);
v_nextMacroScope_339_ = lean_ctor_get(v___x_336_, 1);
v_ngen_340_ = lean_ctor_get(v___x_336_, 2);
v_auxDeclNGen_341_ = lean_ctor_get(v___x_336_, 3);
v_cache_342_ = lean_ctor_get(v___x_336_, 5);
v_recordedDeps_343_ = lean_ctor_get(v___x_336_, 6);
v_messages_344_ = lean_ctor_get(v___x_336_, 7);
v_infoState_345_ = lean_ctor_get(v___x_336_, 8);
v_snapshotTasks_346_ = lean_ctor_get(v___x_336_, 9);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_336_);
if (v_isSharedCheck_376_ == 0)
{
v___x_348_ = v___x_336_;
v_isShared_349_ = v_isSharedCheck_376_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_snapshotTasks_346_);
lean_inc(v_infoState_345_);
lean_inc(v_messages_344_);
lean_inc(v_recordedDeps_343_);
lean_inc(v_cache_342_);
lean_inc(v_traceState_337_);
lean_inc(v_auxDeclNGen_341_);
lean_inc(v_ngen_340_);
lean_inc(v_nextMacroScope_339_);
lean_inc(v_env_338_);
lean_dec(v___x_336_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_376_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
uint64_t v_tid_350_; lean_object* v_traces_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_375_; 
v_tid_350_ = lean_ctor_get_uint64(v_traceState_337_, sizeof(void*)*1);
v_traces_351_ = lean_ctor_get(v_traceState_337_, 0);
v_isSharedCheck_375_ = !lean_is_exclusive(v_traceState_337_);
if (v_isSharedCheck_375_ == 0)
{
v___x_353_ = v_traceState_337_;
v_isShared_354_ = v_isSharedCheck_375_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_traces_351_);
lean_dec(v_traceState_337_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_375_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; double v___x_357_; uint8_t v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_355_ = lean_box(0);
v___x_356_ = lean_box(0);
v___x_357_ = lean_float_of_bits(0ULL);
v___x_358_ = 0;
v___x_359_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0));
v___x_360_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_360_, 0, v_cls_323_);
lean_ctor_set(v___x_360_, 1, v___x_356_);
lean_ctor_set(v___x_360_, 2, v___x_359_);
lean_ctor_set_float(v___x_360_, sizeof(void*)*3, v___x_357_);
lean_ctor_set_float(v___x_360_, sizeof(void*)*3 + 8, v___x_357_);
lean_ctor_set_uint8(v___x_360_, sizeof(void*)*3 + 16, v___x_358_);
v___x_361_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1));
v___x_362_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_362_, 0, v___x_360_);
lean_ctor_set(v___x_362_, 1, v_a_332_);
lean_ctor_set(v___x_362_, 2, v___x_361_);
lean_inc(v_ref_330_);
v___x_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_363_, 0, v_ref_330_);
lean_ctor_set(v___x_363_, 1, v___x_362_);
v___x_364_ = l_Lean_PersistentArray_push___redArg(v_traces_351_, v___x_363_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 0, v___x_364_);
v___x_366_ = v___x_353_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_364_);
lean_ctor_set_uint64(v_reuseFailAlloc_374_, sizeof(void*)*1, v_tid_350_);
v___x_366_ = v_reuseFailAlloc_374_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_368_; 
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 4, v___x_366_);
v___x_368_ = v___x_348_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_env_338_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_nextMacroScope_339_);
lean_ctor_set(v_reuseFailAlloc_373_, 2, v_ngen_340_);
lean_ctor_set(v_reuseFailAlloc_373_, 3, v_auxDeclNGen_341_);
lean_ctor_set(v_reuseFailAlloc_373_, 4, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_373_, 5, v_cache_342_);
lean_ctor_set(v_reuseFailAlloc_373_, 6, v_recordedDeps_343_);
lean_ctor_set(v_reuseFailAlloc_373_, 7, v_messages_344_);
lean_ctor_set(v_reuseFailAlloc_373_, 8, v_infoState_345_);
lean_ctor_set(v_reuseFailAlloc_373_, 9, v_snapshotTasks_346_);
v___x_368_ = v_reuseFailAlloc_373_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_369_ = lean_st_ref_put(v___y_328_, v___x_368_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 0, v___x_355_);
v___x_371_ = v___x_334_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_355_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___boxed(lean_object* v_cls_378_, lean_object* v_msg_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_378_, v_msg_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
return v_res_385_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_399_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_400_ = l_Lean_Name_append(v___x_399_, v___x_398_);
return v___x_400_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9(void){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_402_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__8));
v___x_403_ = l_Lean_stringToMessageData(v___x_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(lean_object* v_p_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_);
if (lean_ptr_tag(v___x_417_) == 0)
{
lean_object* v_a_418_; lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_541_; 
v_a_418_ = lean_ctor_get(v___x_417_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_541_ == 0)
{
v___x_420_ = v___x_417_;
v_isShared_421_ = v_isSharedCheck_541_;
goto v_resetjp_419_;
}
else
{
lean_inc(v_a_418_);
lean_dec(v___x_417_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_541_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
if (lean_obj_tag(v_a_418_) == 1)
{
lean_object* v_val_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_536_; 
v_val_422_ = lean_ctor_get(v_a_418_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v_a_418_);
if (v_isSharedCheck_536_ == 0)
{
v___x_424_ = v_a_418_;
v_isShared_425_ = v_isSharedCheck_536_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_val_422_);
lean_dec(v_a_418_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_536_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v_snd_426_; lean_object* v_snd_427_; lean_object* v_toCold_428_; lean_object* v_options_429_; lean_object* v_fst_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_534_; 
v_snd_426_ = lean_ctor_get(v_val_422_, 1);
lean_inc(v_snd_426_);
v_snd_427_ = lean_ctor_get(v_snd_426_, 1);
lean_inc(v_snd_427_);
v_toCold_428_ = lean_ctor_get(v_a_414_, 0);
v_options_429_ = lean_ctor_get(v_toCold_428_, 2);
v_fst_430_ = lean_ctor_get(v_val_422_, 0);
v_isSharedCheck_534_ = !lean_is_exclusive(v_val_422_);
if (v_isSharedCheck_534_ == 0)
{
lean_object* v_unused_535_; 
v_unused_535_ = lean_ctor_get(v_val_422_, 1);
lean_dec(v_unused_535_);
v___x_432_ = v_val_422_;
v_isShared_433_ = v_isSharedCheck_534_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_fst_430_);
lean_dec(v_val_422_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_534_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v_fst_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_532_; 
v_fst_434_ = lean_ctor_get(v_snd_426_, 0);
v_isSharedCheck_532_ = !lean_is_exclusive(v_snd_426_);
if (v_isSharedCheck_532_ == 0)
{
lean_object* v_unused_533_; 
v_unused_533_ = lean_ctor_get(v_snd_426_, 1);
lean_dec(v_unused_533_);
v___x_436_ = v_snd_426_;
v_isShared_437_ = v_isSharedCheck_532_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_fst_434_);
lean_dec(v_snd_426_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_532_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v_p_438_; lean_object* v_inheritedTraceOptions_439_; uint8_t v_hasTrace_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v_p_438_ = lean_ctor_get(v_snd_427_, 0);
v_inheritedTraceOptions_439_ = lean_ctor_get(v_toCold_428_, 11);
v_hasTrace_440_ = lean_ctor_get_uint8(v_options_429_, sizeof(void*)*1);
v___x_441_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_438_, v_fst_434_);
lean_inc(v_p_404_);
v___x_442_ = l_Lean_Grind_Linarith_Poly_mul(v_p_404_, v___x_441_);
v___x_443_ = lean_int_neg(v_fst_430_);
lean_inc(v_p_438_);
v___x_444_ = l_Lean_Grind_Linarith_Poly_mul(v_p_438_, v___x_443_);
lean_dec(v___x_443_);
v___x_445_ = l_Lean_Grind_Linarith_Poly_combine(v___x_442_, v___x_444_);
if (v_hasTrace_440_ == 0)
{
lean_dec(v___x_441_);
lean_dec(v_fst_430_);
lean_dec(v_p_404_);
goto v___jp_446_;
}
else
{
lean_object* v___x_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v___x_459_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_460_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_461_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_439_, v_options_429_, v___x_460_);
if (v___x_461_ == 0)
{
lean_dec(v___x_441_);
lean_dec(v_fst_430_);
lean_dec(v_p_404_);
goto v___jp_446_;
}
else
{
lean_object* v___x_462_; 
v___x_462_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_);
lean_dec(v_p_404_);
if (lean_ptr_tag(v___x_462_) == 0)
{
lean_object* v_a_463_; lean_object* v___x_464_; 
v_a_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_a_463_);
lean_dec_ref_known(v___x_462_, 1);
v___x_464_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_434_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_);
if (lean_ptr_tag(v___x_464_) == 0)
{
lean_object* v_a_465_; lean_object* v___x_466_; 
v_a_465_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_a_465_);
lean_dec_ref_known(v___x_464_, 1);
v___x_466_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_snd_427_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_);
if (lean_ptr_tag(v___x_466_) == 0)
{
lean_object* v_a_467_; lean_object* v___x_468_; 
v_a_467_ = lean_ctor_get(v___x_466_, 0);
lean_inc(v_a_467_);
lean_dec_ref_known(v___x_466_, 1);
v___x_468_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v___x_445_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_);
if (lean_ptr_tag(v___x_468_) == 0)
{
lean_object* v_a_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v_a_469_ = lean_ctor_get(v___x_468_, 0);
lean_inc(v_a_469_);
lean_dec_ref_known(v___x_468_, 1);
v___x_470_ = l_Lean_MessageData_ofExpr(v_a_463_);
v___x_471_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_472_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_470_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
v___x_473_ = l_Int_repr(v_fst_430_);
lean_dec(v_fst_430_);
v___x_474_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
v___x_475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
v___x_476_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_476_, 0, v___x_472_);
lean_ctor_set(v___x_476_, 1, v___x_475_);
v___x_477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v___x_471_);
v___x_478_ = l_Lean_MessageData_ofExpr(v_a_465_);
v___x_479_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_477_);
lean_ctor_set(v___x_479_, 1, v___x_478_);
v___x_480_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v___x_471_);
v___x_481_ = l_Lean_MessageData_ofExpr(v_a_467_);
v___x_482_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_480_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
lean_ctor_set(v___x_483_, 1, v___x_471_);
v___x_484_ = l_Int_repr(v___x_441_);
lean_dec(v___x_441_);
v___x_485_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_485_, 0, v___x_484_);
v___x_486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
v___x_487_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_487_, 0, v___x_483_);
lean_ctor_set(v___x_487_, 1, v___x_486_);
v___x_488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_488_, 0, v___x_487_);
lean_ctor_set(v___x_488_, 1, v___x_471_);
v___x_489_ = l_Lean_MessageData_ofExpr(v_a_469_);
v___x_490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_490_, 0, v___x_488_);
lean_ctor_set(v___x_490_, 1, v___x_489_);
v___x_491_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_459_, v___x_490_, v_a_412_, v_a_413_, v_a_414_, v_a_415_);
if (lean_ptr_tag(v___x_491_) == 0)
{
lean_dec_ref_known(v___x_491_, 1);
goto v___jp_446_;
}
else
{
lean_object* v_a_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_499_; 
lean_dec(v___x_445_);
lean_del_object(v___x_436_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
lean_dec(v_snd_427_);
lean_del_object(v___x_424_);
lean_del_object(v___x_420_);
v_a_492_ = lean_ctor_get(v___x_491_, 0);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_491_);
if (v_isSharedCheck_499_ == 0)
{
v___x_494_ = v___x_491_;
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_a_492_);
lean_dec(v___x_491_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v___x_497_; 
if (v_isShared_495_ == 0)
{
v___x_497_ = v___x_494_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_a_492_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
else
{
lean_object* v_a_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_507_; 
lean_dec(v_a_467_);
lean_dec(v_a_465_);
lean_dec(v_a_463_);
lean_dec(v___x_445_);
lean_dec(v___x_441_);
lean_del_object(v___x_436_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
lean_dec(v_fst_430_);
lean_dec(v_snd_427_);
lean_del_object(v___x_424_);
lean_del_object(v___x_420_);
v_a_500_ = lean_ctor_get(v___x_468_, 0);
v_isSharedCheck_507_ = !lean_is_exclusive(v___x_468_);
if (v_isSharedCheck_507_ == 0)
{
v___x_502_ = v___x_468_;
v_isShared_503_ = v_isSharedCheck_507_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_a_500_);
lean_dec(v___x_468_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_507_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_505_; 
if (v_isShared_503_ == 0)
{
v___x_505_ = v___x_502_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_a_500_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
}
else
{
lean_object* v_a_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_515_; 
lean_dec(v_a_465_);
lean_dec(v_a_463_);
lean_dec(v___x_445_);
lean_dec(v___x_441_);
lean_del_object(v___x_436_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
lean_dec(v_fst_430_);
lean_dec(v_snd_427_);
lean_del_object(v___x_424_);
lean_del_object(v___x_420_);
v_a_508_ = lean_ctor_get(v___x_466_, 0);
v_isSharedCheck_515_ = !lean_is_exclusive(v___x_466_);
if (v_isSharedCheck_515_ == 0)
{
v___x_510_ = v___x_466_;
v_isShared_511_ = v_isSharedCheck_515_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_a_508_);
lean_dec(v___x_466_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_515_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_513_; 
if (v_isShared_511_ == 0)
{
v___x_513_ = v___x_510_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_a_508_);
v___x_513_ = v_reuseFailAlloc_514_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
return v___x_513_;
}
}
}
}
else
{
lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_523_; 
lean_dec(v_a_463_);
lean_dec(v___x_445_);
lean_dec(v___x_441_);
lean_del_object(v___x_436_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
lean_dec(v_fst_430_);
lean_dec(v_snd_427_);
lean_del_object(v___x_424_);
lean_del_object(v___x_420_);
v_a_516_ = lean_ctor_get(v___x_464_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_464_);
if (v_isSharedCheck_523_ == 0)
{
v___x_518_ = v___x_464_;
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_dec(v___x_464_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_521_; 
if (v_isShared_519_ == 0)
{
v___x_521_ = v___x_518_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_a_516_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
}
}
else
{
lean_object* v_a_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_531_; 
lean_dec(v___x_445_);
lean_dec(v___x_441_);
lean_del_object(v___x_436_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
lean_dec(v_fst_430_);
lean_dec(v_snd_427_);
lean_del_object(v___x_424_);
lean_del_object(v___x_420_);
v_a_524_ = lean_ctor_get(v___x_462_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_462_);
if (v_isSharedCheck_531_ == 0)
{
v___x_526_ = v___x_462_;
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_a_524_);
lean_dec(v___x_462_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
if (v_isShared_527_ == 0)
{
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_524_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
}
v___jp_446_:
{
lean_object* v___x_448_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 1, v___x_445_);
lean_ctor_set(v___x_436_, 0, v_snd_427_);
v___x_448_ = v___x_436_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_snd_427_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v___x_445_);
v___x_448_ = v_reuseFailAlloc_458_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
lean_object* v___x_450_; 
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 1, v___x_448_);
lean_ctor_set(v___x_432_, 0, v_fst_434_);
v___x_450_ = v___x_432_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v_fst_434_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v___x_448_);
v___x_450_ = v_reuseFailAlloc_457_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
lean_object* v___x_452_; 
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 0, v___x_450_);
v___x_452_ = v___x_424_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v___x_450_);
v___x_452_ = v_reuseFailAlloc_456_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
lean_object* v___x_454_; 
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 0, v___x_452_);
v___x_454_ = v___x_420_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_452_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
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
lean_object* v___x_537_; lean_object* v___x_539_; 
lean_dec(v_a_418_);
lean_dec(v_p_404_);
v___x_537_ = lean_box(0);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 0, v___x_537_);
v___x_539_ = v___x_420_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_537_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
return v___x_539_;
}
}
}
}
else
{
lean_object* v_a_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_549_; 
lean_dec(v_p_404_);
v_a_542_ = lean_ctor_get(v___x_417_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_549_ == 0)
{
v___x_544_ = v___x_417_;
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_a_542_);
lean_dec(v___x_417_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_547_; 
if (v_isShared_545_ == 0)
{
v___x_547_ = v___x_544_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_a_542_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___boxed(lean_object* v_p_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(v_p_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_);
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
lean_dec(v_a_553_);
lean_dec(v_a_552_);
lean_dec(v_a_551_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(lean_object* v_cls_564_, lean_object* v_msg_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_564_, v_msg_565_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___boxed(lean_object* v_cls_579_, lean_object* v_msg_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(v_cls_579_, v_msg_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_);
lean_dec(v___y_591_);
lean_dec_ref(v___y_590_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec(v___y_582_);
lean_dec(v___y_581_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(lean_object* v_c_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
lean_object* v_p_607_; lean_object* v___x_608_; 
v_p_607_ = lean_ctor_get(v_c_594_, 0);
v___x_608_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_607_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
if (lean_ptr_tag(v___x_608_) == 0)
{
lean_object* v_a_609_; lean_object* v___x_610_; 
v_a_609_ = lean_ctor_get(v___x_608_, 0);
lean_inc(v_a_609_);
lean_dec_ref_known(v___x_608_, 1);
v___x_610_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
if (lean_ptr_tag(v___x_610_) == 0)
{
lean_object* v_a_611_; lean_object* v_ofNatZero_612_; lean_object* v___x_613_; 
v_a_611_ = lean_ctor_get(v___x_610_, 0);
lean_inc(v_a_611_);
lean_dec_ref_known(v___x_610_, 1);
v_ofNatZero_612_ = lean_ctor_get(v_a_611_, 18);
lean_inc_ref(v_ofNatZero_612_);
lean_dec(v_a_611_);
v___x_613_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(v_a_609_, v_ofNatZero_612_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
if (lean_ptr_tag(v___x_613_) == 0)
{
lean_object* v_a_614_; lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_622_; 
v_a_614_ = lean_ctor_get(v___x_613_, 0);
v_isSharedCheck_622_ = !lean_is_exclusive(v___x_613_);
if (v_isSharedCheck_622_ == 0)
{
v___x_616_ = v___x_613_;
v_isShared_617_ = v_isSharedCheck_622_;
goto v_resetjp_615_;
}
else
{
lean_inc(v_a_614_);
lean_dec(v___x_613_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_622_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_618_; lean_object* v___x_620_; 
v___x_618_ = l_Lean_mkNot(v_a_614_);
if (v_isShared_617_ == 0)
{
lean_ctor_set(v___x_616_, 0, v___x_618_);
v___x_620_ = v___x_616_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_618_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
}
else
{
return v___x_613_;
}
}
else
{
lean_object* v_a_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_630_; 
lean_dec(v_a_609_);
v_a_623_ = lean_ctor_get(v___x_610_, 0);
v_isSharedCheck_630_ = !lean_is_exclusive(v___x_610_);
if (v_isSharedCheck_630_ == 0)
{
v___x_625_ = v___x_610_;
v_isShared_626_ = v_isSharedCheck_630_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_a_623_);
lean_dec(v___x_610_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_630_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_628_; 
if (v_isShared_626_ == 0)
{
v___x_628_ = v___x_625_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_a_623_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
else
{
return v___x_608_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0___boxed(lean_object* v_c_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
lean_dec(v___y_640_);
lean_dec_ref(v___y_639_);
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
lean_dec(v___y_634_);
lean_dec(v___y_633_);
lean_dec(v___y_632_);
lean_dec_ref(v_c_631_);
return v_res_644_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0(void){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_645_ = lean_unsigned_to_nat(0u);
v___x_646_ = lean_nat_to_int(v___x_645_);
return v___x_646_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2(void){
_start:
{
lean_object* v_cls_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v_cls_651_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_652_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_653_ = l_Lean_Name_append(v___x_652_, v_cls_651_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(lean_object* v_a_654_, lean_object* v_x_655_, lean_object* v_c_u2081_656_, lean_object* v_b_657_, lean_object* v_c_u2082_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v_toCold_725_; lean_object* v_options_726_; uint8_t v_hasTrace_727_; 
v_toCold_725_ = lean_ctor_get(v_a_668_, 0);
v_options_726_ = lean_ctor_get(v_toCold_725_, 2);
v_hasTrace_727_ = lean_ctor_get_uint8(v_options_726_, sizeof(void*)*1);
if (v_hasTrace_727_ == 0)
{
v___y_672_ = v_a_659_;
v___y_673_ = v_a_660_;
v___y_674_ = v_a_661_;
v___y_675_ = v_a_662_;
v___y_676_ = v_a_663_;
v___y_677_ = v_a_664_;
v___y_678_ = v_a_665_;
v___y_679_ = v_a_666_;
v___y_680_ = v_a_667_;
v___y_681_ = v_a_668_;
v___y_682_ = v_a_669_;
goto v___jp_671_;
}
else
{
lean_object* v_inheritedTraceOptions_728_; lean_object* v_cls_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v_inheritedTraceOptions_728_ = lean_ctor_get(v_toCold_725_, 11);
v_cls_729_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_730_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2);
v___x_731_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_728_, v_options_726_, v___x_730_);
if (v___x_731_ == 0)
{
v___y_672_ = v_a_659_;
v___y_673_ = v_a_660_;
v___y_674_ = v_a_661_;
v___y_675_ = v_a_662_;
v___y_676_ = v_a_663_;
v___y_677_ = v_a_664_;
v___y_678_ = v_a_665_;
v___y_679_ = v_a_666_;
v___y_680_ = v_a_667_;
v___y_681_ = v_a_668_;
v___y_682_ = v_a_669_;
goto v___jp_671_;
}
else
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_655_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
if (lean_ptr_tag(v___x_732_) == 0)
{
lean_object* v_a_733_; lean_object* v___x_734_; 
v_a_733_ = lean_ctor_get(v___x_732_, 0);
lean_inc(v_a_733_);
lean_dec_ref_known(v___x_732_, 1);
v___x_734_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_u2081_656_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
if (lean_ptr_tag(v___x_734_) == 0)
{
lean_object* v_a_735_; lean_object* v___x_736_; 
v_a_735_ = lean_ctor_get(v___x_734_, 0);
lean_inc(v_a_735_);
lean_dec_ref_known(v___x_734_, 1);
v___x_736_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_u2082_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
if (lean_ptr_tag(v___x_736_) == 0)
{
lean_object* v_a_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v_a_737_ = lean_ctor_get(v___x_736_, 0);
lean_inc(v_a_737_);
lean_dec_ref_known(v___x_736_, 1);
v___x_738_ = l_Lean_MessageData_ofExpr(v_a_733_);
v___x_739_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_740_, 0, v___x_738_);
lean_ctor_set(v___x_740_, 1, v___x_739_);
v___x_741_ = l_Lean_MessageData_ofExpr(v_a_735_);
v___x_742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_740_);
lean_ctor_set(v___x_742_, 1, v___x_741_);
v___x_743_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
lean_ctor_set(v___x_743_, 1, v___x_739_);
v___x_744_ = l_Lean_MessageData_ofExpr(v_a_737_);
v___x_745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_743_);
lean_ctor_set(v___x_745_, 1, v___x_744_);
v___x_746_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_729_, v___x_745_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
if (lean_ptr_tag(v___x_746_) == 0)
{
lean_dec_ref_known(v___x_746_, 1);
v___y_672_ = v_a_659_;
v___y_673_ = v_a_660_;
v___y_674_ = v_a_661_;
v___y_675_ = v_a_662_;
v___y_676_ = v_a_663_;
v___y_677_ = v_a_664_;
v___y_678_ = v_a_665_;
v___y_679_ = v_a_666_;
v___y_680_ = v_a_667_;
v___y_681_ = v_a_668_;
v___y_682_ = v_a_669_;
goto v___jp_671_;
}
else
{
lean_object* v_a_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_754_; 
lean_dec_ref(v_c_u2082_658_);
lean_dec(v_b_657_);
lean_dec_ref(v_c_u2081_656_);
v_a_747_ = lean_ctor_get(v___x_746_, 0);
v_isSharedCheck_754_ = !lean_is_exclusive(v___x_746_);
if (v_isSharedCheck_754_ == 0)
{
v___x_749_ = v___x_746_;
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_a_747_);
lean_dec(v___x_746_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_752_; 
if (v_isShared_750_ == 0)
{
v___x_752_ = v___x_749_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_a_747_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
}
}
else
{
lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_762_; 
lean_dec(v_a_735_);
lean_dec(v_a_733_);
lean_dec_ref(v_c_u2082_658_);
lean_dec(v_b_657_);
lean_dec_ref(v_c_u2081_656_);
v_a_755_ = lean_ctor_get(v___x_736_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_736_);
if (v_isSharedCheck_762_ == 0)
{
v___x_757_ = v___x_736_;
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_dec(v___x_736_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_755_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
else
{
lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_770_; 
lean_dec(v_a_733_);
lean_dec_ref(v_c_u2082_658_);
lean_dec(v_b_657_);
lean_dec_ref(v_c_u2081_656_);
v_a_763_ = lean_ctor_get(v___x_734_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v___x_734_);
if (v_isSharedCheck_770_ == 0)
{
v___x_765_ = v___x_734_;
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_dec(v___x_734_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_768_; 
if (v_isShared_766_ == 0)
{
v___x_768_ = v___x_765_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_a_763_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
return v___x_768_;
}
}
}
}
else
{
lean_object* v_a_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_778_; 
lean_dec_ref(v_c_u2082_658_);
lean_dec(v_b_657_);
lean_dec_ref(v_c_u2081_656_);
v_a_771_ = lean_ctor_get(v___x_732_, 0);
v_isSharedCheck_778_ = !lean_is_exclusive(v___x_732_);
if (v_isSharedCheck_778_ == 0)
{
v___x_773_ = v___x_732_;
v_isShared_774_ = v_isSharedCheck_778_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_a_771_);
lean_dec(v___x_732_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_778_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_776_; 
if (v_isShared_774_ == 0)
{
v___x_776_ = v___x_773_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_a_771_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
}
}
v___jp_671_:
{
lean_object* v_p_683_; lean_object* v_p_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; 
v_p_683_ = lean_ctor_get(v_c_u2081_656_, 0);
v_p_684_ = lean_ctor_get(v_c_u2082_658_, 0);
v___x_685_ = lean_int_emod(v_b_657_, v_a_654_);
v___x_686_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_687_ = lean_int_dec_eq(v___x_685_, v___x_686_);
lean_dec(v___x_685_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; 
v___x_688_ = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_);
if (lean_ptr_tag(v___x_688_) == 0)
{
lean_object* v_a_689_; lean_object* v___x_691_; uint8_t v_isShared_692_; uint8_t v_isSharedCheck_708_; 
v_a_689_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_708_ == 0)
{
v___x_691_ = v___x_688_;
v_isShared_692_ = v_isSharedCheck_708_;
goto v_resetjp_690_;
}
else
{
lean_inc(v_a_689_);
lean_dec(v___x_688_);
v___x_691_ = lean_box(0);
v_isShared_692_ = v_isSharedCheck_708_;
goto v_resetjp_690_;
}
v_resetjp_690_:
{
uint8_t v___x_693_; 
v___x_693_ = lean_unbox(v_a_689_);
lean_dec(v_a_689_);
if (v___x_693_ == 0)
{
lean_object* v___x_694_; lean_object* v___x_696_; 
lean_dec_ref(v_c_u2082_658_);
lean_dec(v_b_657_);
lean_dec_ref(v_c_u2081_656_);
v___x_694_ = lean_box(0);
if (v_isShared_692_ == 0)
{
lean_ctor_set(v___x_691_, 0, v___x_694_);
v___x_696_ = v___x_691_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v___x_694_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
else
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_706_; 
lean_inc(v_p_683_);
v___x_698_ = l_Lean_Grind_Linarith_Poly_mul(v_p_683_, v_b_657_);
v___x_699_ = lean_int_neg(v_a_654_);
lean_inc(v_p_684_);
v___x_700_ = l_Lean_Grind_Linarith_Poly_mul(v_p_684_, v___x_699_);
v___x_701_ = l_Lean_Grind_Linarith_Poly_combine(v___x_698_, v___x_700_);
v___x_702_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v___x_702_, 0, v___x_699_);
lean_ctor_set(v___x_702_, 1, v_b_657_);
lean_ctor_set(v___x_702_, 2, v_c_u2081_656_);
lean_ctor_set(v___x_702_, 3, v_c_u2082_658_);
v___x_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_703_, 0, v___x_701_);
lean_ctor_set(v___x_703_, 1, v___x_702_);
v___x_704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
if (v_isShared_692_ == 0)
{
lean_ctor_set(v___x_691_, 0, v___x_704_);
v___x_706_ = v___x_691_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_704_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
}
}
else
{
lean_object* v_a_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_716_; 
lean_dec_ref(v_c_u2082_658_);
lean_dec(v_b_657_);
lean_dec_ref(v_c_u2081_656_);
v_a_709_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_716_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_716_ == 0)
{
v___x_711_ = v___x_688_;
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_a_709_);
lean_dec(v___x_688_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v___x_714_; 
if (v_isShared_712_ == 0)
{
v___x_714_ = v___x_711_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_a_709_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
}
else
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_717_ = lean_int_neg(v_b_657_);
lean_dec(v_b_657_);
v___x_718_ = lean_int_ediv(v___x_717_, v_a_654_);
lean_dec(v___x_717_);
lean_inc(v_p_683_);
v___x_719_ = l_Lean_Grind_Linarith_Poly_mul(v_p_683_, v___x_718_);
lean_inc(v_p_684_);
v___x_720_ = l_Lean_Grind_Linarith_Poly_combine(v___x_719_, v_p_684_);
v___x_721_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_721_, 0, v___x_718_);
lean_ctor_set(v___x_721_, 1, v_c_u2081_656_);
lean_ctor_set(v___x_721_, 2, v_c_u2082_658_);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_720_);
lean_ctor_set(v___x_722_, 1, v___x_721_);
v___x_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
v___x_724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
return v___x_724_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___boxed(lean_object** _args){
lean_object* v_a_779_ = _args[0];
lean_object* v_x_780_ = _args[1];
lean_object* v_c_u2081_781_ = _args[2];
lean_object* v_b_782_ = _args[3];
lean_object* v_c_u2082_783_ = _args[4];
lean_object* v_a_784_ = _args[5];
lean_object* v_a_785_ = _args[6];
lean_object* v_a_786_ = _args[7];
lean_object* v_a_787_ = _args[8];
lean_object* v_a_788_ = _args[9];
lean_object* v_a_789_ = _args[10];
lean_object* v_a_790_ = _args[11];
lean_object* v_a_791_ = _args[12];
lean_object* v_a_792_ = _args[13];
lean_object* v_a_793_ = _args[14];
lean_object* v_a_794_ = _args[15];
lean_object* v_a_795_ = _args[16];
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v_a_779_, v_x_780_, v_c_u2081_781_, v_b_782_, v_c_u2082_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
lean_dec(v_a_792_);
lean_dec_ref(v_a_791_);
lean_dec(v_a_790_);
lean_dec_ref(v_a_789_);
lean_dec(v_a_788_);
lean_dec_ref(v_a_787_);
lean_dec(v_a_786_);
lean_dec(v_a_785_);
lean_dec(v_a_784_);
lean_dec(v_x_780_);
lean_dec(v_a_779_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(lean_object* v_a_797_, lean_object* v_b_798_, lean_object* v_a_799_, lean_object* v_a_800_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_a_797_, v_a_799_, v_a_800_);
if (lean_ptr_tag(v___x_802_) == 0)
{
lean_object* v_a_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_831_; 
v_a_803_ = lean_ctor_get(v___x_802_, 0);
v_isSharedCheck_831_ = !lean_is_exclusive(v___x_802_);
if (v_isSharedCheck_831_ == 0)
{
v___x_805_ = v___x_802_;
v_isShared_806_ = v_isSharedCheck_831_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_a_803_);
lean_dec(v___x_802_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_831_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
if (lean_obj_tag(v_a_803_) == 1)
{
lean_object* v_val_807_; lean_object* v___x_808_; 
lean_del_object(v___x_805_);
v_val_807_ = lean_ctor_get(v_a_803_, 0);
v___x_808_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_b_798_, v_a_799_, v_a_800_);
if (lean_ptr_tag(v___x_808_) == 0)
{
lean_object* v_a_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_826_; 
v_a_809_ = lean_ctor_get(v___x_808_, 0);
v_isSharedCheck_826_ = !lean_is_exclusive(v___x_808_);
if (v_isSharedCheck_826_ == 0)
{
v___x_811_ = v___x_808_;
v_isShared_812_ = v_isSharedCheck_826_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_a_809_);
lean_dec(v___x_808_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_826_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
if (lean_obj_tag(v_a_809_) == 1)
{
lean_object* v_val_813_; uint8_t v___x_814_; 
v_val_813_ = lean_ctor_get(v_a_809_, 0);
lean_inc(v_val_813_);
lean_dec_ref_known(v_a_809_, 1);
v___x_814_ = lean_nat_dec_eq(v_val_807_, v_val_813_);
lean_dec(v_val_813_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; lean_object* v___x_817_; 
lean_dec_ref_known(v_a_803_, 1);
v___x_815_ = lean_box(0);
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 0, v___x_815_);
v___x_817_ = v___x_811_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v___x_815_);
v___x_817_ = v_reuseFailAlloc_818_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
return v___x_817_;
}
}
else
{
lean_object* v___x_820_; 
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 0, v_a_803_);
v___x_820_ = v___x_811_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v_a_803_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
return v___x_820_;
}
}
}
else
{
lean_object* v___x_822_; lean_object* v___x_824_; 
lean_dec(v_a_809_);
lean_dec_ref_known(v_a_803_, 1);
v___x_822_ = lean_box(0);
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 0, v___x_822_);
v___x_824_ = v___x_811_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_803_, 1);
return v___x_808_;
}
}
else
{
lean_object* v___x_827_; lean_object* v___x_829_; 
lean_dec(v_a_803_);
v___x_827_ = lean_box(0);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 0, v___x_827_);
v___x_829_ = v___x_805_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v___x_827_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
}
}
else
{
return v___x_802_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg___boxed(lean_object* v_a_832_, lean_object* v_b_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_832_, v_b_833_, v_a_834_, v_a_835_);
lean_dec_ref(v_a_835_);
lean_dec(v_a_834_);
lean_dec_ref(v_b_833_);
lean_dec_ref(v_a_832_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(lean_object* v_a_838_, lean_object* v_b_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_){
_start:
{
lean_object* v___x_851_; 
v___x_851_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_838_, v_b_839_, v_a_840_, v_a_848_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___boxed(lean_object* v_a_852_, lean_object* v_b_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(v_a_852_, v_b_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_);
lean_dec(v_a_863_);
lean_dec_ref(v_a_862_);
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
lean_dec(v_a_859_);
lean_dec_ref(v_a_858_);
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec(v_a_854_);
lean_dec_ref(v_b_853_);
lean_dec_ref(v_a_852_);
return v_res_865_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_867_ = lean_int_neg(v___x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(lean_object* v_a_868_, lean_object* v_b_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
uint8_t v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_882_ = 0;
v___x_883_ = lean_box(v___x_882_);
lean_inc_ref(v_a_868_);
v___x_884_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_884_, 0, v_a_868_);
lean_closure_set(v___x_884_, 1, v___x_883_);
v___x_885_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_884_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_885_) == 0)
{
lean_object* v_a_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_1037_; 
v_a_886_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_1037_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_888_ = v___x_885_;
v_isShared_889_ = v_isSharedCheck_1037_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_a_886_);
lean_dec(v___x_885_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_1037_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
if (lean_obj_tag(v_a_886_) == 1)
{
lean_object* v_val_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
lean_del_object(v___x_888_);
v_val_890_ = lean_ctor_get(v_a_886_, 0);
lean_inc(v_val_890_);
lean_dec_ref_known(v_a_886_, 1);
v___x_891_ = lean_box(v___x_882_);
lean_inc_ref(v_b_869_);
v___x_892_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_892_, 0, v_b_869_);
lean_closure_set(v___x_892_, 1, v___x_891_);
v___x_893_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_892_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_893_) == 0)
{
lean_object* v_a_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_1024_; 
v_a_894_ = lean_ctor_get(v___x_893_, 0);
v_isSharedCheck_1024_ = !lean_is_exclusive(v___x_893_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_896_ = v___x_893_;
v_isShared_897_ = v_isSharedCheck_1024_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_a_894_);
lean_dec(v___x_893_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_1024_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
if (lean_obj_tag(v_a_894_) == 1)
{
lean_object* v_val_898_; lean_object* v___x_899_; 
lean_del_object(v___x_896_);
v_val_898_ = lean_ctor_get(v_a_894_, 0);
lean_inc(v_val_898_);
lean_dec_ref_known(v_a_894_, 1);
v___x_899_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_868_, v_a_871_);
if (lean_ptr_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v___x_901_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_899_, 1);
v___x_901_ = l_Lean_Meta_Grind_getGeneration___redArg(v_b_869_, v_a_871_);
if (lean_ptr_tag(v___x_901_) == 0)
{
lean_object* v_a_902_; lean_object* v___y_904_; uint8_t v___x_1003_; 
v_a_902_ = lean_ctor_get(v___x_901_, 0);
lean_inc(v_a_902_);
lean_dec_ref_known(v___x_901_, 1);
v___x_1003_ = lean_nat_dec_le(v_a_900_, v_a_902_);
if (v___x_1003_ == 0)
{
lean_dec(v_a_902_);
v___y_904_ = v_a_900_;
goto v___jp_903_;
}
else
{
lean_dec(v_a_900_);
v___y_904_ = v_a_902_;
goto v___jp_903_;
}
v___jp_903_:
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; 
lean_inc(v_val_898_);
lean_inc(v_val_890_);
v___x_905_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_905_, 0, v_val_890_);
lean_ctor_set(v___x_905_, 1, v_val_898_);
v___x_906_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_905_);
v___x_907_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_907_, 0, v_a_868_);
lean_ctor_set(v___x_907_, 1, v_b_869_);
lean_ctor_set(v___x_907_, 2, v_val_890_);
lean_ctor_set(v___x_907_, 3, v_val_898_);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_906_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = l_Lean_Meta_Grind_Arith_Linear_RingEqCnstr_cleanupDenominators(v___x_908_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_909_) == 0)
{
lean_object* v_a_910_; lean_object* v_p_911_; lean_object* v___x_912_; 
v_a_910_ = lean_ctor_get(v___x_909_, 0);
lean_inc(v_a_910_);
lean_dec_ref_known(v___x_909_, 1);
v_p_911_ = lean_ctor_get(v_a_910_, 0);
lean_inc(v___y_904_);
lean_inc_ref(v_p_911_);
v___x_912_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_911_, v___y_904_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_912_) == 0)
{
lean_object* v_a_913_; lean_object* v___x_914_; 
v_a_913_ = lean_ctor_get(v___x_912_, 0);
lean_inc(v_a_913_);
lean_dec_ref_known(v___x_912_, 1);
v___x_914_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_913_, v___x_882_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_914_) == 0)
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_978_; 
v_a_915_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_978_ == 0)
{
v___x_917_ = v___x_914_;
v_isShared_918_ = v_isSharedCheck_978_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_914_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_978_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
if (lean_obj_tag(v_a_915_) == 1)
{
lean_object* v_val_919_; lean_object* v___x_920_; lean_object* v___x_921_; uint8_t v___x_922_; 
v_val_919_ = lean_ctor_get(v_a_915_, 0);
lean_inc_n(v_val_919_, 2);
lean_dec_ref_known(v_a_915_, 1);
v___x_920_ = l_Lean_Grind_Linarith_Expr_norm(v_val_919_);
v___x_921_ = lean_box(0);
v___x_922_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_920_, v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
lean_del_object(v___x_917_);
lean_inc(v_a_910_);
v___x_923_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_923_, 0, v_a_910_);
lean_ctor_set(v___x_923_, 1, v_val_919_);
lean_inc(v___x_920_);
v___x_924_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_924_, 0, v___x_920_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*2, v___x_882_);
v___x_925_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_924_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_925_) == 0)
{
lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_968_; 
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_968_ == 0)
{
lean_object* v_unused_969_; 
v_unused_969_ = lean_ctor_get(v___x_925_, 0);
lean_dec(v_unused_969_);
v___x_927_ = v___x_925_;
v_isShared_928_ = v_isSharedCheck_968_;
goto v_resetjp_926_;
}
else
{
lean_dec(v___x_925_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_968_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_932_; 
v___x_929_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
lean_inc_ref(v_p_911_);
v___x_930_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_929_, v_p_911_);
if (v_isShared_928_ == 0)
{
lean_ctor_set_tag(v___x_927_, 1);
lean_ctor_set(v___x_927_, 0, v_a_910_);
v___x_932_ = v___x_927_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_a_910_);
v___x_932_ = v_reuseFailAlloc_967_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
lean_inc_ref(v___x_930_);
v___x_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_930_);
lean_ctor_set(v___x_933_, 1, v___x_932_);
v___x_934_ = l_Lean_Grind_Linarith_Poly_mul(v___x_920_, v___x_929_);
v___x_935_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v___x_930_, v___y_904_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_935_) == 0)
{
lean_object* v_a_936_; lean_object* v___x_937_; 
v_a_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc(v_a_936_);
lean_dec_ref_known(v___x_935_, 1);
v___x_937_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_936_, v___x_882_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
if (lean_ptr_tag(v___x_937_) == 0)
{
lean_object* v_a_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_950_; 
v_a_938_ = lean_ctor_get(v___x_937_, 0);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_937_);
if (v_isSharedCheck_950_ == 0)
{
v___x_940_ = v___x_937_;
v_isShared_941_ = v_isSharedCheck_950_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_a_938_);
lean_dec(v___x_937_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_950_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
if (lean_obj_tag(v_a_938_) == 1)
{
lean_object* v_val_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
lean_del_object(v___x_940_);
v_val_942_ = lean_ctor_get(v_a_938_, 0);
lean_inc(v_val_942_);
lean_dec_ref_known(v_a_938_, 1);
v___x_943_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_943_, 0, v___x_933_);
lean_ctor_set(v___x_943_, 1, v_val_942_);
v___x_944_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_944_, 0, v___x_934_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
lean_ctor_set_uint8(v___x_944_, sizeof(void*)*2, v___x_882_);
v___x_945_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_944_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
return v___x_945_;
}
else
{
lean_object* v___x_946_; lean_object* v___x_948_; 
lean_dec(v_a_938_);
lean_dec(v___x_934_);
lean_dec_ref_known(v___x_933_, 2);
v___x_946_ = lean_box(0);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 0, v___x_946_);
v___x_948_ = v___x_940_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v___x_946_);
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
else
{
lean_object* v_a_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_958_; 
lean_dec(v___x_934_);
lean_dec_ref_known(v___x_933_, 2);
v_a_951_ = lean_ctor_get(v___x_937_, 0);
v_isSharedCheck_958_ = !lean_is_exclusive(v___x_937_);
if (v_isSharedCheck_958_ == 0)
{
v___x_953_ = v___x_937_;
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_a_951_);
lean_dec(v___x_937_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_956_; 
if (v_isShared_954_ == 0)
{
v___x_956_ = v___x_953_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_a_951_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
}
else
{
lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_966_; 
lean_dec(v___x_934_);
lean_dec_ref_known(v___x_933_, 2);
v_a_959_ = lean_ctor_get(v___x_935_, 0);
v_isSharedCheck_966_ = !lean_is_exclusive(v___x_935_);
if (v_isSharedCheck_966_ == 0)
{
v___x_961_ = v___x_935_;
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_dec(v___x_935_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_964_; 
if (v_isShared_962_ == 0)
{
v___x_964_ = v___x_961_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_a_959_);
v___x_964_ = v_reuseFailAlloc_965_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
return v___x_964_;
}
}
}
}
}
}
else
{
lean_dec(v___x_920_);
lean_dec(v_a_910_);
lean_dec(v___y_904_);
return v___x_925_;
}
}
else
{
lean_object* v___x_970_; lean_object* v___x_972_; 
lean_dec(v___x_920_);
lean_dec(v_val_919_);
lean_dec(v_a_910_);
lean_dec(v___y_904_);
v___x_970_ = lean_box(0);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 0, v___x_970_);
v___x_972_ = v___x_917_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v___x_970_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
else
{
lean_object* v___x_974_; lean_object* v___x_976_; 
lean_dec(v_a_915_);
lean_dec(v_a_910_);
lean_dec(v___y_904_);
v___x_974_ = lean_box(0);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 0, v___x_974_);
v___x_976_ = v___x_917_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_974_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
return v___x_976_;
}
}
}
}
else
{
lean_object* v_a_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_986_; 
lean_dec(v_a_910_);
lean_dec(v___y_904_);
v_a_979_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_986_ == 0)
{
v___x_981_ = v___x_914_;
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_a_979_);
lean_dec(v___x_914_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_984_; 
if (v_isShared_982_ == 0)
{
v___x_984_ = v___x_981_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_a_979_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
else
{
lean_object* v_a_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_994_; 
lean_dec(v_a_910_);
lean_dec(v___y_904_);
v_a_987_ = lean_ctor_get(v___x_912_, 0);
v_isSharedCheck_994_ = !lean_is_exclusive(v___x_912_);
if (v_isSharedCheck_994_ == 0)
{
v___x_989_ = v___x_912_;
v_isShared_990_ = v_isSharedCheck_994_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_a_987_);
lean_dec(v___x_912_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_994_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v___x_992_; 
if (v_isShared_990_ == 0)
{
v___x_992_ = v___x_989_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_a_987_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
return v___x_992_;
}
}
}
}
else
{
lean_object* v_a_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1002_; 
lean_dec(v___y_904_);
v_a_995_ = lean_ctor_get(v___x_909_, 0);
v_isSharedCheck_1002_ = !lean_is_exclusive(v___x_909_);
if (v_isSharedCheck_1002_ == 0)
{
v___x_997_ = v___x_909_;
v_isShared_998_ = v_isSharedCheck_1002_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_a_995_);
lean_dec(v___x_909_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1002_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v___x_1000_; 
if (v_isShared_998_ == 0)
{
v___x_1000_ = v___x_997_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v_a_995_);
v___x_1000_ = v_reuseFailAlloc_1001_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
return v___x_1000_;
}
}
}
}
}
else
{
lean_object* v_a_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1011_; 
lean_dec(v_a_900_);
lean_dec(v_val_898_);
lean_dec(v_val_890_);
lean_dec_ref(v_b_869_);
lean_dec_ref(v_a_868_);
v_a_1004_ = lean_ctor_get(v___x_901_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_901_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1006_ = v___x_901_;
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_a_1004_);
lean_dec(v___x_901_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1011_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1009_; 
if (v_isShared_1007_ == 0)
{
v___x_1009_ = v___x_1006_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_a_1004_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
}
}
else
{
lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1019_; 
lean_dec(v_val_898_);
lean_dec(v_val_890_);
lean_dec_ref(v_b_869_);
lean_dec_ref(v_a_868_);
v_a_1012_ = lean_ctor_get(v___x_899_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1014_ = v___x_899_;
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v___x_899_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1017_; 
if (v_isShared_1015_ == 0)
{
v___x_1017_ = v___x_1014_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_a_1012_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1022_; 
lean_dec(v_a_894_);
lean_dec(v_val_890_);
lean_dec_ref(v_b_869_);
lean_dec_ref(v_a_868_);
v___x_1020_ = lean_box(0);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 0, v___x_1020_);
v___x_1022_ = v___x_896_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1020_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
}
else
{
lean_object* v_a_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1032_; 
lean_dec(v_val_890_);
lean_dec_ref(v_b_869_);
lean_dec_ref(v_a_868_);
v_a_1025_ = lean_ctor_get(v___x_893_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_893_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1027_ = v___x_893_;
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_a_1025_);
lean_dec(v___x_893_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1030_; 
if (v_isShared_1028_ == 0)
{
v___x_1030_ = v___x_1027_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_a_1025_);
v___x_1030_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
return v___x_1030_;
}
}
}
}
else
{
lean_object* v___x_1033_; lean_object* v___x_1035_; 
lean_dec(v_a_886_);
lean_dec_ref(v_b_869_);
lean_dec_ref(v_a_868_);
v___x_1033_ = lean_box(0);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v___x_1033_);
v___x_1035_ = v___x_888_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v___x_1033_);
v___x_1035_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
return v___x_1035_;
}
}
}
}
else
{
lean_object* v_a_1038_; lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1045_; 
lean_dec_ref(v_b_869_);
lean_dec_ref(v_a_868_);
v_a_1038_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1040_ = v___x_885_;
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
else
{
lean_inc(v_a_1038_);
lean_dec(v___x_885_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v___x_1043_; 
if (v_isShared_1041_ == 0)
{
v___x_1043_ = v___x_1040_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_a_1038_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___boxed(lean_object* v_a_1046_, lean_object* v_b_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(v_a_1046_, v_b_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_);
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec(v_a_1049_);
lean_dec(v_a_1048_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(lean_object* v_a_1061_, lean_object* v_b_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_){
_start:
{
uint8_t v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = 0;
lean_inc_ref(v_a_1061_);
v___x_1076_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_1061_, v___x_1075_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
if (lean_ptr_tag(v___x_1076_) == 0)
{
lean_object* v_a_1077_; lean_object* v___x_1079_; uint8_t v_isShared_1080_; uint8_t v_isSharedCheck_1121_; 
v_a_1077_ = lean_ctor_get(v___x_1076_, 0);
v_isSharedCheck_1121_ = !lean_is_exclusive(v___x_1076_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1079_ = v___x_1076_;
v_isShared_1080_ = v_isSharedCheck_1121_;
goto v_resetjp_1078_;
}
else
{
lean_inc(v_a_1077_);
lean_dec(v___x_1076_);
v___x_1079_ = lean_box(0);
v_isShared_1080_ = v_isSharedCheck_1121_;
goto v_resetjp_1078_;
}
v_resetjp_1078_:
{
if (lean_obj_tag(v_a_1077_) == 1)
{
lean_object* v_val_1081_; lean_object* v___x_1082_; 
lean_del_object(v___x_1079_);
v_val_1081_ = lean_ctor_get(v_a_1077_, 0);
lean_inc(v_val_1081_);
lean_dec_ref_known(v_a_1077_, 1);
lean_inc_ref(v_b_1062_);
v___x_1082_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_1062_, v___x_1075_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
if (lean_ptr_tag(v___x_1082_) == 0)
{
lean_object* v_a_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1108_; 
v_a_1083_ = lean_ctor_get(v___x_1082_, 0);
v_isSharedCheck_1108_ = !lean_is_exclusive(v___x_1082_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1085_ = v___x_1082_;
v_isShared_1086_ = v_isSharedCheck_1108_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_a_1083_);
lean_dec(v___x_1082_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1108_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
if (lean_obj_tag(v_a_1083_) == 1)
{
lean_object* v_val_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; 
v_val_1087_ = lean_ctor_get(v_a_1083_, 0);
lean_inc_n(v_val_1087_, 2);
lean_dec_ref_known(v_a_1083_, 1);
lean_inc(v_val_1081_);
v___x_1088_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1088_, 0, v_val_1081_);
lean_ctor_set(v___x_1088_, 1, v_val_1087_);
v___x_1089_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1088_);
v___x_1090_ = lean_box(0);
v___x_1091_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_1089_, v___x_1090_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
lean_del_object(v___x_1085_);
lean_inc(v_val_1087_);
lean_inc(v_val_1081_);
lean_inc_ref(v_b_1062_);
lean_inc_ref(v_a_1061_);
v___x_1092_ = lean_alloc_ctor(10, 4, 0);
lean_ctor_set(v___x_1092_, 0, v_a_1061_);
lean_ctor_set(v___x_1092_, 1, v_b_1062_);
lean_ctor_set(v___x_1092_, 2, v_val_1081_);
lean_ctor_set(v___x_1092_, 3, v_val_1087_);
lean_inc(v___x_1089_);
v___x_1093_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1093_, 0, v___x_1089_);
lean_ctor_set(v___x_1093_, 1, v___x_1092_);
lean_ctor_set_uint8(v___x_1093_, sizeof(void*)*2, v___x_1075_);
v___x_1094_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1093_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
if (lean_ptr_tag(v___x_1094_) == 0)
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
lean_dec_ref_known(v___x_1094_, 1);
v___x_1095_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_1096_ = l_Lean_Grind_Linarith_Poly_mul(v___x_1089_, v___x_1095_);
v___x_1097_ = lean_alloc_ctor(10, 4, 0);
lean_ctor_set(v___x_1097_, 0, v_b_1062_);
lean_ctor_set(v___x_1097_, 1, v_a_1061_);
lean_ctor_set(v___x_1097_, 2, v_val_1087_);
lean_ctor_set(v___x_1097_, 3, v_val_1081_);
v___x_1098_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
lean_ctor_set_uint8(v___x_1098_, sizeof(void*)*2, v___x_1075_);
v___x_1099_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1098_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
return v___x_1099_;
}
else
{
lean_dec(v___x_1089_);
lean_dec(v_val_1087_);
lean_dec(v_val_1081_);
lean_dec_ref(v_b_1062_);
lean_dec_ref(v_a_1061_);
return v___x_1094_;
}
}
else
{
lean_object* v___x_1100_; lean_object* v___x_1102_; 
lean_dec(v___x_1089_);
lean_dec(v_val_1087_);
lean_dec(v_val_1081_);
lean_dec_ref(v_b_1062_);
lean_dec_ref(v_a_1061_);
v___x_1100_ = lean_box(0);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1100_);
v___x_1102_ = v___x_1085_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_1100_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
return v___x_1102_;
}
}
}
else
{
lean_object* v___x_1104_; lean_object* v___x_1106_; 
lean_dec(v_a_1083_);
lean_dec(v_val_1081_);
lean_dec_ref(v_b_1062_);
lean_dec_ref(v_a_1061_);
v___x_1104_ = lean_box(0);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1104_);
v___x_1106_ = v___x_1085_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v___x_1104_);
v___x_1106_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
return v___x_1106_;
}
}
}
}
else
{
lean_object* v_a_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1116_; 
lean_dec(v_val_1081_);
lean_dec_ref(v_b_1062_);
lean_dec_ref(v_a_1061_);
v_a_1109_ = lean_ctor_get(v___x_1082_, 0);
v_isSharedCheck_1116_ = !lean_is_exclusive(v___x_1082_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1111_ = v___x_1082_;
v_isShared_1112_ = v_isSharedCheck_1116_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_a_1109_);
lean_dec(v___x_1082_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1116_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1114_; 
if (v_isShared_1112_ == 0)
{
v___x_1114_ = v___x_1111_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_a_1109_);
v___x_1114_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
return v___x_1114_;
}
}
}
}
else
{
lean_object* v___x_1117_; lean_object* v___x_1119_; 
lean_dec(v_a_1077_);
lean_dec_ref(v_b_1062_);
lean_dec_ref(v_a_1061_);
v___x_1117_ = lean_box(0);
if (v_isShared_1080_ == 0)
{
lean_ctor_set(v___x_1079_, 0, v___x_1117_);
v___x_1119_ = v___x_1079_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_1117_);
v___x_1119_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
return v___x_1119_;
}
}
}
}
else
{
lean_object* v_a_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1129_; 
lean_dec_ref(v_b_1062_);
lean_dec_ref(v_a_1061_);
v_a_1122_ = lean_ctor_get(v___x_1076_, 0);
v_isSharedCheck_1129_ = !lean_is_exclusive(v___x_1076_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1124_ = v___x_1076_;
v_isShared_1125_ = v_isSharedCheck_1129_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_a_1122_);
lean_dec(v___x_1076_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1129_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1127_; 
if (v_isShared_1125_ == 0)
{
v___x_1127_ = v___x_1124_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v_a_1122_);
v___x_1127_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
return v___x_1127_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27___boxed(lean_object* v_a_1130_, lean_object* v_b_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(v_a_1130_, v_b_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_);
lean_dec(v_a_1142_);
lean_dec_ref(v_a_1141_);
lean_dec(v_a_1140_);
lean_dec_ref(v_a_1139_);
lean_dec(v_a_1138_);
lean_dec_ref(v_a_1137_);
lean_dec(v_a_1136_);
lean_dec_ref(v_a_1135_);
lean_dec(v_a_1134_);
lean_dec(v_a_1133_);
lean_dec(v_a_1132_);
return v_res_1144_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(lean_object* v_msg_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v___x_1159_; lean_object* v___f_1160_; lean_object* v___x_2521__overap_1161_; lean_object* v___x_1162_; 
v___x_1159_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0);
v___f_1160_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1160_, 0, v___x_1159_);
v___x_2521__overap_1161_ = lean_panic_fn_borrowed(v___f_1160_, v_msg_1146_);
lean_dec_ref(v___f_1160_);
lean_inc(v___y_1157_);
lean_inc_ref(v___y_1156_);
lean_inc(v___y_1155_);
lean_inc_ref(v___y_1154_);
lean_inc(v___y_1153_);
lean_inc_ref(v___y_1152_);
lean_inc(v___y_1151_);
lean_inc_ref(v___y_1150_);
lean_inc(v___y_1149_);
lean_inc(v___y_1148_);
lean_inc(v___y_1147_);
v___x_1162_ = lean_apply_12(v___x_2521__overap_1161_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, lean_box(0));
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___boxed(lean_object* v_msg_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v_res_1176_; 
v_res_1176_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(v_msg_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec(v___y_1165_);
lean_dec(v___y_1164_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__1(lean_object* v_a_1177_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_nat_to_int(v_a_1177_);
return v___x_1178_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3(void){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1182_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__2));
v___x_1183_ = lean_unsigned_to_nat(42u);
v___x_1184_ = lean_unsigned_to_nat(87u);
v___x_1185_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__1));
v___x_1186_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__0));
v___x_1187_ = l_mkPanicMessageWithDecl(v___x_1186_, v___x_1185_, v___x_1184_, v___x_1183_, v___x_1182_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(lean_object* v_c_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v_c_1204_; lean_object* v_c_1210_; lean_object* v_p_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; lean_object* v___y_1217_; lean_object* v___y_1218_; lean_object* v___y_1219_; lean_object* v___y_1220_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___x_1247_; 
v___x_1247_ = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_);
if (lean_ptr_tag(v___x_1247_) == 0)
{
lean_object* v_a_1248_; uint8_t v___x_1249_; 
v_a_1248_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v___x_1247_, 1);
v___x_1249_ = lean_unbox(v_a_1248_);
lean_dec(v_a_1248_);
if (v___x_1249_ == 0)
{
lean_object* v_p_1250_; 
v_p_1250_ = lean_ctor_get(v_c_1188_, 0);
lean_inc(v_p_1250_);
v_c_1210_ = v_c_1188_;
v_p_1211_ = v_p_1250_;
v___y_1212_ = v_a_1189_;
v___y_1213_ = v_a_1190_;
v___y_1214_ = v_a_1191_;
v___y_1215_ = v_a_1192_;
v___y_1216_ = v_a_1193_;
v___y_1217_ = v_a_1194_;
v___y_1218_ = v_a_1195_;
v___y_1219_ = v_a_1196_;
v___y_1220_ = v_a_1197_;
v___y_1221_ = v_a_1198_;
v___y_1222_ = v_a_1199_;
goto v___jp_1209_;
}
else
{
lean_object* v_p_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; uint8_t v___x_1254_; 
v_p_1251_ = lean_ctor_get(v_c_1188_, 0);
v___x_1252_ = l_Lean_Grind_Linarith_Poly_gcdCoeffs(v_p_1251_);
v___x_1253_ = lean_unsigned_to_nat(1u);
v___x_1254_ = lean_nat_dec_eq(v___x_1252_, v___x_1253_);
if (v___x_1254_ == 0)
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
lean_inc(v___x_1252_);
v___x_1255_ = lean_nat_to_int(v___x_1252_);
lean_inc(v_p_1251_);
v___x_1256_ = l_Lean_Grind_Linarith_Poly_div(v_p_1251_, v___x_1255_);
lean_dec(v___x_1255_);
v___x_1257_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1252_);
lean_ctor_set(v___x_1257_, 1, v_c_1188_);
lean_inc(v___x_1256_);
v___x_1258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1256_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
v_c_1210_ = v___x_1258_;
v_p_1211_ = v___x_1256_;
v___y_1212_ = v_a_1189_;
v___y_1213_ = v_a_1190_;
v___y_1214_ = v_a_1191_;
v___y_1215_ = v_a_1192_;
v___y_1216_ = v_a_1193_;
v___y_1217_ = v_a_1194_;
v___y_1218_ = v_a_1195_;
v___y_1219_ = v_a_1196_;
v___y_1220_ = v_a_1197_;
v___y_1221_ = v_a_1198_;
v___y_1222_ = v_a_1199_;
goto v___jp_1209_;
}
else
{
lean_inc(v_p_1251_);
lean_dec(v___x_1252_);
v_c_1210_ = v_c_1188_;
v_p_1211_ = v_p_1251_;
v___y_1212_ = v_a_1189_;
v___y_1213_ = v_a_1190_;
v___y_1214_ = v_a_1191_;
v___y_1215_ = v_a_1192_;
v___y_1216_ = v_a_1193_;
v___y_1217_ = v_a_1194_;
v___y_1218_ = v_a_1195_;
v___y_1219_ = v_a_1196_;
v___y_1220_ = v_a_1197_;
v___y_1221_ = v_a_1198_;
v___y_1222_ = v_a_1199_;
goto v___jp_1209_;
}
}
}
else
{
lean_object* v_a_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1266_; 
lean_dec_ref(v_c_1188_);
v_a_1259_ = lean_ctor_get(v___x_1247_, 0);
v_isSharedCheck_1266_ = !lean_is_exclusive(v___x_1247_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1261_ = v___x_1247_;
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_a_1259_);
lean_dec(v___x_1247_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1264_; 
if (v_isShared_1262_ == 0)
{
v___x_1264_ = v___x_1261_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_a_1259_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
v___jp_1201_:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1205_ = lean_nat_abs(v___y_1203_);
lean_dec(v___y_1203_);
v___x_1206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1206_, 0, v___y_1202_);
lean_ctor_set(v___x_1206_, 1, v_c_1204_);
v___x_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1205_);
lean_ctor_set(v___x_1207_, 1, v___x_1206_);
v___x_1208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1207_);
return v___x_1208_;
}
v___jp_1209_:
{
lean_object* v___x_1223_; 
lean_inc(v_p_1211_);
v___x_1223_ = l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(v_p_1211_);
if (lean_obj_tag(v___x_1223_) == 1)
{
lean_object* v_val_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1244_; 
v_val_1224_ = lean_ctor_get(v___x_1223_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1223_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1226_ = v___x_1223_;
v_isShared_1227_ = v_isSharedCheck_1244_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_val_1224_);
lean_dec(v___x_1223_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1244_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v_fst_1228_; lean_object* v_snd_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1243_; 
v_fst_1228_ = lean_ctor_get(v_val_1224_, 0);
v_snd_1229_ = lean_ctor_get(v_val_1224_, 1);
v_isSharedCheck_1243_ = !lean_is_exclusive(v_val_1224_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1231_ = v_val_1224_;
v_isShared_1232_ = v_isSharedCheck_1243_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_snd_1229_);
lean_inc(v_fst_1228_);
lean_dec(v_val_1224_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1243_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1233_; uint8_t v___x_1234_; 
v___x_1233_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_1234_ = lean_int_dec_lt(v_fst_1228_, v___x_1233_);
if (v___x_1234_ == 0)
{
lean_del_object(v___x_1231_);
lean_del_object(v___x_1226_);
lean_dec(v_p_1211_);
v___y_1202_ = v_snd_1229_;
v___y_1203_ = v_fst_1228_;
v_c_1204_ = v_c_1210_;
goto v___jp_1201_;
}
else
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1238_; 
v___x_1235_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_1236_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1211_, v___x_1235_);
if (v_isShared_1227_ == 0)
{
lean_ctor_set_tag(v___x_1226_, 3);
lean_ctor_set(v___x_1226_, 0, v_c_1210_);
v___x_1238_ = v___x_1226_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v_c_1210_);
v___x_1238_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
lean_object* v___x_1240_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 1, v___x_1238_);
lean_ctor_set(v___x_1231_, 0, v___x_1236_);
v___x_1240_ = v___x_1231_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v___x_1236_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v___x_1238_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
v___y_1202_ = v_snd_1229_;
v___y_1203_ = v_fst_1228_;
v_c_1204_ = v___x_1240_;
goto v___jp_1201_;
}
}
}
}
}
}
else
{
lean_object* v___x_1245_; lean_object* v___x_1246_; 
lean_dec(v___x_1223_);
lean_dec(v_p_1211_);
lean_dec_ref(v_c_1210_);
v___x_1245_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3);
v___x_1246_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(v___x_1245_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_);
return v___x_1246_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___boxed(lean_object* v_c_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(v_c_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
lean_dec(v_a_1270_);
lean_dec(v_a_1269_);
lean_dec(v_a_1268_);
return v_res_1280_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = l_Lean_maxRecDepthErrorMessage;
v___x_1287_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
return v___x_1287_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1288_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3);
v___x_1289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
return v___x_1289_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1290_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4);
v___x_1291_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2));
v___x_1292_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1291_);
lean_ctor_set(v___x_1292_, 1, v___x_1290_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(lean_object* v_ref_1293_){
_start:
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1295_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5);
v___x_1296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1296_, 0, v_ref_1293_);
lean_ctor_set(v___x_1296_, 1, v___x_1295_);
v___x_1297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___boxed(lean_object* v_ref_1298_, lean_object* v___y_1299_){
_start:
{
lean_object* v_res_1300_; 
v_res_1300_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_1298_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(lean_object* v_00_u03b1_1301_, lean_object* v_ref_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_1302_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___boxed(lean_object* v_00_u03b1_1316_, lean_object* v_ref_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(v_00_u03b1_1316_, v_ref_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec(v___y_1326_);
lean_dec_ref(v___y_1325_);
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec(v___y_1318_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(lean_object* v_c_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_){
_start:
{
lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v___y_1358_; lean_object* v_toCold_1362_; lean_object* v_p_1363_; lean_object* v_currRecDepth_1364_; lean_object* v_ref_1365_; uint16_t v_optionFlags_1366_; uint8_t v_suppressElabErrors_1367_; uint8_t v_checkDeprecated_1368_; uint8_t v_isRecordingDeps_1369_; lean_object* v_options_1370_; lean_object* v_maxRecDepth_1371_; lean_object* v_inheritedTraceOptions_1372_; lean_object* v___x_1466_; uint8_t v___x_1467_; 
v_toCold_1362_ = lean_ctor_get(v_a_1341_, 0);
lean_inc_ref(v_toCold_1362_);
v_p_1363_ = lean_ctor_get(v_c_1331_, 0);
v_currRecDepth_1364_ = lean_ctor_get(v_a_1341_, 1);
lean_inc(v_currRecDepth_1364_);
v_ref_1365_ = lean_ctor_get(v_a_1341_, 2);
lean_inc(v_ref_1365_);
v_optionFlags_1366_ = lean_ctor_get_uint16(v_a_1341_, sizeof(void*)*3);
v_suppressElabErrors_1367_ = lean_ctor_get_uint8(v_a_1341_, sizeof(void*)*3 + 2);
v_checkDeprecated_1368_ = lean_ctor_get_uint8(v_a_1341_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1369_ = lean_ctor_get_uint8(v_a_1341_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_1341_);
v_options_1370_ = lean_ctor_get(v_toCold_1362_, 2);
lean_inc_ref(v_options_1370_);
v_maxRecDepth_1371_ = lean_ctor_get(v_toCold_1362_, 3);
v_inheritedTraceOptions_1372_ = lean_ctor_get(v_toCold_1362_, 11);
lean_inc_ref(v_inheritedTraceOptions_1372_);
v___x_1466_ = lean_unsigned_to_nat(0u);
v___x_1467_ = lean_nat_dec_eq(v_maxRecDepth_1371_, v___x_1466_);
if (v___x_1467_ == 0)
{
uint8_t v___x_1468_; 
v___x_1468_ = lean_nat_dec_eq(v_currRecDepth_1364_, v_maxRecDepth_1371_);
if (v___x_1468_ == 0)
{
goto v___jp_1373_;
}
else
{
lean_object* v___x_1469_; 
lean_dec_ref(v_inheritedTraceOptions_1372_);
lean_dec_ref(v_options_1370_);
lean_dec(v_currRecDepth_1364_);
lean_dec_ref(v_toCold_1362_);
lean_dec_ref(v_c_1331_);
v___x_1469_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_1365_);
return v___x_1469_;
}
}
else
{
goto v___jp_1373_;
}
v___jp_1344_:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_1359_, 0, v___y_1345_);
lean_ctor_set(v___x_1359_, 1, v___y_1347_);
lean_ctor_set(v___x_1359_, 2, v_c_1331_);
v___x_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1360_, 0, v___y_1346_);
lean_ctor_set(v___x_1360_, 1, v___x_1359_);
v_c_1331_ = v___x_1360_;
v_a_1332_ = v___y_1348_;
v_a_1333_ = v___y_1349_;
v_a_1334_ = v___y_1350_;
v_a_1335_ = v___y_1351_;
v_a_1336_ = v___y_1352_;
v_a_1337_ = v___y_1353_;
v_a_1338_ = v___y_1354_;
v_a_1339_ = v___y_1355_;
v_a_1340_ = v___y_1356_;
v_a_1341_ = v___y_1357_;
v_a_1342_ = v___y_1358_;
goto _start;
}
v___jp_1373_:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___x_1374_ = lean_unsigned_to_nat(1u);
v___x_1375_ = lean_nat_add(v_currRecDepth_1364_, v___x_1374_);
lean_dec(v_currRecDepth_1364_);
v___x_1376_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1376_, 0, v_toCold_1362_);
lean_ctor_set(v___x_1376_, 1, v___x_1375_);
lean_ctor_set(v___x_1376_, 2, v_ref_1365_);
lean_ctor_set_uint16(v___x_1376_, sizeof(void*)*3, v_optionFlags_1366_);
lean_ctor_set_uint8(v___x_1376_, sizeof(void*)*3 + 2, v_suppressElabErrors_1367_);
lean_ctor_set_uint8(v___x_1376_, sizeof(void*)*3 + 3, v_checkDeprecated_1368_);
lean_ctor_set_uint8(v___x_1376_, sizeof(void*)*3 + 4, v_isRecordingDeps_1369_);
lean_inc(v_p_1363_);
v___x_1377_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(v_p_1363_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v___x_1376_, v_a_1342_);
if (lean_ptr_tag(v___x_1377_) == 0)
{
lean_object* v_a_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1457_; 
v_a_1378_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1380_ = v___x_1377_;
v_isShared_1381_ = v_isSharedCheck_1457_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_a_1378_);
lean_dec(v___x_1377_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1457_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
if (lean_obj_tag(v_a_1378_) == 1)
{
lean_object* v_val_1382_; lean_object* v_snd_1383_; uint8_t v_hasTrace_1384_; 
lean_del_object(v___x_1380_);
v_val_1382_ = lean_ctor_get(v_a_1378_, 0);
lean_inc(v_val_1382_);
lean_dec_ref_known(v_a_1378_, 1);
v_snd_1383_ = lean_ctor_get(v_val_1382_, 1);
lean_inc(v_snd_1383_);
v_hasTrace_1384_ = lean_ctor_get_uint8(v_options_1370_, sizeof(void*)*1);
if (v_hasTrace_1384_ == 0)
{
lean_object* v_fst_1385_; lean_object* v_fst_1386_; lean_object* v_snd_1387_; 
lean_dec_ref(v_inheritedTraceOptions_1372_);
lean_dec_ref(v_options_1370_);
v_fst_1385_ = lean_ctor_get(v_val_1382_, 0);
lean_inc(v_fst_1385_);
lean_dec(v_val_1382_);
v_fst_1386_ = lean_ctor_get(v_snd_1383_, 0);
lean_inc(v_fst_1386_);
v_snd_1387_ = lean_ctor_get(v_snd_1383_, 1);
lean_inc(v_snd_1387_);
lean_dec(v_snd_1383_);
v___y_1345_ = v_fst_1385_;
v___y_1346_ = v_snd_1387_;
v___y_1347_ = v_fst_1386_;
v___y_1348_ = v_a_1332_;
v___y_1349_ = v_a_1333_;
v___y_1350_ = v_a_1334_;
v___y_1351_ = v_a_1335_;
v___y_1352_ = v_a_1336_;
v___y_1353_ = v_a_1337_;
v___y_1354_ = v_a_1338_;
v___y_1355_ = v_a_1339_;
v___y_1356_ = v_a_1340_;
v___y_1357_ = v___x_1376_;
v___y_1358_ = v_a_1342_;
goto v___jp_1344_;
}
else
{
lean_object* v_fst_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1452_; 
v_fst_1388_ = lean_ctor_get(v_val_1382_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v_val_1382_);
if (v_isSharedCheck_1452_ == 0)
{
lean_object* v_unused_1453_; 
v_unused_1453_ = lean_ctor_get(v_val_1382_, 1);
lean_dec(v_unused_1453_);
v___x_1390_ = v_val_1382_;
v_isShared_1391_ = v_isSharedCheck_1452_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_fst_1388_);
lean_dec(v_val_1382_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1452_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v_fst_1392_; lean_object* v_snd_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1451_; 
v_fst_1392_ = lean_ctor_get(v_snd_1383_, 0);
v_snd_1393_ = lean_ctor_get(v_snd_1383_, 1);
v_isSharedCheck_1451_ = !lean_is_exclusive(v_snd_1383_);
if (v_isSharedCheck_1451_ == 0)
{
v___x_1395_ = v_snd_1383_;
v_isShared_1396_ = v_isSharedCheck_1451_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_snd_1393_);
lean_inc(v_fst_1392_);
lean_dec(v_snd_1383_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1451_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; uint8_t v___x_1399_; 
v___x_1397_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_1398_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_1399_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1372_, v_options_1370_, v___x_1398_);
lean_dec_ref(v_options_1370_);
lean_dec_ref(v_inheritedTraceOptions_1372_);
if (v___x_1399_ == 0)
{
lean_del_object(v___x_1395_);
lean_del_object(v___x_1390_);
v___y_1345_ = v_fst_1388_;
v___y_1346_ = v_snd_1393_;
v___y_1347_ = v_fst_1392_;
v___y_1348_ = v_a_1332_;
v___y_1349_ = v_a_1333_;
v___y_1350_ = v_a_1334_;
v___y_1351_ = v_a_1335_;
v___y_1352_ = v_a_1336_;
v___y_1353_ = v_a_1337_;
v___y_1354_ = v_a_1338_;
v___y_1355_ = v_a_1339_;
v___y_1356_ = v_a_1340_;
v___y_1357_ = v___x_1376_;
v___y_1358_ = v_a_1342_;
goto v___jp_1344_;
}
else
{
lean_object* v___x_1400_; 
v___x_1400_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_1388_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v___x_1376_, v_a_1342_);
if (lean_ptr_tag(v___x_1400_) == 0)
{
lean_object* v_a_1401_; lean_object* v___x_1402_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1400_, 1);
v___x_1402_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v___x_1376_, v_a_1342_);
if (lean_ptr_tag(v___x_1402_) == 0)
{
lean_object* v_a_1403_; lean_object* v___x_1404_; 
v_a_1403_ = lean_ctor_get(v___x_1402_, 0);
lean_inc(v_a_1403_);
lean_dec_ref_known(v___x_1402_, 1);
v___x_1404_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_fst_1392_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v___x_1376_, v_a_1342_);
if (lean_ptr_tag(v___x_1404_) == 0)
{
lean_object* v_a_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1409_; 
v_a_1405_ = lean_ctor_get(v___x_1404_, 0);
lean_inc(v_a_1405_);
lean_dec_ref_known(v___x_1404_, 1);
v___x_1406_ = l_Lean_MessageData_ofExpr(v_a_1401_);
v___x_1407_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
if (v_isShared_1396_ == 0)
{
lean_ctor_set_tag(v___x_1395_, 8);
lean_ctor_set(v___x_1395_, 1, v___x_1407_);
lean_ctor_set(v___x_1395_, 0, v___x_1406_);
v___x_1409_ = v___x_1395_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v___x_1406_);
lean_ctor_set(v_reuseFailAlloc_1426_, 1, v___x_1407_);
v___x_1409_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1410_; lean_object* v___x_1412_; 
v___x_1410_ = l_Lean_MessageData_ofExpr(v_a_1403_);
if (v_isShared_1391_ == 0)
{
lean_ctor_set_tag(v___x_1390_, 8);
lean_ctor_set(v___x_1390_, 1, v___x_1410_);
lean_ctor_set(v___x_1390_, 0, v___x_1409_);
v___x_1412_ = v___x_1390_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1425_, 1, v___x_1410_);
v___x_1412_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1413_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1412_);
lean_ctor_set(v___x_1413_, 1, v___x_1407_);
v___x_1414_ = l_Lean_MessageData_ofExpr(v_a_1405_);
v___x_1415_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1413_);
lean_ctor_set(v___x_1415_, 1, v___x_1414_);
v___x_1416_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_1397_, v___x_1415_, v_a_1339_, v_a_1340_, v___x_1376_, v_a_1342_);
if (lean_ptr_tag(v___x_1416_) == 0)
{
lean_dec_ref_known(v___x_1416_, 1);
v___y_1345_ = v_fst_1388_;
v___y_1346_ = v_snd_1393_;
v___y_1347_ = v_fst_1392_;
v___y_1348_ = v_a_1332_;
v___y_1349_ = v_a_1333_;
v___y_1350_ = v_a_1334_;
v___y_1351_ = v_a_1335_;
v___y_1352_ = v_a_1336_;
v___y_1353_ = v_a_1337_;
v___y_1354_ = v_a_1338_;
v___y_1355_ = v_a_1339_;
v___y_1356_ = v_a_1340_;
v___y_1357_ = v___x_1376_;
v___y_1358_ = v_a_1342_;
goto v___jp_1344_;
}
else
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1424_; 
lean_dec(v_snd_1393_);
lean_dec(v_fst_1392_);
lean_dec(v_fst_1388_);
lean_dec_ref_known(v___x_1376_, 3);
lean_dec_ref(v_c_1331_);
v_a_1417_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1419_ = v___x_1416_;
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1416_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v___x_1422_; 
if (v_isShared_1420_ == 0)
{
v___x_1422_ = v___x_1419_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v_a_1417_);
v___x_1422_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
return v___x_1422_;
}
}
}
}
}
}
else
{
lean_object* v_a_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1434_; 
lean_dec(v_a_1403_);
lean_dec(v_a_1401_);
lean_del_object(v___x_1395_);
lean_dec(v_snd_1393_);
lean_dec(v_fst_1392_);
lean_del_object(v___x_1390_);
lean_dec(v_fst_1388_);
lean_dec_ref_known(v___x_1376_, 3);
lean_dec_ref(v_c_1331_);
v_a_1427_ = lean_ctor_get(v___x_1404_, 0);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1404_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1429_ = v___x_1404_;
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_a_1427_);
lean_dec(v___x_1404_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1434_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1432_; 
if (v_isShared_1430_ == 0)
{
v___x_1432_ = v___x_1429_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_a_1427_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
}
else
{
lean_object* v_a_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1442_; 
lean_dec(v_a_1401_);
lean_del_object(v___x_1395_);
lean_dec(v_snd_1393_);
lean_dec(v_fst_1392_);
lean_del_object(v___x_1390_);
lean_dec(v_fst_1388_);
lean_dec_ref_known(v___x_1376_, 3);
lean_dec_ref(v_c_1331_);
v_a_1435_ = lean_ctor_get(v___x_1402_, 0);
v_isSharedCheck_1442_ = !lean_is_exclusive(v___x_1402_);
if (v_isSharedCheck_1442_ == 0)
{
v___x_1437_ = v___x_1402_;
v_isShared_1438_ = v_isSharedCheck_1442_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_a_1435_);
lean_dec(v___x_1402_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1442_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v___x_1440_; 
if (v_isShared_1438_ == 0)
{
v___x_1440_ = v___x_1437_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v_a_1435_);
v___x_1440_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
return v___x_1440_;
}
}
}
}
else
{
lean_object* v_a_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1450_; 
lean_del_object(v___x_1395_);
lean_dec(v_snd_1393_);
lean_dec(v_fst_1392_);
lean_del_object(v___x_1390_);
lean_dec(v_fst_1388_);
lean_dec_ref_known(v___x_1376_, 3);
lean_dec_ref(v_c_1331_);
v_a_1443_ = lean_ctor_get(v___x_1400_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v___x_1400_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1445_ = v___x_1400_;
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_a_1443_);
lean_dec(v___x_1400_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___x_1448_; 
if (v_isShared_1446_ == 0)
{
v___x_1448_ = v___x_1445_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v_a_1443_);
v___x_1448_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
return v___x_1448_;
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
lean_object* v___x_1455_; 
lean_dec(v_a_1378_);
lean_dec_ref_known(v___x_1376_, 3);
lean_dec_ref(v_inheritedTraceOptions_1372_);
lean_dec_ref(v_options_1370_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 0, v_c_1331_);
v___x_1455_ = v___x_1380_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_c_1331_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
else
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1465_; 
lean_dec_ref_known(v___x_1376_, 3);
lean_dec_ref(v_inheritedTraceOptions_1372_);
lean_dec_ref(v_options_1370_);
lean_dec_ref(v_c_1331_);
v_a_1458_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1460_ = v___x_1377_;
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1377_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_a_1458_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts___boxed(lean_object* v_c_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_){
_start:
{
lean_object* v_res_1483_; 
v_res_1483_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(v_c_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_);
lean_dec(v_a_1481_);
lean_dec(v_a_1479_);
lean_dec_ref(v_a_1478_);
lean_dec(v_a_1477_);
lean_dec_ref(v_a_1476_);
lean_dec(v_a_1475_);
lean_dec_ref(v_a_1474_);
lean_dec(v_a_1473_);
lean_dec(v_a_1472_);
lean_dec(v_a_1471_);
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_msg_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v_ref_1490_; lean_object* v___x_1491_; lean_object* v_a_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1500_; 
v_ref_1490_ = lean_ctor_get(v___y_1487_, 2);
v___x_1491_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msg_1484_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_);
v_a_1492_ = lean_ctor_get(v___x_1491_, 0);
v_isSharedCheck_1500_ = !lean_is_exclusive(v___x_1491_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1494_ = v___x_1491_;
v_isShared_1495_ = v_isSharedCheck_1500_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_a_1492_);
lean_dec(v___x_1491_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1500_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1496_; lean_object* v___x_1498_; 
lean_inc(v_ref_1490_);
v___x_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1496_, 0, v_ref_1490_);
lean_ctor_set(v___x_1496_, 1, v_a_1492_);
if (v_isShared_1495_ == 0)
{
lean_ctor_set_tag(v___x_1494_, 1);
lean_ctor_set(v___x_1494_, 0, v___x_1496_);
v___x_1498_ = v___x_1494_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v___x_1496_);
v___x_1498_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
return v___x_1498_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_msg_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
lean_object* v_res_1507_; 
v_res_1507_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v_msg_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_);
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
lean_dec(v___y_1503_);
lean_dec_ref(v___y_1502_);
return v_res_1507_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1509_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0));
v___x_1510_ = l_Lean_stringToMessageData(v___x_1509_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
if (lean_ptr_tag(v___x_1523_) == 0)
{
lean_object* v_a_1524_; lean_object* v___x_1526_; uint8_t v_isShared_1527_; uint8_t v_isSharedCheck_1535_; 
v_a_1524_ = lean_ctor_get(v___x_1523_, 0);
v_isSharedCheck_1535_ = !lean_is_exclusive(v___x_1523_);
if (v_isSharedCheck_1535_ == 0)
{
v___x_1526_ = v___x_1523_;
v_isShared_1527_ = v_isSharedCheck_1535_;
goto v_resetjp_1525_;
}
else
{
lean_inc(v_a_1524_);
lean_dec(v___x_1523_);
v___x_1526_ = lean_box(0);
v_isShared_1527_ = v_isSharedCheck_1535_;
goto v_resetjp_1525_;
}
v_resetjp_1525_:
{
lean_object* v_leFn_x3f_1528_; 
v_leFn_x3f_1528_ = lean_ctor_get(v_a_1524_, 20);
lean_inc(v_leFn_x3f_1528_);
lean_dec(v_a_1524_);
if (lean_obj_tag(v_leFn_x3f_1528_) == 1)
{
lean_object* v_val_1529_; lean_object* v___x_1531_; 
v_val_1529_ = lean_ctor_get(v_leFn_x3f_1528_, 0);
lean_inc(v_val_1529_);
lean_dec_ref_known(v_leFn_x3f_1528_, 1);
if (v_isShared_1527_ == 0)
{
lean_ctor_set(v___x_1526_, 0, v_val_1529_);
v___x_1531_ = v___x_1526_;
goto v_reusejp_1530_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v_val_1529_);
v___x_1531_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1530_;
}
v_reusejp_1530_:
{
return v___x_1531_;
}
}
else
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
lean_dec(v_leFn_x3f_1528_);
lean_del_object(v___x_1526_);
v___x_1533_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1);
v___x_1534_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1533_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
return v___x_1534_;
}
}
}
else
{
lean_object* v_a_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1543_; 
v_a_1536_ = lean_ctor_get(v___x_1523_, 0);
v_isSharedCheck_1543_ = !lean_is_exclusive(v___x_1523_);
if (v_isSharedCheck_1543_ == 0)
{
v___x_1538_ = v___x_1523_;
v_isShared_1539_ = v_isSharedCheck_1543_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_a_1536_);
lean_dec(v___x_1523_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1543_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1541_; 
if (v_isShared_1539_ == 0)
{
v___x_1541_ = v___x_1538_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1542_; 
v_reuseFailAlloc_1542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1542_, 0, v_a_1536_);
v___x_1541_ = v_reuseFailAlloc_1542_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
return v___x_1541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___boxed(lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v___y_1546_);
lean_dec(v___y_1545_);
lean_dec(v___y_1544_);
return v_res_1556_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1558_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0));
v___x_1559_ = l_Lean_stringToMessageData(v___x_1558_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
lean_object* v___x_1572_; 
v___x_1572_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_);
if (lean_ptr_tag(v___x_1572_) == 0)
{
lean_object* v_a_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1584_; 
v_a_1573_ = lean_ctor_get(v___x_1572_, 0);
v_isSharedCheck_1584_ = !lean_is_exclusive(v___x_1572_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1575_ = v___x_1572_;
v_isShared_1576_ = v_isSharedCheck_1584_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_a_1573_);
lean_dec(v___x_1572_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1584_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v_ltFn_x3f_1577_; 
v_ltFn_x3f_1577_ = lean_ctor_get(v_a_1573_, 21);
lean_inc(v_ltFn_x3f_1577_);
lean_dec(v_a_1573_);
if (lean_obj_tag(v_ltFn_x3f_1577_) == 1)
{
lean_object* v_val_1578_; lean_object* v___x_1580_; 
v_val_1578_ = lean_ctor_get(v_ltFn_x3f_1577_, 0);
lean_inc(v_val_1578_);
lean_dec_ref_known(v_ltFn_x3f_1577_, 1);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 0, v_val_1578_);
v___x_1580_ = v___x_1575_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_val_1578_);
v___x_1580_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
return v___x_1580_;
}
}
else
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
lean_dec(v_ltFn_x3f_1577_);
lean_del_object(v___x_1575_);
v___x_1582_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1);
v___x_1583_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1582_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_);
return v___x_1583_;
}
}
}
else
{
lean_object* v_a_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1592_; 
v_a_1585_ = lean_ctor_get(v___x_1572_, 0);
v_isSharedCheck_1592_ = !lean_is_exclusive(v___x_1572_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1587_ = v___x_1572_;
v_isShared_1588_ = v_isSharedCheck_1592_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_a_1585_);
lean_dec(v___x_1572_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1592_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1590_; 
if (v_isShared_1588_ == 0)
{
v___x_1590_ = v___x_1587_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_a_1585_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___boxed(lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_);
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec(v___y_1601_);
lean_dec_ref(v___y_1600_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec(v___y_1597_);
lean_dec_ref(v___y_1596_);
lean_dec(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec(v___y_1593_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(lean_object* v_p_1606_, uint8_t v_strict_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
if (v_strict_1607_ == 0)
{
lean_object* v___x_1620_; 
v___x_1620_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_ptr_tag(v___x_1620_) == 0)
{
lean_object* v_a_1621_; lean_object* v___x_1622_; 
v_a_1621_ = lean_ctor_get(v___x_1620_, 0);
lean_inc(v_a_1621_);
lean_dec_ref_known(v___x_1620_, 1);
v___x_1622_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_1606_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_ptr_tag(v___x_1622_) == 0)
{
lean_object* v_a_1623_; lean_object* v___x_1624_; 
v_a_1623_ = lean_ctor_get(v___x_1622_, 0);
lean_inc(v_a_1623_);
lean_dec_ref_known(v___x_1622_, 1);
v___x_1624_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_ptr_tag(v___x_1624_) == 0)
{
lean_object* v_a_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1634_; 
v_a_1625_ = lean_ctor_get(v___x_1624_, 0);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1624_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1627_ = v___x_1624_;
v_isShared_1628_ = v_isSharedCheck_1634_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_a_1625_);
lean_dec(v___x_1624_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1634_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v_ofNatZero_1629_; lean_object* v___x_1630_; lean_object* v___x_1632_; 
v_ofNatZero_1629_ = lean_ctor_get(v_a_1625_, 18);
lean_inc_ref(v_ofNatZero_1629_);
lean_dec(v_a_1625_);
v___x_1630_ = l_Lean_mkAppB(v_a_1621_, v_a_1623_, v_ofNatZero_1629_);
if (v_isShared_1628_ == 0)
{
lean_ctor_set(v___x_1627_, 0, v___x_1630_);
v___x_1632_ = v___x_1627_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1630_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
else
{
lean_object* v_a_1635_; lean_object* v___x_1637_; uint8_t v_isShared_1638_; uint8_t v_isSharedCheck_1642_; 
lean_dec(v_a_1623_);
lean_dec(v_a_1621_);
v_a_1635_ = lean_ctor_get(v___x_1624_, 0);
v_isSharedCheck_1642_ = !lean_is_exclusive(v___x_1624_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1637_ = v___x_1624_;
v_isShared_1638_ = v_isSharedCheck_1642_;
goto v_resetjp_1636_;
}
else
{
lean_inc(v_a_1635_);
lean_dec(v___x_1624_);
v___x_1637_ = lean_box(0);
v_isShared_1638_ = v_isSharedCheck_1642_;
goto v_resetjp_1636_;
}
v_resetjp_1636_:
{
lean_object* v___x_1640_; 
if (v_isShared_1638_ == 0)
{
v___x_1640_ = v___x_1637_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v_a_1635_);
v___x_1640_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
return v___x_1640_;
}
}
}
}
else
{
lean_dec(v_a_1621_);
return v___x_1622_;
}
}
else
{
return v___x_1620_;
}
}
else
{
lean_object* v___x_1643_; 
v___x_1643_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_ptr_tag(v___x_1643_) == 0)
{
lean_object* v_a_1644_; lean_object* v___x_1645_; 
v_a_1644_ = lean_ctor_get(v___x_1643_, 0);
lean_inc(v_a_1644_);
lean_dec_ref_known(v___x_1643_, 1);
v___x_1645_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_1606_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_ptr_tag(v___x_1645_) == 0)
{
lean_object* v_a_1646_; lean_object* v___x_1647_; 
v_a_1646_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_a_1646_);
lean_dec_ref_known(v___x_1645_, 1);
v___x_1647_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_ptr_tag(v___x_1647_) == 0)
{
lean_object* v_a_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1657_; 
v_a_1648_ = lean_ctor_get(v___x_1647_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1650_ = v___x_1647_;
v_isShared_1651_ = v_isSharedCheck_1657_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_a_1648_);
lean_dec(v___x_1647_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1657_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v_ofNatZero_1652_; lean_object* v___x_1653_; lean_object* v___x_1655_; 
v_ofNatZero_1652_ = lean_ctor_get(v_a_1648_, 18);
lean_inc_ref(v_ofNatZero_1652_);
lean_dec(v_a_1648_);
v___x_1653_ = l_Lean_mkAppB(v_a_1644_, v_a_1646_, v_ofNatZero_1652_);
if (v_isShared_1651_ == 0)
{
lean_ctor_set(v___x_1650_, 0, v___x_1653_);
v___x_1655_ = v___x_1650_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
else
{
lean_object* v_a_1658_; lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1665_; 
lean_dec(v_a_1646_);
lean_dec(v_a_1644_);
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
else
{
lean_dec(v_a_1644_);
return v___x_1645_;
}
}
else
{
return v___x_1643_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0___boxed(lean_object* v_p_1666_, lean_object* v_strict_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
uint8_t v_strict_boxed_1680_; lean_object* v_res_1681_; 
v_strict_boxed_1680_ = lean_unbox(v_strict_1667_);
v_res_1681_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(v_p_1666_, v_strict_boxed_1680_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
lean_dec(v___y_1670_);
lean_dec(v___y_1669_);
lean_dec(v___y_1668_);
lean_dec(v_p_1666_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(lean_object* v_c_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v_p_1695_; uint8_t v_strict_1696_; lean_object* v___x_1697_; 
v_p_1695_ = lean_ctor_get(v_c_1682_, 0);
v_strict_1696_ = lean_ctor_get_uint8(v_c_1682_, sizeof(void*)*2);
v___x_1697_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(v_p_1695_, v_strict_1696_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0___boxed(lean_object* v_c_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(v_c_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_, v___y_1709_);
lean_dec(v___y_1709_);
lean_dec_ref(v___y_1708_);
lean_dec(v___y_1707_);
lean_dec_ref(v___y_1706_);
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec(v___y_1701_);
lean_dec(v___y_1700_);
lean_dec(v___y_1699_);
lean_dec_ref(v_c_1698_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(lean_object* v_a_1712_, lean_object* v_x_1713_, lean_object* v_c_u2081_1714_, lean_object* v_b_1715_, lean_object* v_c_u2082_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_){
_start:
{
lean_object* v_toCold_1729_; lean_object* v_options_1730_; lean_object* v_p_1731_; lean_object* v_p_1732_; uint8_t v_strict_1733_; lean_object* v_inheritedTraceOptions_1734_; uint8_t v_hasTrace_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v_p_1740_; 
v_toCold_1729_ = lean_ctor_get(v_a_1726_, 0);
v_options_1730_ = lean_ctor_get(v_toCold_1729_, 2);
v_p_1731_ = lean_ctor_get(v_c_u2081_1714_, 0);
v_p_1732_ = lean_ctor_get(v_c_u2082_1716_, 0);
v_strict_1733_ = lean_ctor_get_uint8(v_c_u2082_1716_, sizeof(void*)*2);
v_inheritedTraceOptions_1734_ = lean_ctor_get(v_toCold_1729_, 11);
v_hasTrace_1735_ = lean_ctor_get_uint8(v_options_1730_, sizeof(void*)*1);
v___x_1736_ = lean_nat_to_int(v_a_1712_);
lean_inc(v_p_1732_);
v___x_1737_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1732_, v___x_1736_);
lean_dec(v___x_1736_);
v___x_1738_ = lean_int_neg(v_b_1715_);
lean_inc(v_p_1731_);
v___x_1739_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1731_, v___x_1738_);
lean_dec(v___x_1738_);
v_p_1740_ = l_Lean_Grind_Linarith_Poly_combine(v___x_1737_, v___x_1739_);
if (v_hasTrace_1735_ == 0)
{
goto v___jp_1741_;
}
else
{
lean_object* v_cls_1745_; lean_object* v___x_1746_; uint8_t v___x_1747_; 
v_cls_1745_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_1746_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2);
v___x_1747_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1734_, v_options_1730_, v___x_1746_);
if (v___x_1747_ == 0)
{
goto v___jp_1741_;
}
else
{
lean_object* v___x_1748_; 
v___x_1748_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_1713_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
if (lean_ptr_tag(v___x_1748_) == 0)
{
lean_object* v_a_1749_; lean_object* v___x_1750_; 
v_a_1749_ = lean_ctor_get(v___x_1748_, 0);
lean_inc(v_a_1749_);
lean_dec_ref_known(v___x_1748_, 1);
v___x_1750_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_u2081_1714_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
if (lean_ptr_tag(v___x_1750_) == 0)
{
lean_object* v_a_1751_; lean_object* v___x_1752_; 
v_a_1751_ = lean_ctor_get(v___x_1750_, 0);
lean_inc(v_a_1751_);
lean_dec_ref_known(v___x_1750_, 1);
v___x_1752_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(v_c_u2082_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
if (lean_ptr_tag(v___x_1752_) == 0)
{
lean_object* v_a_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; 
v_a_1753_ = lean_ctor_get(v___x_1752_, 0);
lean_inc(v_a_1753_);
lean_dec_ref_known(v___x_1752_, 1);
v___x_1754_ = l_Lean_MessageData_ofExpr(v_a_1749_);
v___x_1755_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_1756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1754_);
lean_ctor_set(v___x_1756_, 1, v___x_1755_);
v___x_1757_ = l_Lean_MessageData_ofExpr(v_a_1751_);
v___x_1758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1758_, 0, v___x_1756_);
lean_ctor_set(v___x_1758_, 1, v___x_1757_);
v___x_1759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1758_);
lean_ctor_set(v___x_1759_, 1, v___x_1755_);
v___x_1760_ = l_Lean_MessageData_ofExpr(v_a_1753_);
v___x_1761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1759_);
lean_ctor_set(v___x_1761_, 1, v___x_1760_);
v___x_1762_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_1745_, v___x_1761_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
if (lean_ptr_tag(v___x_1762_) == 0)
{
lean_dec_ref_known(v___x_1762_, 1);
goto v___jp_1741_;
}
else
{
lean_object* v_a_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1770_; 
lean_dec(v_p_1740_);
lean_dec_ref(v_c_u2082_1716_);
lean_dec_ref(v_c_u2081_1714_);
lean_dec(v_x_1713_);
v_a_1763_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1770_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1770_ == 0)
{
v___x_1765_ = v___x_1762_;
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_a_1763_);
lean_dec(v___x_1762_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1768_; 
if (v_isShared_1766_ == 0)
{
v___x_1768_ = v___x_1765_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v_a_1763_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
}
}
else
{
lean_object* v_a_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1778_; 
lean_dec(v_a_1751_);
lean_dec(v_a_1749_);
lean_dec(v_p_1740_);
lean_dec_ref(v_c_u2082_1716_);
lean_dec_ref(v_c_u2081_1714_);
lean_dec(v_x_1713_);
v_a_1771_ = lean_ctor_get(v___x_1752_, 0);
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1752_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1773_ = v___x_1752_;
v_isShared_1774_ = v_isSharedCheck_1778_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_a_1771_);
lean_dec(v___x_1752_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1778_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1776_; 
if (v_isShared_1774_ == 0)
{
v___x_1776_ = v___x_1773_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_a_1771_);
v___x_1776_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
return v___x_1776_;
}
}
}
}
else
{
lean_object* v_a_1779_; lean_object* v___x_1781_; uint8_t v_isShared_1782_; uint8_t v_isSharedCheck_1786_; 
lean_dec(v_a_1749_);
lean_dec(v_p_1740_);
lean_dec_ref(v_c_u2082_1716_);
lean_dec_ref(v_c_u2081_1714_);
lean_dec(v_x_1713_);
v_a_1779_ = lean_ctor_get(v___x_1750_, 0);
v_isSharedCheck_1786_ = !lean_is_exclusive(v___x_1750_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1781_ = v___x_1750_;
v_isShared_1782_ = v_isSharedCheck_1786_;
goto v_resetjp_1780_;
}
else
{
lean_inc(v_a_1779_);
lean_dec(v___x_1750_);
v___x_1781_ = lean_box(0);
v_isShared_1782_ = v_isSharedCheck_1786_;
goto v_resetjp_1780_;
}
v_resetjp_1780_:
{
lean_object* v___x_1784_; 
if (v_isShared_1782_ == 0)
{
v___x_1784_ = v___x_1781_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_a_1779_);
v___x_1784_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
return v___x_1784_;
}
}
}
}
else
{
lean_object* v_a_1787_; lean_object* v___x_1789_; uint8_t v_isShared_1790_; uint8_t v_isSharedCheck_1794_; 
lean_dec(v_p_1740_);
lean_dec_ref(v_c_u2082_1716_);
lean_dec_ref(v_c_u2081_1714_);
lean_dec(v_x_1713_);
v_a_1787_ = lean_ctor_get(v___x_1748_, 0);
v_isSharedCheck_1794_ = !lean_is_exclusive(v___x_1748_);
if (v_isSharedCheck_1794_ == 0)
{
v___x_1789_ = v___x_1748_;
v_isShared_1790_ = v_isSharedCheck_1794_;
goto v_resetjp_1788_;
}
else
{
lean_inc(v_a_1787_);
lean_dec(v___x_1748_);
v___x_1789_ = lean_box(0);
v_isShared_1790_ = v_isSharedCheck_1794_;
goto v_resetjp_1788_;
}
v_resetjp_1788_:
{
lean_object* v___x_1792_; 
if (v_isShared_1790_ == 0)
{
v___x_1792_ = v___x_1789_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v_a_1787_);
v___x_1792_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
return v___x_1792_;
}
}
}
}
}
v___jp_1741_:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
v___x_1742_ = lean_alloc_ctor(13, 3, 0);
lean_ctor_set(v___x_1742_, 0, v_x_1713_);
lean_ctor_set(v___x_1742_, 1, v_c_u2081_1714_);
lean_ctor_set(v___x_1742_, 2, v_c_u2082_1716_);
v___x_1743_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1743_, 0, v_p_1740_);
lean_ctor_set(v___x_1743_, 1, v___x_1742_);
lean_ctor_set_uint8(v___x_1743_, sizeof(void*)*2, v_strict_1733_);
v___x_1744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1743_);
return v___x_1744_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq___boxed(lean_object** _args){
lean_object* v_a_1795_ = _args[0];
lean_object* v_x_1796_ = _args[1];
lean_object* v_c_u2081_1797_ = _args[2];
lean_object* v_b_1798_ = _args[3];
lean_object* v_c_u2082_1799_ = _args[4];
lean_object* v_a_1800_ = _args[5];
lean_object* v_a_1801_ = _args[6];
lean_object* v_a_1802_ = _args[7];
lean_object* v_a_1803_ = _args[8];
lean_object* v_a_1804_ = _args[9];
lean_object* v_a_1805_ = _args[10];
lean_object* v_a_1806_ = _args[11];
lean_object* v_a_1807_ = _args[12];
lean_object* v_a_1808_ = _args[13];
lean_object* v_a_1809_ = _args[14];
lean_object* v_a_1810_ = _args[15];
lean_object* v_a_1811_ = _args[16];
_start:
{
lean_object* v_res_1812_; 
v_res_1812_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(v_a_1795_, v_x_1796_, v_c_u2081_1797_, v_b_1798_, v_c_u2082_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_);
lean_dec(v_a_1810_);
lean_dec_ref(v_a_1809_);
lean_dec(v_a_1808_);
lean_dec_ref(v_a_1807_);
lean_dec(v_a_1806_);
lean_dec_ref(v_a_1805_);
lean_dec(v_a_1804_);
lean_dec_ref(v_a_1803_);
lean_dec(v_a_1802_);
lean_dec(v_a_1801_);
lean_dec(v_a_1800_);
lean_dec(v_b_1798_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1813_, lean_object* v_msg_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_){
_start:
{
lean_object* v___x_1827_; 
v___x_1827_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v_msg_1814_, v___y_1822_, v___y_1823_, v___y_1824_, v___y_1825_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1828_, lean_object* v_msg_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
lean_object* v_res_1842_; 
v_res_1842_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1828_, v_msg_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
lean_dec(v___y_1840_);
lean_dec_ref(v___y_1839_);
lean_dec(v___y_1838_);
lean_dec_ref(v___y_1837_);
lean_dec(v___y_1836_);
lean_dec_ref(v___y_1835_);
lean_dec(v___y_1834_);
lean_dec_ref(v___y_1833_);
lean_dec(v___y_1832_);
lean_dec(v___y_1831_);
lean_dec(v___y_1830_);
return v_res_1842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(lean_object* v_a_1851_, lean_object* v_x_1852_, lean_object* v_c_u2081_1853_, lean_object* v_as_1854_, size_t v_sz_1855_, size_t v_i_1856_, lean_object* v_b_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
uint8_t v___x_1870_; 
v___x_1870_ = lean_usize_dec_lt(v_i_1856_, v_sz_1855_);
if (v___x_1870_ == 0)
{
lean_object* v___x_1871_; 
lean_dec_ref(v_c_u2081_1853_);
lean_dec(v_x_1852_);
lean_dec(v_a_1851_);
v___x_1871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1871_, 0, v_b_1857_);
return v___x_1871_;
}
else
{
lean_object* v_a_1872_; lean_object* v_fst_1873_; lean_object* v_snd_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
lean_dec_ref(v_b_1857_);
v_a_1872_ = lean_array_uget_borrowed(v_as_1854_, v_i_1856_);
v_fst_1873_ = lean_ctor_get(v_a_1872_, 0);
v_snd_1874_ = lean_ctor_get(v_a_1872_, 1);
v___x_1875_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
lean_inc(v_snd_1874_);
lean_inc_ref(v_c_u2081_1853_);
lean_inc(v_x_1852_);
lean_inc(v_a_1851_);
v___x_1876_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(v_a_1851_, v_x_1852_, v_c_u2081_1853_, v_fst_1873_, v_snd_1874_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1876_) == 0)
{
lean_object* v_a_1877_; lean_object* v___x_1878_; 
v_a_1877_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_a_1877_);
lean_dec_ref_known(v___x_1876_, 1);
v___x_1878_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v_a_1877_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1878_) == 0)
{
lean_object* v___x_1879_; 
lean_dec_ref_known(v___x_1878_, 1);
v___x_1879_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1879_) == 0)
{
lean_object* v_a_1880_; lean_object* v___x_1882_; uint8_t v_isShared_1883_; uint8_t v_isSharedCheck_1892_; 
v_a_1880_ = lean_ctor_get(v___x_1879_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1879_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1882_ = v___x_1879_;
v_isShared_1883_ = v_isSharedCheck_1892_;
goto v_resetjp_1881_;
}
else
{
lean_inc(v_a_1880_);
lean_dec(v___x_1879_);
v___x_1882_ = lean_box(0);
v_isShared_1883_ = v_isSharedCheck_1892_;
goto v_resetjp_1881_;
}
v_resetjp_1881_:
{
uint8_t v___x_1884_; 
v___x_1884_ = lean_unbox(v_a_1880_);
lean_dec(v_a_1880_);
if (v___x_1884_ == 0)
{
size_t v___x_1885_; size_t v___x_1886_; 
lean_del_object(v___x_1882_);
v___x_1885_ = ((size_t)1ULL);
v___x_1886_ = lean_usize_add(v_i_1856_, v___x_1885_);
v_i_1856_ = v___x_1886_;
v_b_1857_ = v___x_1875_;
goto _start;
}
else
{
lean_object* v___x_1888_; lean_object* v___x_1890_; 
lean_dec_ref(v_c_u2081_1853_);
lean_dec(v_x_1852_);
lean_dec(v_a_1851_);
v___x_1888_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2));
if (v_isShared_1883_ == 0)
{
lean_ctor_set(v___x_1882_, 0, v___x_1888_);
v___x_1890_ = v___x_1882_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1888_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
return v___x_1890_;
}
}
}
}
else
{
lean_object* v_a_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1900_; 
lean_dec_ref(v_c_u2081_1853_);
lean_dec(v_x_1852_);
lean_dec(v_a_1851_);
v_a_1893_ = lean_ctor_get(v___x_1879_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v___x_1879_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1895_ = v___x_1879_;
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_a_1893_);
lean_dec(v___x_1879_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1898_; 
if (v_isShared_1896_ == 0)
{
v___x_1898_ = v___x_1895_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v_a_1893_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
}
else
{
lean_object* v_a_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1908_; 
lean_dec_ref(v_c_u2081_1853_);
lean_dec(v_x_1852_);
lean_dec(v_a_1851_);
v_a_1901_ = lean_ctor_get(v___x_1878_, 0);
v_isSharedCheck_1908_ = !lean_is_exclusive(v___x_1878_);
if (v_isSharedCheck_1908_ == 0)
{
v___x_1903_ = v___x_1878_;
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_a_1901_);
lean_dec(v___x_1878_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1906_; 
if (v_isShared_1904_ == 0)
{
v___x_1906_ = v___x_1903_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v_a_1901_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
return v___x_1906_;
}
}
}
}
else
{
lean_object* v_a_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1916_; 
lean_dec_ref(v_c_u2081_1853_);
lean_dec(v_x_1852_);
lean_dec(v_a_1851_);
v_a_1909_ = lean_ctor_get(v___x_1876_, 0);
v_isSharedCheck_1916_ = !lean_is_exclusive(v___x_1876_);
if (v_isSharedCheck_1916_ == 0)
{
v___x_1911_ = v___x_1876_;
v_isShared_1912_ = v_isSharedCheck_1916_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_a_1909_);
lean_dec(v___x_1876_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1916_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1914_; 
if (v_isShared_1912_ == 0)
{
v___x_1914_ = v___x_1911_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v_a_1909_);
v___x_1914_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
return v___x_1914_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___boxed(lean_object** _args){
lean_object* v_a_1917_ = _args[0];
lean_object* v_x_1918_ = _args[1];
lean_object* v_c_u2081_1919_ = _args[2];
lean_object* v_as_1920_ = _args[3];
lean_object* v_sz_1921_ = _args[4];
lean_object* v_i_1922_ = _args[5];
lean_object* v_b_1923_ = _args[6];
lean_object* v___y_1924_ = _args[7];
lean_object* v___y_1925_ = _args[8];
lean_object* v___y_1926_ = _args[9];
lean_object* v___y_1927_ = _args[10];
lean_object* v___y_1928_ = _args[11];
lean_object* v___y_1929_ = _args[12];
lean_object* v___y_1930_ = _args[13];
lean_object* v___y_1931_ = _args[14];
lean_object* v___y_1932_ = _args[15];
lean_object* v___y_1933_ = _args[16];
lean_object* v___y_1934_ = _args[17];
lean_object* v___y_1935_ = _args[18];
_start:
{
size_t v_sz_boxed_1936_; size_t v_i_boxed_1937_; lean_object* v_res_1938_; 
v_sz_boxed_1936_ = lean_unbox_usize(v_sz_1921_);
lean_dec(v_sz_1921_);
v_i_boxed_1937_ = lean_unbox_usize(v_i_1922_);
lean_dec(v_i_1922_);
v_res_1938_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(v_a_1917_, v_x_1918_, v_c_u2081_1919_, v_as_1920_, v_sz_boxed_1936_, v_i_boxed_1937_, v_b_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_);
lean_dec(v___y_1934_);
lean_dec_ref(v___y_1933_);
lean_dec(v___y_1932_);
lean_dec_ref(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
lean_dec(v___y_1926_);
lean_dec(v___y_1925_);
lean_dec(v___y_1924_);
lean_dec_ref(v_as_1920_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(lean_object* v_a_1939_, lean_object* v_x_1940_, lean_object* v_c_u2081_1941_, lean_object* v_todo_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_){
_start:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; size_t v_sz_1957_; size_t v___x_1958_; lean_object* v___x_1959_; 
v___x_1955_ = lean_box(0);
v___x_1956_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
v_sz_1957_ = lean_array_size(v_todo_1942_);
v___x_1958_ = ((size_t)0ULL);
v___x_1959_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(v_a_1939_, v_x_1940_, v_c_u2081_1941_, v_todo_1942_, v_sz_1957_, v___x_1958_, v___x_1956_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_);
if (lean_ptr_tag(v___x_1959_) == 0)
{
lean_object* v_a_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1972_; 
v_a_1960_ = lean_ctor_get(v___x_1959_, 0);
v_isSharedCheck_1972_ = !lean_is_exclusive(v___x_1959_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1962_ = v___x_1959_;
v_isShared_1963_ = v_isSharedCheck_1972_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_a_1960_);
lean_dec(v___x_1959_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1972_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v_fst_1964_; 
v_fst_1964_ = lean_ctor_get(v_a_1960_, 0);
lean_inc(v_fst_1964_);
lean_dec(v_a_1960_);
if (!lean_is_scalar(v_fst_1964_))
{
lean_object* v_val_1968_; lean_object* v___x_1970_; 
v_val_1968_ = lean_ctor_get(v_fst_1964_, 0);
lean_inc(v_val_1968_);
lean_dec_ref_known(v_fst_1964_, 1);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v_val_1968_);
v___x_1970_ = v___x_1962_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v_val_1968_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
return v___x_1970_;
}
}
else
{
lean_object* v___x_1966_; 
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v___x_1955_);
v___x_1966_ = v___x_1962_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v___x_1955_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
}
else
{
lean_object* v_a_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1980_; 
v_a_1973_ = lean_ctor_get(v___x_1959_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___x_1959_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1975_ = v___x_1959_;
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_a_1973_);
lean_dec(v___x_1959_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1978_; 
if (v_isShared_1976_ == 0)
{
v___x_1978_ = v___x_1975_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_a_1973_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
return v___x_1978_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs___boxed(lean_object* v_a_1981_, lean_object* v_x_1982_, lean_object* v_c_u2081_1983_, lean_object* v_todo_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v_res_1997_; 
v_res_1997_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_1981_, v_x_1982_, v_c_u2081_1983_, v_todo_1984_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
lean_dec(v_a_1995_);
lean_dec_ref(v_a_1994_);
lean_dec(v_a_1993_);
lean_dec_ref(v_a_1992_);
lean_dec(v_a_1991_);
lean_dec_ref(v_a_1990_);
lean_dec(v_a_1989_);
lean_dec_ref(v_a_1988_);
lean_dec(v_a_1987_);
lean_dec(v_a_1986_);
lean_dec(v_a_1985_);
lean_dec_ref(v_todo_1984_);
return v_res_1997_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_1998_, lean_object* v_as_1999_, size_t v_sz_2000_, size_t v_i_2001_, lean_object* v_b_2002_){
_start:
{
uint8_t v___x_2003_; 
v___x_2003_ = lean_usize_dec_lt(v_i_2001_, v_sz_2000_);
if (v___x_2003_ == 0)
{
return v_b_2002_;
}
else
{
lean_object* v_snd_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2037_; 
v_snd_2004_ = lean_ctor_get(v_b_2002_, 1);
v_isSharedCheck_2037_ = !lean_is_exclusive(v_b_2002_);
if (v_isSharedCheck_2037_ == 0)
{
lean_object* v_unused_2038_; 
v_unused_2038_ = lean_ctor_get(v_b_2002_, 0);
lean_dec(v_unused_2038_);
v___x_2006_ = v_b_2002_;
v_isShared_2007_ = v_isSharedCheck_2037_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_snd_2004_);
lean_dec(v_b_2002_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2037_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v_fst_2008_; lean_object* v_snd_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2036_; 
v_fst_2008_ = lean_ctor_get(v_snd_2004_, 0);
v_snd_2009_ = lean_ctor_get(v_snd_2004_, 1);
v_isSharedCheck_2036_ = !lean_is_exclusive(v_snd_2004_);
if (v_isSharedCheck_2036_ == 0)
{
v___x_2011_ = v_snd_2004_;
v_isShared_2012_ = v_isSharedCheck_2036_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_snd_2009_);
lean_inc(v_fst_2008_);
lean_dec(v_snd_2004_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2036_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v_a_2013_; lean_object* v_p_2014_; lean_object* v___x_2015_; lean_object* v_a_2017_; lean_object* v_b_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; 
v_a_2013_ = lean_array_uget_borrowed(v_as_1999_, v_i_2001_);
v_p_2014_ = lean_ctor_get(v_a_2013_, 0);
v___x_2015_ = lean_box(0);
v_b_2024_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2014_, v_x_1998_);
v___x_2025_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2026_ = lean_int_dec_eq(v_b_2024_, v___x_2025_);
if (v___x_2026_ == 0)
{
lean_object* v___x_2028_; 
lean_inc(v_a_2013_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 1, v_a_2013_);
lean_ctor_set(v___x_2006_, 0, v_b_2024_);
v___x_2028_ = v___x_2006_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_b_2024_);
lean_ctor_set(v_reuseFailAlloc_2031_, 1, v_a_2013_);
v___x_2028_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
lean_object* v_todo_2029_; lean_object* v___x_2030_; 
v_todo_2029_ = lean_array_push(v_snd_2009_, v___x_2028_);
v___x_2030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2030_, 0, v_fst_2008_);
lean_ctor_set(v___x_2030_, 1, v_todo_2029_);
v_a_2017_ = v___x_2030_;
goto v___jp_2016_;
}
}
else
{
lean_object* v_cs_x27_2032_; lean_object* v___x_2034_; 
lean_dec(v_b_2024_);
lean_inc(v_a_2013_);
v_cs_x27_2032_ = l_Lean_PersistentArray_push___redArg(v_fst_2008_, v_a_2013_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 1, v_snd_2009_);
lean_ctor_set(v___x_2006_, 0, v_cs_x27_2032_);
v___x_2034_ = v___x_2006_;
goto v_reusejp_2033_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v_cs_x27_2032_);
lean_ctor_set(v_reuseFailAlloc_2035_, 1, v_snd_2009_);
v___x_2034_ = v_reuseFailAlloc_2035_;
goto v_reusejp_2033_;
}
v_reusejp_2033_:
{
v_a_2017_ = v___x_2034_;
goto v___jp_2016_;
}
}
v___jp_2016_:
{
lean_object* v___x_2019_; 
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 1, v_a_2017_);
lean_ctor_set(v___x_2011_, 0, v___x_2015_);
v___x_2019_ = v___x_2011_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v_a_2017_);
v___x_2019_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
size_t v___x_2020_; size_t v___x_2021_; 
v___x_2020_ = ((size_t)1ULL);
v___x_2021_ = lean_usize_add(v_i_2001_, v___x_2020_);
v_i_2001_ = v___x_2021_;
v_b_2002_ = v___x_2019_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_x_2039_, lean_object* v_as_2040_, lean_object* v_sz_2041_, lean_object* v_i_2042_, lean_object* v_b_2043_){
_start:
{
size_t v_sz_boxed_2044_; size_t v_i_boxed_2045_; lean_object* v_res_2046_; 
v_sz_boxed_2044_ = lean_unbox_usize(v_sz_2041_);
lean_dec(v_sz_2041_);
v_i_boxed_2045_ = lean_unbox_usize(v_i_2042_);
lean_dec(v_i_2042_);
v_res_2046_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(v_x_2039_, v_as_2040_, v_sz_boxed_2044_, v_i_boxed_2045_, v_b_2043_);
lean_dec_ref(v_as_2040_);
lean_dec(v_x_2039_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(lean_object* v_x_2047_, lean_object* v_as_2048_, size_t v_sz_2049_, size_t v_i_2050_, lean_object* v_b_2051_){
_start:
{
uint8_t v___x_2052_; 
v___x_2052_ = lean_usize_dec_lt(v_i_2050_, v_sz_2049_);
if (v___x_2052_ == 0)
{
return v_b_2051_;
}
else
{
lean_object* v_snd_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2086_; 
v_snd_2053_ = lean_ctor_get(v_b_2051_, 1);
v_isSharedCheck_2086_ = !lean_is_exclusive(v_b_2051_);
if (v_isSharedCheck_2086_ == 0)
{
lean_object* v_unused_2087_; 
v_unused_2087_ = lean_ctor_get(v_b_2051_, 0);
lean_dec(v_unused_2087_);
v___x_2055_ = v_b_2051_;
v_isShared_2056_ = v_isSharedCheck_2086_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_snd_2053_);
lean_dec(v_b_2051_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2086_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v_fst_2057_; lean_object* v_snd_2058_; lean_object* v___x_2060_; uint8_t v_isShared_2061_; uint8_t v_isSharedCheck_2085_; 
v_fst_2057_ = lean_ctor_get(v_snd_2053_, 0);
v_snd_2058_ = lean_ctor_get(v_snd_2053_, 1);
v_isSharedCheck_2085_ = !lean_is_exclusive(v_snd_2053_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2060_ = v_snd_2053_;
v_isShared_2061_ = v_isSharedCheck_2085_;
goto v_resetjp_2059_;
}
else
{
lean_inc(v_snd_2058_);
lean_inc(v_fst_2057_);
lean_dec(v_snd_2053_);
v___x_2060_ = lean_box(0);
v_isShared_2061_ = v_isSharedCheck_2085_;
goto v_resetjp_2059_;
}
v_resetjp_2059_:
{
lean_object* v_a_2062_; lean_object* v_p_2063_; lean_object* v___x_2064_; lean_object* v_a_2066_; lean_object* v_b_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; 
v_a_2062_ = lean_array_uget_borrowed(v_as_2048_, v_i_2050_);
v_p_2063_ = lean_ctor_get(v_a_2062_, 0);
v___x_2064_ = lean_box(0);
v_b_2073_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2063_, v_x_2047_);
v___x_2074_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2075_ = lean_int_dec_eq(v_b_2073_, v___x_2074_);
if (v___x_2075_ == 0)
{
lean_object* v___x_2077_; 
lean_inc(v_a_2062_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 1, v_a_2062_);
lean_ctor_set(v___x_2055_, 0, v_b_2073_);
v___x_2077_ = v___x_2055_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v_b_2073_);
lean_ctor_set(v_reuseFailAlloc_2080_, 1, v_a_2062_);
v___x_2077_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
lean_object* v_todo_2078_; lean_object* v___x_2079_; 
v_todo_2078_ = lean_array_push(v_snd_2058_, v___x_2077_);
v___x_2079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2079_, 0, v_fst_2057_);
lean_ctor_set(v___x_2079_, 1, v_todo_2078_);
v_a_2066_ = v___x_2079_;
goto v___jp_2065_;
}
}
else
{
lean_object* v_cs_x27_2081_; lean_object* v___x_2083_; 
lean_dec(v_b_2073_);
lean_inc(v_a_2062_);
v_cs_x27_2081_ = l_Lean_PersistentArray_push___redArg(v_fst_2057_, v_a_2062_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 1, v_snd_2058_);
lean_ctor_set(v___x_2055_, 0, v_cs_x27_2081_);
v___x_2083_ = v___x_2055_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_cs_x27_2081_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v_snd_2058_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
v_a_2066_ = v___x_2083_;
goto v___jp_2065_;
}
}
v___jp_2065_:
{
lean_object* v___x_2068_; 
if (v_isShared_2061_ == 0)
{
lean_ctor_set(v___x_2060_, 1, v_a_2066_);
lean_ctor_set(v___x_2060_, 0, v___x_2064_);
v___x_2068_ = v___x_2060_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v___x_2064_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v_a_2066_);
v___x_2068_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
size_t v___x_2069_; size_t v___x_2070_; lean_object* v___x_2071_; 
v___x_2069_ = ((size_t)1ULL);
v___x_2070_ = lean_usize_add(v_i_2050_, v___x_2069_);
v___x_2071_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(v_x_2047_, v_as_2048_, v_sz_2049_, v___x_2070_, v___x_2068_);
return v___x_2071_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2___boxed(lean_object* v_x_2088_, lean_object* v_as_2089_, lean_object* v_sz_2090_, lean_object* v_i_2091_, lean_object* v_b_2092_){
_start:
{
size_t v_sz_boxed_2093_; size_t v_i_boxed_2094_; lean_object* v_res_2095_; 
v_sz_boxed_2093_ = lean_unbox_usize(v_sz_2090_);
lean_dec(v_sz_2090_);
v_i_boxed_2094_ = lean_unbox_usize(v_i_2091_);
lean_dec(v_i_2091_);
v_res_2095_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(v_x_2088_, v_as_2089_, v_sz_boxed_2093_, v_i_boxed_2094_, v_b_2092_);
lean_dec_ref(v_as_2089_);
lean_dec(v_x_2088_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_x_2096_, lean_object* v_as_2097_, size_t v_sz_2098_, size_t v_i_2099_, lean_object* v_b_2100_){
_start:
{
uint8_t v___x_2101_; 
v___x_2101_ = lean_usize_dec_lt(v_i_2099_, v_sz_2098_);
if (v___x_2101_ == 0)
{
return v_b_2100_;
}
else
{
lean_object* v_snd_2102_; lean_object* v___x_2104_; uint8_t v_isShared_2105_; uint8_t v_isSharedCheck_2135_; 
v_snd_2102_ = lean_ctor_get(v_b_2100_, 1);
v_isSharedCheck_2135_ = !lean_is_exclusive(v_b_2100_);
if (v_isSharedCheck_2135_ == 0)
{
lean_object* v_unused_2136_; 
v_unused_2136_ = lean_ctor_get(v_b_2100_, 0);
lean_dec(v_unused_2136_);
v___x_2104_ = v_b_2100_;
v_isShared_2105_ = v_isSharedCheck_2135_;
goto v_resetjp_2103_;
}
else
{
lean_inc(v_snd_2102_);
lean_dec(v_b_2100_);
v___x_2104_ = lean_box(0);
v_isShared_2105_ = v_isSharedCheck_2135_;
goto v_resetjp_2103_;
}
v_resetjp_2103_:
{
lean_object* v_fst_2106_; lean_object* v_snd_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2134_; 
v_fst_2106_ = lean_ctor_get(v_snd_2102_, 0);
v_snd_2107_ = lean_ctor_get(v_snd_2102_, 1);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_snd_2102_);
if (v_isSharedCheck_2134_ == 0)
{
v___x_2109_ = v_snd_2102_;
v_isShared_2110_ = v_isSharedCheck_2134_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_snd_2107_);
lean_inc(v_fst_2106_);
lean_dec(v_snd_2102_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2134_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v_a_2111_; lean_object* v_p_2112_; lean_object* v___x_2113_; lean_object* v_a_2115_; lean_object* v_b_2122_; lean_object* v___x_2123_; uint8_t v___x_2124_; 
v_a_2111_ = lean_array_uget_borrowed(v_as_2097_, v_i_2099_);
v_p_2112_ = lean_ctor_get(v_a_2111_, 0);
v___x_2113_ = lean_box(0);
v_b_2122_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2112_, v_x_2096_);
v___x_2123_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2124_ = lean_int_dec_eq(v_b_2122_, v___x_2123_);
if (v___x_2124_ == 0)
{
lean_object* v___x_2126_; 
lean_inc(v_a_2111_);
if (v_isShared_2105_ == 0)
{
lean_ctor_set(v___x_2104_, 1, v_a_2111_);
lean_ctor_set(v___x_2104_, 0, v_b_2122_);
v___x_2126_ = v___x_2104_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_b_2122_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v_a_2111_);
v___x_2126_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
lean_object* v_todo_2127_; lean_object* v___x_2128_; 
v_todo_2127_ = lean_array_push(v_snd_2107_, v___x_2126_);
v___x_2128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2128_, 0, v_fst_2106_);
lean_ctor_set(v___x_2128_, 1, v_todo_2127_);
v_a_2115_ = v___x_2128_;
goto v___jp_2114_;
}
}
else
{
lean_object* v_cs_x27_2130_; lean_object* v___x_2132_; 
lean_dec(v_b_2122_);
lean_inc(v_a_2111_);
v_cs_x27_2130_ = l_Lean_PersistentArray_push___redArg(v_fst_2106_, v_a_2111_);
if (v_isShared_2105_ == 0)
{
lean_ctor_set(v___x_2104_, 1, v_snd_2107_);
lean_ctor_set(v___x_2104_, 0, v_cs_x27_2130_);
v___x_2132_ = v___x_2104_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_cs_x27_2130_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v_snd_2107_);
v___x_2132_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
v_a_2115_ = v___x_2132_;
goto v___jp_2114_;
}
}
v___jp_2114_:
{
lean_object* v___x_2117_; 
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 1, v_a_2115_);
lean_ctor_set(v___x_2109_, 0, v___x_2113_);
v___x_2117_ = v___x_2109_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2113_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_a_2115_);
v___x_2117_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
size_t v___x_2118_; size_t v___x_2119_; 
v___x_2118_ = ((size_t)1ULL);
v___x_2119_ = lean_usize_add(v_i_2099_, v___x_2118_);
v_i_2099_ = v___x_2119_;
v_b_2100_ = v___x_2117_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_x_2137_, lean_object* v_as_2138_, lean_object* v_sz_2139_, lean_object* v_i_2140_, lean_object* v_b_2141_){
_start:
{
size_t v_sz_boxed_2142_; size_t v_i_boxed_2143_; lean_object* v_res_2144_; 
v_sz_boxed_2142_ = lean_unbox_usize(v_sz_2139_);
lean_dec(v_sz_2139_);
v_i_boxed_2143_ = lean_unbox_usize(v_i_2140_);
lean_dec(v_i_2140_);
v_res_2144_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_2137_, v_as_2138_, v_sz_boxed_2142_, v_i_boxed_2143_, v_b_2141_);
lean_dec_ref(v_as_2138_);
lean_dec(v_x_2137_);
return v_res_2144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_2145_, lean_object* v_as_2146_, size_t v_sz_2147_, size_t v_i_2148_, lean_object* v_b_2149_){
_start:
{
uint8_t v___x_2150_; 
v___x_2150_ = lean_usize_dec_lt(v_i_2148_, v_sz_2147_);
if (v___x_2150_ == 0)
{
return v_b_2149_;
}
else
{
lean_object* v_snd_2151_; lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2184_; 
v_snd_2151_ = lean_ctor_get(v_b_2149_, 1);
v_isSharedCheck_2184_ = !lean_is_exclusive(v_b_2149_);
if (v_isSharedCheck_2184_ == 0)
{
lean_object* v_unused_2185_; 
v_unused_2185_ = lean_ctor_get(v_b_2149_, 0);
lean_dec(v_unused_2185_);
v___x_2153_ = v_b_2149_;
v_isShared_2154_ = v_isSharedCheck_2184_;
goto v_resetjp_2152_;
}
else
{
lean_inc(v_snd_2151_);
lean_dec(v_b_2149_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2184_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
lean_object* v_fst_2155_; lean_object* v_snd_2156_; lean_object* v___x_2158_; uint8_t v_isShared_2159_; uint8_t v_isSharedCheck_2183_; 
v_fst_2155_ = lean_ctor_get(v_snd_2151_, 0);
v_snd_2156_ = lean_ctor_get(v_snd_2151_, 1);
v_isSharedCheck_2183_ = !lean_is_exclusive(v_snd_2151_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2158_ = v_snd_2151_;
v_isShared_2159_ = v_isSharedCheck_2183_;
goto v_resetjp_2157_;
}
else
{
lean_inc(v_snd_2156_);
lean_inc(v_fst_2155_);
lean_dec(v_snd_2151_);
v___x_2158_ = lean_box(0);
v_isShared_2159_ = v_isSharedCheck_2183_;
goto v_resetjp_2157_;
}
v_resetjp_2157_:
{
lean_object* v_a_2160_; lean_object* v_p_2161_; lean_object* v___x_2162_; lean_object* v_a_2164_; lean_object* v_b_2171_; lean_object* v___x_2172_; uint8_t v___x_2173_; 
v_a_2160_ = lean_array_uget_borrowed(v_as_2146_, v_i_2148_);
v_p_2161_ = lean_ctor_get(v_a_2160_, 0);
v___x_2162_ = lean_box(0);
v_b_2171_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2161_, v_x_2145_);
v___x_2172_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2173_ = lean_int_dec_eq(v_b_2171_, v___x_2172_);
if (v___x_2173_ == 0)
{
lean_object* v___x_2175_; 
lean_inc(v_a_2160_);
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 1, v_a_2160_);
lean_ctor_set(v___x_2153_, 0, v_b_2171_);
v___x_2175_ = v___x_2153_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_b_2171_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_a_2160_);
v___x_2175_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
lean_object* v_todo_2176_; lean_object* v___x_2177_; 
v_todo_2176_ = lean_array_push(v_snd_2156_, v___x_2175_);
v___x_2177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2177_, 0, v_fst_2155_);
lean_ctor_set(v___x_2177_, 1, v_todo_2176_);
v_a_2164_ = v___x_2177_;
goto v___jp_2163_;
}
}
else
{
lean_object* v_cs_x27_2179_; lean_object* v___x_2181_; 
lean_dec(v_b_2171_);
lean_inc(v_a_2160_);
v_cs_x27_2179_ = l_Lean_PersistentArray_push___redArg(v_fst_2155_, v_a_2160_);
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 1, v_snd_2156_);
lean_ctor_set(v___x_2153_, 0, v_cs_x27_2179_);
v___x_2181_ = v___x_2153_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v_cs_x27_2179_);
lean_ctor_set(v_reuseFailAlloc_2182_, 1, v_snd_2156_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
v_a_2164_ = v___x_2181_;
goto v___jp_2163_;
}
}
v___jp_2163_:
{
lean_object* v___x_2166_; 
if (v_isShared_2159_ == 0)
{
lean_ctor_set(v___x_2158_, 1, v_a_2164_);
lean_ctor_set(v___x_2158_, 0, v___x_2162_);
v___x_2166_ = v___x_2158_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v___x_2162_);
lean_ctor_set(v_reuseFailAlloc_2170_, 1, v_a_2164_);
v___x_2166_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
size_t v___x_2167_; size_t v___x_2168_; lean_object* v___x_2169_; 
v___x_2167_ = ((size_t)1ULL);
v___x_2168_ = lean_usize_add(v_i_2148_, v___x_2167_);
v___x_2169_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_2145_, v_as_2146_, v_sz_2147_, v___x_2168_, v___x_2166_);
return v___x_2169_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_2186_, lean_object* v_as_2187_, lean_object* v_sz_2188_, lean_object* v_i_2189_, lean_object* v_b_2190_){
_start:
{
size_t v_sz_boxed_2191_; size_t v_i_boxed_2192_; lean_object* v_res_2193_; 
v_sz_boxed_2191_ = lean_unbox_usize(v_sz_2188_);
lean_dec(v_sz_2188_);
v_i_boxed_2192_ = lean_unbox_usize(v_i_2189_);
lean_dec(v_i_2189_);
v_res_2193_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(v_x_2186_, v_as_2187_, v_sz_boxed_2191_, v_i_boxed_2192_, v_b_2190_);
lean_dec_ref(v_as_2187_);
lean_dec(v_x_2186_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(lean_object* v_init_2194_, lean_object* v_x_2195_, lean_object* v_n_2196_, lean_object* v_b_2197_){
_start:
{
if (lean_ptr_tag(v_n_2196_) == 0)
{
lean_object* v_cs_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; size_t v_sz_2201_; size_t v___x_2202_; lean_object* v___x_2203_; lean_object* v_fst_2204_; 
v_cs_2198_ = lean_ctor_get(v_n_2196_, 0);
v___x_2199_ = lean_box(0);
v___x_2200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2199_);
lean_ctor_set(v___x_2200_, 1, v_b_2197_);
v_sz_2201_ = lean_array_size(v_cs_2198_);
v___x_2202_ = ((size_t)0ULL);
v___x_2203_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(v_init_2194_, v_x_2195_, v_cs_2198_, v_sz_2201_, v___x_2202_, v___x_2200_);
v_fst_2204_ = lean_ctor_get(v___x_2203_, 0);
if (!lean_is_scalar(v_fst_2204_))
{
lean_object* v_val_2207_; 
lean_inc_ref(v_fst_2204_);
lean_dec_ref(v___x_2203_);
v_val_2207_ = lean_ctor_get(v_fst_2204_, 0);
lean_inc(v_val_2207_);
lean_dec_ref_known(v_fst_2204_, 1);
return v_val_2207_;
}
else
{
lean_object* v_snd_2205_; lean_object* v___x_2206_; 
v_snd_2205_ = lean_ctor_get(v___x_2203_, 1);
lean_inc(v_snd_2205_);
lean_dec_ref(v___x_2203_);
v___x_2206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2206_, 0, v_snd_2205_);
return v___x_2206_;
}
}
else
{
lean_object* v_vs_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; size_t v_sz_2211_; size_t v___x_2212_; lean_object* v___x_2213_; lean_object* v_fst_2214_; 
v_vs_2208_ = lean_ctor_get(v_n_2196_, 0);
v___x_2209_ = lean_box(0);
v___x_2210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2210_, 0, v___x_2209_);
lean_ctor_set(v___x_2210_, 1, v_b_2197_);
v_sz_2211_ = lean_array_size(v_vs_2208_);
v___x_2212_ = ((size_t)0ULL);
v___x_2213_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(v_x_2195_, v_vs_2208_, v_sz_2211_, v___x_2212_, v___x_2210_);
v_fst_2214_ = lean_ctor_get(v___x_2213_, 0);
if (!lean_is_scalar(v_fst_2214_))
{
lean_object* v_val_2217_; 
lean_inc_ref(v_fst_2214_);
lean_dec_ref(v___x_2213_);
v_val_2217_ = lean_ctor_get(v_fst_2214_, 0);
lean_inc(v_val_2217_);
lean_dec_ref_known(v_fst_2214_, 1);
return v_val_2217_;
}
else
{
lean_object* v_snd_2215_; lean_object* v___x_2216_; 
v_snd_2215_ = lean_ctor_get(v___x_2213_, 1);
lean_inc(v_snd_2215_);
lean_dec_ref(v___x_2213_);
v___x_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2216_, 0, v_snd_2215_);
return v___x_2216_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(lean_object* v_init_2218_, lean_object* v_x_2219_, lean_object* v_as_2220_, size_t v_sz_2221_, size_t v_i_2222_, lean_object* v_b_2223_){
_start:
{
uint8_t v___x_2224_; 
v___x_2224_ = lean_usize_dec_lt(v_i_2222_, v_sz_2221_);
if (v___x_2224_ == 0)
{
return v_b_2223_;
}
else
{
lean_object* v_snd_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2243_; 
v_snd_2225_ = lean_ctor_get(v_b_2223_, 1);
v_isSharedCheck_2243_ = !lean_is_exclusive(v_b_2223_);
if (v_isSharedCheck_2243_ == 0)
{
lean_object* v_unused_2244_; 
v_unused_2244_ = lean_ctor_get(v_b_2223_, 0);
lean_dec(v_unused_2244_);
v___x_2227_ = v_b_2223_;
v_isShared_2228_ = v_isSharedCheck_2243_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_snd_2225_);
lean_dec(v_b_2223_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2243_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v_a_2229_; lean_object* v___x_2230_; 
v_a_2229_ = lean_array_uget_borrowed(v_as_2220_, v_i_2222_);
lean_inc(v_snd_2225_);
v___x_2230_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_2218_, v_x_2219_, v_a_2229_, v_snd_2225_);
if (lean_ptr_tag(v___x_2230_) == 0)
{
lean_object* v___x_2231_; lean_object* v___x_2233_; 
v___x_2231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2230_);
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 0, v___x_2231_);
v___x_2233_ = v___x_2227_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2234_; 
v_reuseFailAlloc_2234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2234_, 0, v___x_2231_);
lean_ctor_set(v_reuseFailAlloc_2234_, 1, v_snd_2225_);
v___x_2233_ = v_reuseFailAlloc_2234_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
return v___x_2233_;
}
}
else
{
lean_object* v_a_2235_; lean_object* v___x_2236_; lean_object* v___x_2238_; 
lean_dec(v_snd_2225_);
v_a_2235_ = lean_ctor_get(v___x_2230_, 0);
lean_inc(v_a_2235_);
lean_dec_ref_known(v___x_2230_, 1);
v___x_2236_ = lean_box(0);
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 1, v_a_2235_);
lean_ctor_set(v___x_2227_, 0, v___x_2236_);
v___x_2238_ = v___x_2227_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v___x_2236_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v_a_2235_);
v___x_2238_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
size_t v___x_2239_; size_t v___x_2240_; 
v___x_2239_ = ((size_t)1ULL);
v___x_2240_ = lean_usize_add(v_i_2222_, v___x_2239_);
v_i_2222_ = v___x_2240_;
v_b_2223_ = v___x_2238_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_init_2245_, lean_object* v_x_2246_, lean_object* v_as_2247_, lean_object* v_sz_2248_, lean_object* v_i_2249_, lean_object* v_b_2250_){
_start:
{
size_t v_sz_boxed_2251_; size_t v_i_boxed_2252_; lean_object* v_res_2253_; 
v_sz_boxed_2251_ = lean_unbox_usize(v_sz_2248_);
lean_dec(v_sz_2248_);
v_i_boxed_2252_ = lean_unbox_usize(v_i_2249_);
lean_dec(v_i_2249_);
v_res_2253_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(v_init_2245_, v_x_2246_, v_as_2247_, v_sz_boxed_2251_, v_i_boxed_2252_, v_b_2250_);
lean_dec_ref(v_as_2247_);
lean_dec(v_x_2246_);
lean_dec_ref(v_init_2245_);
return v_res_2253_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1___boxed(lean_object* v_init_2254_, lean_object* v_x_2255_, lean_object* v_n_2256_, lean_object* v_b_2257_){
_start:
{
lean_object* v_res_2258_; 
v_res_2258_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_2254_, v_x_2255_, v_n_2256_, v_b_2257_);
lean_dec_ref(v_n_2256_);
lean_dec(v_x_2255_);
lean_dec_ref(v_init_2254_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(lean_object* v_x_2259_, lean_object* v_t_2260_, lean_object* v_init_2261_){
_start:
{
lean_object* v_root_2262_; lean_object* v_tail_2263_; lean_object* v___x_2264_; 
v_root_2262_ = lean_ctor_get(v_t_2260_, 0);
v_tail_2263_ = lean_ctor_get(v_t_2260_, 1);
lean_inc_ref(v_init_2261_);
v___x_2264_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_2261_, v_x_2259_, v_root_2262_, v_init_2261_);
lean_dec_ref(v_init_2261_);
if (lean_ptr_tag(v___x_2264_) == 0)
{
lean_object* v_a_2265_; 
v_a_2265_ = lean_ctor_get(v___x_2264_, 0);
lean_inc(v_a_2265_);
lean_dec_ref_known(v___x_2264_, 1);
return v_a_2265_;
}
else
{
lean_object* v_a_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; size_t v_sz_2269_; size_t v___x_2270_; lean_object* v___x_2271_; lean_object* v_fst_2272_; 
v_a_2266_ = lean_ctor_get(v___x_2264_, 0);
lean_inc(v_a_2266_);
lean_dec_ref_known(v___x_2264_, 1);
v___x_2267_ = lean_box(0);
v___x_2268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
lean_ctor_set(v___x_2268_, 1, v_a_2266_);
v_sz_2269_ = lean_array_size(v_tail_2263_);
v___x_2270_ = ((size_t)0ULL);
v___x_2271_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(v_x_2259_, v_tail_2263_, v_sz_2269_, v___x_2270_, v___x_2268_);
v_fst_2272_ = lean_ctor_get(v___x_2271_, 0);
if (!lean_is_scalar(v_fst_2272_))
{
lean_object* v_val_2274_; 
lean_inc_ref(v_fst_2272_);
lean_dec_ref(v___x_2271_);
v_val_2274_ = lean_ctor_get(v_fst_2272_, 0);
lean_inc(v_val_2274_);
lean_dec_ref_known(v_fst_2272_, 1);
return v_val_2274_;
}
else
{
lean_object* v_snd_2273_; 
v_snd_2273_ = lean_ctor_get(v___x_2271_, 1);
lean_inc(v_snd_2273_);
lean_dec_ref(v___x_2271_);
return v_snd_2273_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0___boxed(lean_object* v_x_2275_, lean_object* v_t_2276_, lean_object* v_init_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(v_x_2275_, v_t_2276_, v_init_2277_);
lean_dec_ref(v_t_2276_);
lean_dec(v_x_2275_);
return v_res_2278_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2279_ = lean_unsigned_to_nat(32u);
v___x_2280_ = lean_mk_empty_array_with_capacity(v___x_2279_);
v___x_2281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2280_);
return v___x_2281_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1(void){
_start:
{
size_t v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v_cs_x27_2287_; 
v___x_2282_ = ((size_t)5ULL);
v___x_2283_ = lean_unsigned_to_nat(0u);
v___x_2284_ = lean_unsigned_to_nat(32u);
v___x_2285_ = lean_mk_empty_array_with_capacity(v___x_2284_);
v___x_2286_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0);
v_cs_x27_2287_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_cs_x27_2287_, 0, v___x_2286_);
lean_ctor_set(v_cs_x27_2287_, 1, v___x_2285_);
lean_ctor_set(v_cs_x27_2287_, 2, v___x_2283_);
lean_ctor_set(v_cs_x27_2287_, 3, v___x_2283_);
lean_ctor_set_usize(v_cs_x27_2287_, 4, v___x_2282_);
return v_cs_x27_2287_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3(void){
_start:
{
lean_object* v_todo_2290_; lean_object* v_cs_x27_2291_; lean_object* v___x_2292_; 
v_todo_2290_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__2));
v_cs_x27_2291_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1);
v___x_2292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2292_, 0, v_cs_x27_2291_);
lean_ctor_set(v___x_2292_, 1, v_todo_2290_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(lean_object* v_x_2293_, lean_object* v_cs_2294_){
_start:
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v_fst_2297_; lean_object* v_snd_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2305_; 
v___x_2295_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3);
v___x_2296_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(v_x_2293_, v_cs_2294_, v___x_2295_);
v_fst_2297_ = lean_ctor_get(v___x_2296_, 0);
v_snd_2298_ = lean_ctor_get(v___x_2296_, 1);
v_isSharedCheck_2305_ = !lean_is_exclusive(v___x_2296_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2300_ = v___x_2296_;
v_isShared_2301_ = v_isSharedCheck_2305_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_snd_2298_);
lean_inc(v_fst_2297_);
lean_dec(v___x_2296_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2305_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2303_; 
if (v_isShared_2301_ == 0)
{
v___x_2303_ = v___x_2300_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_fst_2297_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v_snd_2298_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
return v___x_2303_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___boxed(lean_object* v_x_2306_, lean_object* v_cs_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2306_, v_cs_2307_);
lean_dec_ref(v_cs_2307_);
lean_dec(v_x_2306_);
return v_res_2308_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs(lean_object* v_x_2309_, lean_object* v_cs_2310_){
_start:
{
lean_object* v___x_2311_; 
v___x_2311_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2309_, v_cs_2310_);
return v___x_2311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs___boxed(lean_object* v_x_2312_, lean_object* v_cs_2313_){
_start:
{
lean_object* v_res_2314_; 
v_res_2314_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs(v_x_2312_, v_cs_2313_);
lean_dec_ref(v_cs_2313_);
lean_dec(v_x_2312_);
return v_res_2314_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0(lean_object* v_a_2315_, lean_object* v_y_2316_, lean_object* v_fst_2317_, lean_object* v_s_2318_){
_start:
{
lean_object* v_structs_2319_; lean_object* v_typeIdOf_2320_; lean_object* v_exprToStructId_2321_; lean_object* v_exprToStructIdEntries_2322_; lean_object* v_forbiddenNatModules_2323_; lean_object* v_natStructs_2324_; lean_object* v_natTypeIdOf_2325_; lean_object* v_exprToNatStructId_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v_structs_2319_ = lean_ctor_get(v_s_2318_, 0);
v_typeIdOf_2320_ = lean_ctor_get(v_s_2318_, 1);
v_exprToStructId_2321_ = lean_ctor_get(v_s_2318_, 2);
v_exprToStructIdEntries_2322_ = lean_ctor_get(v_s_2318_, 3);
v_forbiddenNatModules_2323_ = lean_ctor_get(v_s_2318_, 4);
v_natStructs_2324_ = lean_ctor_get(v_s_2318_, 5);
v_natTypeIdOf_2325_ = lean_ctor_get(v_s_2318_, 6);
v_exprToNatStructId_2326_ = lean_ctor_get(v_s_2318_, 7);
v___x_2327_ = lean_array_get_size(v_structs_2319_);
v___x_2328_ = lean_nat_dec_lt(v_a_2315_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_dec_ref(v_fst_2317_);
return v_s_2318_;
}
else
{
lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2390_; 
lean_inc_ref(v_exprToNatStructId_2326_);
lean_inc_ref(v_natTypeIdOf_2325_);
lean_inc_ref(v_natStructs_2324_);
lean_inc_ref(v_forbiddenNatModules_2323_);
lean_inc_ref(v_exprToStructIdEntries_2322_);
lean_inc_ref(v_exprToStructId_2321_);
lean_inc_ref(v_typeIdOf_2320_);
lean_inc_ref(v_structs_2319_);
v_isSharedCheck_2390_ = !lean_is_exclusive(v_s_2318_);
if (v_isSharedCheck_2390_ == 0)
{
lean_object* v_unused_2391_; lean_object* v_unused_2392_; lean_object* v_unused_2393_; lean_object* v_unused_2394_; lean_object* v_unused_2395_; lean_object* v_unused_2396_; lean_object* v_unused_2397_; lean_object* v_unused_2398_; 
v_unused_2391_ = lean_ctor_get(v_s_2318_, 7);
lean_dec(v_unused_2391_);
v_unused_2392_ = lean_ctor_get(v_s_2318_, 6);
lean_dec(v_unused_2392_);
v_unused_2393_ = lean_ctor_get(v_s_2318_, 5);
lean_dec(v_unused_2393_);
v_unused_2394_ = lean_ctor_get(v_s_2318_, 4);
lean_dec(v_unused_2394_);
v_unused_2395_ = lean_ctor_get(v_s_2318_, 3);
lean_dec(v_unused_2395_);
v_unused_2396_ = lean_ctor_get(v_s_2318_, 2);
lean_dec(v_unused_2396_);
v_unused_2397_ = lean_ctor_get(v_s_2318_, 1);
lean_dec(v_unused_2397_);
v_unused_2398_ = lean_ctor_get(v_s_2318_, 0);
lean_dec(v_unused_2398_);
v___x_2330_ = v_s_2318_;
v_isShared_2331_ = v_isSharedCheck_2390_;
goto v_resetjp_2329_;
}
else
{
lean_dec(v_s_2318_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2390_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v_v_2332_; lean_object* v_id_2333_; lean_object* v_ringId_x3f_2334_; lean_object* v_type_2335_; lean_object* v_u_2336_; lean_object* v_intModuleInst_2337_; lean_object* v_leInst_x3f_2338_; lean_object* v_ltInst_x3f_2339_; lean_object* v_lawfulOrderLTInst_x3f_2340_; lean_object* v_isPreorderInst_x3f_2341_; lean_object* v_orderedAddInst_x3f_2342_; lean_object* v_isLinearInst_x3f_2343_; lean_object* v_noNatDivInst_x3f_2344_; lean_object* v_ringInst_x3f_2345_; lean_object* v_commRingInst_x3f_2346_; lean_object* v_orderedRingInst_x3f_2347_; lean_object* v_fieldInst_x3f_2348_; lean_object* v_charInst_x3f_2349_; lean_object* v_zero_2350_; lean_object* v_ofNatZero_2351_; lean_object* v_one_x3f_2352_; lean_object* v_leFn_x3f_2353_; lean_object* v_ltFn_x3f_2354_; lean_object* v_addFn_2355_; lean_object* v_zsmulFn_2356_; lean_object* v_nsmulFn_2357_; lean_object* v_zsmulFn_x3f_2358_; lean_object* v_nsmulFn_x3f_2359_; lean_object* v_homomulFn_x3f_2360_; lean_object* v_subFn_2361_; lean_object* v_negFn_2362_; lean_object* v_vars_2363_; lean_object* v_varMap_2364_; lean_object* v_lowers_2365_; lean_object* v_uppers_2366_; lean_object* v_diseqs_2367_; lean_object* v_assignment_2368_; uint8_t v_caseSplits_2369_; lean_object* v_conflict_x3f_2370_; lean_object* v_diseqSplits_2371_; lean_object* v_elimEqs_2372_; lean_object* v_elimStack_2373_; lean_object* v_occurs_2374_; lean_object* v_ignored_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2389_; 
v_v_2332_ = lean_array_fget(v_structs_2319_, v_a_2315_);
v_id_2333_ = lean_ctor_get(v_v_2332_, 0);
v_ringId_x3f_2334_ = lean_ctor_get(v_v_2332_, 1);
v_type_2335_ = lean_ctor_get(v_v_2332_, 2);
v_u_2336_ = lean_ctor_get(v_v_2332_, 3);
v_intModuleInst_2337_ = lean_ctor_get(v_v_2332_, 4);
v_leInst_x3f_2338_ = lean_ctor_get(v_v_2332_, 5);
v_ltInst_x3f_2339_ = lean_ctor_get(v_v_2332_, 6);
v_lawfulOrderLTInst_x3f_2340_ = lean_ctor_get(v_v_2332_, 7);
v_isPreorderInst_x3f_2341_ = lean_ctor_get(v_v_2332_, 8);
v_orderedAddInst_x3f_2342_ = lean_ctor_get(v_v_2332_, 9);
v_isLinearInst_x3f_2343_ = lean_ctor_get(v_v_2332_, 10);
v_noNatDivInst_x3f_2344_ = lean_ctor_get(v_v_2332_, 11);
v_ringInst_x3f_2345_ = lean_ctor_get(v_v_2332_, 12);
v_commRingInst_x3f_2346_ = lean_ctor_get(v_v_2332_, 13);
v_orderedRingInst_x3f_2347_ = lean_ctor_get(v_v_2332_, 14);
v_fieldInst_x3f_2348_ = lean_ctor_get(v_v_2332_, 15);
v_charInst_x3f_2349_ = lean_ctor_get(v_v_2332_, 16);
v_zero_2350_ = lean_ctor_get(v_v_2332_, 17);
v_ofNatZero_2351_ = lean_ctor_get(v_v_2332_, 18);
v_one_x3f_2352_ = lean_ctor_get(v_v_2332_, 19);
v_leFn_x3f_2353_ = lean_ctor_get(v_v_2332_, 20);
v_ltFn_x3f_2354_ = lean_ctor_get(v_v_2332_, 21);
v_addFn_2355_ = lean_ctor_get(v_v_2332_, 22);
v_zsmulFn_2356_ = lean_ctor_get(v_v_2332_, 23);
v_nsmulFn_2357_ = lean_ctor_get(v_v_2332_, 24);
v_zsmulFn_x3f_2358_ = lean_ctor_get(v_v_2332_, 25);
v_nsmulFn_x3f_2359_ = lean_ctor_get(v_v_2332_, 26);
v_homomulFn_x3f_2360_ = lean_ctor_get(v_v_2332_, 27);
v_subFn_2361_ = lean_ctor_get(v_v_2332_, 28);
v_negFn_2362_ = lean_ctor_get(v_v_2332_, 29);
v_vars_2363_ = lean_ctor_get(v_v_2332_, 30);
v_varMap_2364_ = lean_ctor_get(v_v_2332_, 31);
v_lowers_2365_ = lean_ctor_get(v_v_2332_, 32);
v_uppers_2366_ = lean_ctor_get(v_v_2332_, 33);
v_diseqs_2367_ = lean_ctor_get(v_v_2332_, 34);
v_assignment_2368_ = lean_ctor_get(v_v_2332_, 35);
v_caseSplits_2369_ = lean_ctor_get_uint8(v_v_2332_, sizeof(void*)*42);
v_conflict_x3f_2370_ = lean_ctor_get(v_v_2332_, 36);
v_diseqSplits_2371_ = lean_ctor_get(v_v_2332_, 37);
v_elimEqs_2372_ = lean_ctor_get(v_v_2332_, 38);
v_elimStack_2373_ = lean_ctor_get(v_v_2332_, 39);
v_occurs_2374_ = lean_ctor_get(v_v_2332_, 40);
v_ignored_2375_ = lean_ctor_get(v_v_2332_, 41);
v_isSharedCheck_2389_ = !lean_is_exclusive(v_v_2332_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2377_ = v_v_2332_;
v_isShared_2378_ = v_isSharedCheck_2389_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_ignored_2375_);
lean_inc(v_occurs_2374_);
lean_inc(v_elimStack_2373_);
lean_inc(v_elimEqs_2372_);
lean_inc(v_diseqSplits_2371_);
lean_inc(v_conflict_x3f_2370_);
lean_inc(v_assignment_2368_);
lean_inc(v_diseqs_2367_);
lean_inc(v_uppers_2366_);
lean_inc(v_lowers_2365_);
lean_inc(v_varMap_2364_);
lean_inc(v_vars_2363_);
lean_inc(v_negFn_2362_);
lean_inc(v_subFn_2361_);
lean_inc(v_homomulFn_x3f_2360_);
lean_inc(v_nsmulFn_x3f_2359_);
lean_inc(v_zsmulFn_x3f_2358_);
lean_inc(v_nsmulFn_2357_);
lean_inc(v_zsmulFn_2356_);
lean_inc(v_addFn_2355_);
lean_inc(v_ltFn_x3f_2354_);
lean_inc(v_leFn_x3f_2353_);
lean_inc(v_one_x3f_2352_);
lean_inc(v_ofNatZero_2351_);
lean_inc(v_zero_2350_);
lean_inc(v_charInst_x3f_2349_);
lean_inc(v_fieldInst_x3f_2348_);
lean_inc(v_orderedRingInst_x3f_2347_);
lean_inc(v_commRingInst_x3f_2346_);
lean_inc(v_ringInst_x3f_2345_);
lean_inc(v_noNatDivInst_x3f_2344_);
lean_inc(v_isLinearInst_x3f_2343_);
lean_inc(v_orderedAddInst_x3f_2342_);
lean_inc(v_isPreorderInst_x3f_2341_);
lean_inc(v_lawfulOrderLTInst_x3f_2340_);
lean_inc(v_ltInst_x3f_2339_);
lean_inc(v_leInst_x3f_2338_);
lean_inc(v_intModuleInst_2337_);
lean_inc(v_u_2336_);
lean_inc(v_type_2335_);
lean_inc(v_ringId_x3f_2334_);
lean_inc(v_id_2333_);
lean_dec(v_v_2332_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2389_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2379_; lean_object* v_xs_x27_2380_; lean_object* v___x_2381_; lean_object* v___x_2383_; 
v___x_2379_ = lean_box(0);
v_xs_x27_2380_ = lean_array_fset(v_structs_2319_, v_a_2315_, v___x_2379_);
v___x_2381_ = l_Lean_PersistentArray_set___redArg(v_lowers_2365_, v_y_2316_, v_fst_2317_);
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 32, v___x_2381_);
v___x_2383_ = v___x_2377_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_id_2333_);
lean_ctor_set(v_reuseFailAlloc_2388_, 1, v_ringId_x3f_2334_);
lean_ctor_set(v_reuseFailAlloc_2388_, 2, v_type_2335_);
lean_ctor_set(v_reuseFailAlloc_2388_, 3, v_u_2336_);
lean_ctor_set(v_reuseFailAlloc_2388_, 4, v_intModuleInst_2337_);
lean_ctor_set(v_reuseFailAlloc_2388_, 5, v_leInst_x3f_2338_);
lean_ctor_set(v_reuseFailAlloc_2388_, 6, v_ltInst_x3f_2339_);
lean_ctor_set(v_reuseFailAlloc_2388_, 7, v_lawfulOrderLTInst_x3f_2340_);
lean_ctor_set(v_reuseFailAlloc_2388_, 8, v_isPreorderInst_x3f_2341_);
lean_ctor_set(v_reuseFailAlloc_2388_, 9, v_orderedAddInst_x3f_2342_);
lean_ctor_set(v_reuseFailAlloc_2388_, 10, v_isLinearInst_x3f_2343_);
lean_ctor_set(v_reuseFailAlloc_2388_, 11, v_noNatDivInst_x3f_2344_);
lean_ctor_set(v_reuseFailAlloc_2388_, 12, v_ringInst_x3f_2345_);
lean_ctor_set(v_reuseFailAlloc_2388_, 13, v_commRingInst_x3f_2346_);
lean_ctor_set(v_reuseFailAlloc_2388_, 14, v_orderedRingInst_x3f_2347_);
lean_ctor_set(v_reuseFailAlloc_2388_, 15, v_fieldInst_x3f_2348_);
lean_ctor_set(v_reuseFailAlloc_2388_, 16, v_charInst_x3f_2349_);
lean_ctor_set(v_reuseFailAlloc_2388_, 17, v_zero_2350_);
lean_ctor_set(v_reuseFailAlloc_2388_, 18, v_ofNatZero_2351_);
lean_ctor_set(v_reuseFailAlloc_2388_, 19, v_one_x3f_2352_);
lean_ctor_set(v_reuseFailAlloc_2388_, 20, v_leFn_x3f_2353_);
lean_ctor_set(v_reuseFailAlloc_2388_, 21, v_ltFn_x3f_2354_);
lean_ctor_set(v_reuseFailAlloc_2388_, 22, v_addFn_2355_);
lean_ctor_set(v_reuseFailAlloc_2388_, 23, v_zsmulFn_2356_);
lean_ctor_set(v_reuseFailAlloc_2388_, 24, v_nsmulFn_2357_);
lean_ctor_set(v_reuseFailAlloc_2388_, 25, v_zsmulFn_x3f_2358_);
lean_ctor_set(v_reuseFailAlloc_2388_, 26, v_nsmulFn_x3f_2359_);
lean_ctor_set(v_reuseFailAlloc_2388_, 27, v_homomulFn_x3f_2360_);
lean_ctor_set(v_reuseFailAlloc_2388_, 28, v_subFn_2361_);
lean_ctor_set(v_reuseFailAlloc_2388_, 29, v_negFn_2362_);
lean_ctor_set(v_reuseFailAlloc_2388_, 30, v_vars_2363_);
lean_ctor_set(v_reuseFailAlloc_2388_, 31, v_varMap_2364_);
lean_ctor_set(v_reuseFailAlloc_2388_, 32, v___x_2381_);
lean_ctor_set(v_reuseFailAlloc_2388_, 33, v_uppers_2366_);
lean_ctor_set(v_reuseFailAlloc_2388_, 34, v_diseqs_2367_);
lean_ctor_set(v_reuseFailAlloc_2388_, 35, v_assignment_2368_);
lean_ctor_set(v_reuseFailAlloc_2388_, 36, v_conflict_x3f_2370_);
lean_ctor_set(v_reuseFailAlloc_2388_, 37, v_diseqSplits_2371_);
lean_ctor_set(v_reuseFailAlloc_2388_, 38, v_elimEqs_2372_);
lean_ctor_set(v_reuseFailAlloc_2388_, 39, v_elimStack_2373_);
lean_ctor_set(v_reuseFailAlloc_2388_, 40, v_occurs_2374_);
lean_ctor_set(v_reuseFailAlloc_2388_, 41, v_ignored_2375_);
lean_ctor_set_uint8(v_reuseFailAlloc_2388_, sizeof(void*)*42, v_caseSplits_2369_);
v___x_2383_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2384_; lean_object* v___x_2386_; 
v___x_2384_ = lean_array_fset(v_xs_x27_2380_, v_a_2315_, v___x_2383_);
if (v_isShared_2331_ == 0)
{
lean_ctor_set(v___x_2330_, 0, v___x_2384_);
v___x_2386_ = v___x_2330_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v___x_2384_);
lean_ctor_set(v_reuseFailAlloc_2387_, 1, v_typeIdOf_2320_);
lean_ctor_set(v_reuseFailAlloc_2387_, 2, v_exprToStructId_2321_);
lean_ctor_set(v_reuseFailAlloc_2387_, 3, v_exprToStructIdEntries_2322_);
lean_ctor_set(v_reuseFailAlloc_2387_, 4, v_forbiddenNatModules_2323_);
lean_ctor_set(v_reuseFailAlloc_2387_, 5, v_natStructs_2324_);
lean_ctor_set(v_reuseFailAlloc_2387_, 6, v_natTypeIdOf_2325_);
lean_ctor_set(v_reuseFailAlloc_2387_, 7, v_exprToNatStructId_2326_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
return v___x_2386_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0___boxed(lean_object* v_a_2399_, lean_object* v_y_2400_, lean_object* v_fst_2401_, lean_object* v_s_2402_){
_start:
{
lean_object* v_res_2403_; 
v_res_2403_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0(v_a_2399_, v_y_2400_, v_fst_2401_, v_s_2402_);
lean_dec(v_y_2400_);
lean_dec(v_a_2399_);
return v_res_2403_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0(void){
_start:
{
lean_object* v___x_2404_; 
v___x_2404_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(lean_object* v_a_2405_, lean_object* v_x_2406_, lean_object* v_c_2407_, lean_object* v_y_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_){
_start:
{
lean_object* v___x_2421_; lean_object* v___x_2422_; 
v___x_2421_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
v___x_2422_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_);
if (lean_ptr_tag(v___x_2422_) == 0)
{
lean_object* v_a_2423_; lean_object* v___x_2425_; uint8_t v_isShared_2426_; uint8_t v_isSharedCheck_2456_; 
v_a_2423_ = lean_ctor_get(v___x_2422_, 0);
v_isSharedCheck_2456_ = !lean_is_exclusive(v___x_2422_);
if (v_isSharedCheck_2456_ == 0)
{
v___x_2425_ = v___x_2422_;
v_isShared_2426_ = v_isSharedCheck_2456_;
goto v_resetjp_2424_;
}
else
{
lean_inc(v_a_2423_);
lean_dec(v___x_2422_);
v___x_2425_ = lean_box(0);
v_isShared_2426_ = v_isSharedCheck_2456_;
goto v_resetjp_2424_;
}
v_resetjp_2424_:
{
uint8_t v___x_2427_; 
v___x_2427_ = lean_unbox(v_a_2423_);
lean_dec(v_a_2423_);
if (v___x_2427_ == 0)
{
lean_object* v___x_2428_; 
lean_del_object(v___x_2425_);
v___x_2428_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_);
if (lean_ptr_tag(v___x_2428_) == 0)
{
lean_object* v_a_2429_; lean_object* v___y_2431_; lean_object* v_lowers_2439_; lean_object* v_size_2440_; uint8_t v___x_2441_; 
v_a_2429_ = lean_ctor_get(v___x_2428_, 0);
lean_inc(v_a_2429_);
lean_dec_ref_known(v___x_2428_, 1);
v_lowers_2439_ = lean_ctor_get(v_a_2429_, 32);
lean_inc_ref(v_lowers_2439_);
lean_dec(v_a_2429_);
v_size_2440_ = lean_ctor_get(v_lowers_2439_, 2);
v___x_2441_ = lean_nat_dec_lt(v_y_2408_, v_size_2440_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; 
lean_dec_ref(v_lowers_2439_);
v___x_2442_ = l_outOfBounds___redArg(v___x_2421_);
v___y_2431_ = v___x_2442_;
goto v___jp_2430_;
}
else
{
lean_object* v___x_2443_; 
v___x_2443_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2421_, v_lowers_2439_, v_y_2408_);
lean_dec_ref(v_lowers_2439_);
v___y_2431_ = v___x_2443_;
goto v___jp_2430_;
}
v___jp_2430_:
{
lean_object* v___x_2432_; lean_object* v_fst_2433_; lean_object* v_snd_2434_; lean_object* v___f_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2432_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2406_, v___y_2431_);
lean_dec_ref(v___y_2431_);
v_fst_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_fst_2433_);
v_snd_2434_ = lean_ctor_get(v___x_2432_, 1);
lean_inc(v_snd_2434_);
lean_dec_ref(v___x_2432_);
lean_inc(v_a_2409_);
v___f_2435_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2435_, 0, v_a_2409_);
lean_closure_set(v___f_2435_, 1, v_y_2408_);
lean_closure_set(v___f_2435_, 2, v_fst_2433_);
v___x_2436_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2437_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2436_, v___f_2435_, v_a_2410_);
if (lean_ptr_tag(v___x_2437_) == 0)
{
lean_object* v___x_2438_; 
lean_dec_ref_known(v___x_2437_, 1);
v___x_2438_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_2405_, v_x_2406_, v_c_2407_, v_snd_2434_, v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_);
lean_dec(v_snd_2434_);
return v___x_2438_;
}
else
{
lean_dec(v_snd_2434_);
lean_dec_ref(v_c_2407_);
lean_dec(v_x_2406_);
lean_dec(v_a_2405_);
return v___x_2437_;
}
}
}
else
{
lean_object* v_a_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2451_; 
lean_dec(v_y_2408_);
lean_dec_ref(v_c_2407_);
lean_dec(v_x_2406_);
lean_dec(v_a_2405_);
v_a_2444_ = lean_ctor_get(v___x_2428_, 0);
v_isSharedCheck_2451_ = !lean_is_exclusive(v___x_2428_);
if (v_isSharedCheck_2451_ == 0)
{
v___x_2446_ = v___x_2428_;
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_a_2444_);
lean_dec(v___x_2428_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v___x_2449_; 
if (v_isShared_2447_ == 0)
{
v___x_2449_ = v___x_2446_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v_a_2444_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
}
}
else
{
lean_object* v___x_2452_; lean_object* v___x_2454_; 
lean_dec(v_y_2408_);
lean_dec_ref(v_c_2407_);
lean_dec(v_x_2406_);
lean_dec(v_a_2405_);
v___x_2452_ = lean_box(0);
if (v_isShared_2426_ == 0)
{
lean_ctor_set(v___x_2425_, 0, v___x_2452_);
v___x_2454_ = v___x_2425_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2455_; 
v_reuseFailAlloc_2455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2455_, 0, v___x_2452_);
v___x_2454_ = v_reuseFailAlloc_2455_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
return v___x_2454_;
}
}
}
}
else
{
lean_object* v_a_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2464_; 
lean_dec(v_y_2408_);
lean_dec_ref(v_c_2407_);
lean_dec(v_x_2406_);
lean_dec(v_a_2405_);
v_a_2457_ = lean_ctor_get(v___x_2422_, 0);
v_isSharedCheck_2464_ = !lean_is_exclusive(v___x_2422_);
if (v_isSharedCheck_2464_ == 0)
{
v___x_2459_ = v___x_2422_;
v_isShared_2460_ = v_isSharedCheck_2464_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_a_2457_);
lean_dec(v___x_2422_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2464_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
lean_object* v___x_2462_; 
if (v_isShared_2460_ == 0)
{
v___x_2462_ = v___x_2459_;
goto v_reusejp_2461_;
}
else
{
lean_object* v_reuseFailAlloc_2463_; 
v_reuseFailAlloc_2463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2463_, 0, v_a_2457_);
v___x_2462_ = v_reuseFailAlloc_2463_;
goto v_reusejp_2461_;
}
v_reusejp_2461_:
{
return v___x_2462_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___boxed(lean_object* v_a_2465_, lean_object* v_x_2466_, lean_object* v_c_2467_, lean_object* v_y_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_){
_start:
{
lean_object* v_res_2481_; 
v_res_2481_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(v_a_2465_, v_x_2466_, v_c_2467_, v_y_2468_, v_a_2469_, v_a_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_);
lean_dec(v_a_2479_);
lean_dec_ref(v_a_2478_);
lean_dec(v_a_2477_);
lean_dec_ref(v_a_2476_);
lean_dec(v_a_2475_);
lean_dec_ref(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec_ref(v_a_2472_);
lean_dec(v_a_2471_);
lean_dec(v_a_2470_);
lean_dec(v_a_2469_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(lean_object* v_a_2482_, lean_object* v_y_2483_, lean_object* v_fst_2484_, lean_object* v_s_2485_){
_start:
{
lean_object* v_structs_2486_; lean_object* v_typeIdOf_2487_; lean_object* v_exprToStructId_2488_; lean_object* v_exprToStructIdEntries_2489_; lean_object* v_forbiddenNatModules_2490_; lean_object* v_natStructs_2491_; lean_object* v_natTypeIdOf_2492_; lean_object* v_exprToNatStructId_2493_; lean_object* v___x_2494_; uint8_t v___x_2495_; 
v_structs_2486_ = lean_ctor_get(v_s_2485_, 0);
v_typeIdOf_2487_ = lean_ctor_get(v_s_2485_, 1);
v_exprToStructId_2488_ = lean_ctor_get(v_s_2485_, 2);
v_exprToStructIdEntries_2489_ = lean_ctor_get(v_s_2485_, 3);
v_forbiddenNatModules_2490_ = lean_ctor_get(v_s_2485_, 4);
v_natStructs_2491_ = lean_ctor_get(v_s_2485_, 5);
v_natTypeIdOf_2492_ = lean_ctor_get(v_s_2485_, 6);
v_exprToNatStructId_2493_ = lean_ctor_get(v_s_2485_, 7);
v___x_2494_ = lean_array_get_size(v_structs_2486_);
v___x_2495_ = lean_nat_dec_lt(v_a_2482_, v___x_2494_);
if (v___x_2495_ == 0)
{
lean_dec_ref(v_fst_2484_);
return v_s_2485_;
}
else
{
lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2557_; 
lean_inc_ref(v_exprToNatStructId_2493_);
lean_inc_ref(v_natTypeIdOf_2492_);
lean_inc_ref(v_natStructs_2491_);
lean_inc_ref(v_forbiddenNatModules_2490_);
lean_inc_ref(v_exprToStructIdEntries_2489_);
lean_inc_ref(v_exprToStructId_2488_);
lean_inc_ref(v_typeIdOf_2487_);
lean_inc_ref(v_structs_2486_);
v_isSharedCheck_2557_ = !lean_is_exclusive(v_s_2485_);
if (v_isSharedCheck_2557_ == 0)
{
lean_object* v_unused_2558_; lean_object* v_unused_2559_; lean_object* v_unused_2560_; lean_object* v_unused_2561_; lean_object* v_unused_2562_; lean_object* v_unused_2563_; lean_object* v_unused_2564_; lean_object* v_unused_2565_; 
v_unused_2558_ = lean_ctor_get(v_s_2485_, 7);
lean_dec(v_unused_2558_);
v_unused_2559_ = lean_ctor_get(v_s_2485_, 6);
lean_dec(v_unused_2559_);
v_unused_2560_ = lean_ctor_get(v_s_2485_, 5);
lean_dec(v_unused_2560_);
v_unused_2561_ = lean_ctor_get(v_s_2485_, 4);
lean_dec(v_unused_2561_);
v_unused_2562_ = lean_ctor_get(v_s_2485_, 3);
lean_dec(v_unused_2562_);
v_unused_2563_ = lean_ctor_get(v_s_2485_, 2);
lean_dec(v_unused_2563_);
v_unused_2564_ = lean_ctor_get(v_s_2485_, 1);
lean_dec(v_unused_2564_);
v_unused_2565_ = lean_ctor_get(v_s_2485_, 0);
lean_dec(v_unused_2565_);
v___x_2497_ = v_s_2485_;
v_isShared_2498_ = v_isSharedCheck_2557_;
goto v_resetjp_2496_;
}
else
{
lean_dec(v_s_2485_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2557_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v_v_2499_; lean_object* v_id_2500_; lean_object* v_ringId_x3f_2501_; lean_object* v_type_2502_; lean_object* v_u_2503_; lean_object* v_intModuleInst_2504_; lean_object* v_leInst_x3f_2505_; lean_object* v_ltInst_x3f_2506_; lean_object* v_lawfulOrderLTInst_x3f_2507_; lean_object* v_isPreorderInst_x3f_2508_; lean_object* v_orderedAddInst_x3f_2509_; lean_object* v_isLinearInst_x3f_2510_; lean_object* v_noNatDivInst_x3f_2511_; lean_object* v_ringInst_x3f_2512_; lean_object* v_commRingInst_x3f_2513_; lean_object* v_orderedRingInst_x3f_2514_; lean_object* v_fieldInst_x3f_2515_; lean_object* v_charInst_x3f_2516_; lean_object* v_zero_2517_; lean_object* v_ofNatZero_2518_; lean_object* v_one_x3f_2519_; lean_object* v_leFn_x3f_2520_; lean_object* v_ltFn_x3f_2521_; lean_object* v_addFn_2522_; lean_object* v_zsmulFn_2523_; lean_object* v_nsmulFn_2524_; lean_object* v_zsmulFn_x3f_2525_; lean_object* v_nsmulFn_x3f_2526_; lean_object* v_homomulFn_x3f_2527_; lean_object* v_subFn_2528_; lean_object* v_negFn_2529_; lean_object* v_vars_2530_; lean_object* v_varMap_2531_; lean_object* v_lowers_2532_; lean_object* v_uppers_2533_; lean_object* v_diseqs_2534_; lean_object* v_assignment_2535_; uint8_t v_caseSplits_2536_; lean_object* v_conflict_x3f_2537_; lean_object* v_diseqSplits_2538_; lean_object* v_elimEqs_2539_; lean_object* v_elimStack_2540_; lean_object* v_occurs_2541_; lean_object* v_ignored_2542_; lean_object* v___x_2544_; uint8_t v_isShared_2545_; uint8_t v_isSharedCheck_2556_; 
v_v_2499_ = lean_array_fget(v_structs_2486_, v_a_2482_);
v_id_2500_ = lean_ctor_get(v_v_2499_, 0);
v_ringId_x3f_2501_ = lean_ctor_get(v_v_2499_, 1);
v_type_2502_ = lean_ctor_get(v_v_2499_, 2);
v_u_2503_ = lean_ctor_get(v_v_2499_, 3);
v_intModuleInst_2504_ = lean_ctor_get(v_v_2499_, 4);
v_leInst_x3f_2505_ = lean_ctor_get(v_v_2499_, 5);
v_ltInst_x3f_2506_ = lean_ctor_get(v_v_2499_, 6);
v_lawfulOrderLTInst_x3f_2507_ = lean_ctor_get(v_v_2499_, 7);
v_isPreorderInst_x3f_2508_ = lean_ctor_get(v_v_2499_, 8);
v_orderedAddInst_x3f_2509_ = lean_ctor_get(v_v_2499_, 9);
v_isLinearInst_x3f_2510_ = lean_ctor_get(v_v_2499_, 10);
v_noNatDivInst_x3f_2511_ = lean_ctor_get(v_v_2499_, 11);
v_ringInst_x3f_2512_ = lean_ctor_get(v_v_2499_, 12);
v_commRingInst_x3f_2513_ = lean_ctor_get(v_v_2499_, 13);
v_orderedRingInst_x3f_2514_ = lean_ctor_get(v_v_2499_, 14);
v_fieldInst_x3f_2515_ = lean_ctor_get(v_v_2499_, 15);
v_charInst_x3f_2516_ = lean_ctor_get(v_v_2499_, 16);
v_zero_2517_ = lean_ctor_get(v_v_2499_, 17);
v_ofNatZero_2518_ = lean_ctor_get(v_v_2499_, 18);
v_one_x3f_2519_ = lean_ctor_get(v_v_2499_, 19);
v_leFn_x3f_2520_ = lean_ctor_get(v_v_2499_, 20);
v_ltFn_x3f_2521_ = lean_ctor_get(v_v_2499_, 21);
v_addFn_2522_ = lean_ctor_get(v_v_2499_, 22);
v_zsmulFn_2523_ = lean_ctor_get(v_v_2499_, 23);
v_nsmulFn_2524_ = lean_ctor_get(v_v_2499_, 24);
v_zsmulFn_x3f_2525_ = lean_ctor_get(v_v_2499_, 25);
v_nsmulFn_x3f_2526_ = lean_ctor_get(v_v_2499_, 26);
v_homomulFn_x3f_2527_ = lean_ctor_get(v_v_2499_, 27);
v_subFn_2528_ = lean_ctor_get(v_v_2499_, 28);
v_negFn_2529_ = lean_ctor_get(v_v_2499_, 29);
v_vars_2530_ = lean_ctor_get(v_v_2499_, 30);
v_varMap_2531_ = lean_ctor_get(v_v_2499_, 31);
v_lowers_2532_ = lean_ctor_get(v_v_2499_, 32);
v_uppers_2533_ = lean_ctor_get(v_v_2499_, 33);
v_diseqs_2534_ = lean_ctor_get(v_v_2499_, 34);
v_assignment_2535_ = lean_ctor_get(v_v_2499_, 35);
v_caseSplits_2536_ = lean_ctor_get_uint8(v_v_2499_, sizeof(void*)*42);
v_conflict_x3f_2537_ = lean_ctor_get(v_v_2499_, 36);
v_diseqSplits_2538_ = lean_ctor_get(v_v_2499_, 37);
v_elimEqs_2539_ = lean_ctor_get(v_v_2499_, 38);
v_elimStack_2540_ = lean_ctor_get(v_v_2499_, 39);
v_occurs_2541_ = lean_ctor_get(v_v_2499_, 40);
v_ignored_2542_ = lean_ctor_get(v_v_2499_, 41);
v_isSharedCheck_2556_ = !lean_is_exclusive(v_v_2499_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2544_ = v_v_2499_;
v_isShared_2545_ = v_isSharedCheck_2556_;
goto v_resetjp_2543_;
}
else
{
lean_inc(v_ignored_2542_);
lean_inc(v_occurs_2541_);
lean_inc(v_elimStack_2540_);
lean_inc(v_elimEqs_2539_);
lean_inc(v_diseqSplits_2538_);
lean_inc(v_conflict_x3f_2537_);
lean_inc(v_assignment_2535_);
lean_inc(v_diseqs_2534_);
lean_inc(v_uppers_2533_);
lean_inc(v_lowers_2532_);
lean_inc(v_varMap_2531_);
lean_inc(v_vars_2530_);
lean_inc(v_negFn_2529_);
lean_inc(v_subFn_2528_);
lean_inc(v_homomulFn_x3f_2527_);
lean_inc(v_nsmulFn_x3f_2526_);
lean_inc(v_zsmulFn_x3f_2525_);
lean_inc(v_nsmulFn_2524_);
lean_inc(v_zsmulFn_2523_);
lean_inc(v_addFn_2522_);
lean_inc(v_ltFn_x3f_2521_);
lean_inc(v_leFn_x3f_2520_);
lean_inc(v_one_x3f_2519_);
lean_inc(v_ofNatZero_2518_);
lean_inc(v_zero_2517_);
lean_inc(v_charInst_x3f_2516_);
lean_inc(v_fieldInst_x3f_2515_);
lean_inc(v_orderedRingInst_x3f_2514_);
lean_inc(v_commRingInst_x3f_2513_);
lean_inc(v_ringInst_x3f_2512_);
lean_inc(v_noNatDivInst_x3f_2511_);
lean_inc(v_isLinearInst_x3f_2510_);
lean_inc(v_orderedAddInst_x3f_2509_);
lean_inc(v_isPreorderInst_x3f_2508_);
lean_inc(v_lawfulOrderLTInst_x3f_2507_);
lean_inc(v_ltInst_x3f_2506_);
lean_inc(v_leInst_x3f_2505_);
lean_inc(v_intModuleInst_2504_);
lean_inc(v_u_2503_);
lean_inc(v_type_2502_);
lean_inc(v_ringId_x3f_2501_);
lean_inc(v_id_2500_);
lean_dec(v_v_2499_);
v___x_2544_ = lean_box(0);
v_isShared_2545_ = v_isSharedCheck_2556_;
goto v_resetjp_2543_;
}
v_resetjp_2543_:
{
lean_object* v___x_2546_; lean_object* v_xs_x27_2547_; lean_object* v___x_2548_; lean_object* v___x_2550_; 
v___x_2546_ = lean_box(0);
v_xs_x27_2547_ = lean_array_fset(v_structs_2486_, v_a_2482_, v___x_2546_);
v___x_2548_ = l_Lean_PersistentArray_set___redArg(v_uppers_2533_, v_y_2483_, v_fst_2484_);
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 33, v___x_2548_);
v___x_2550_ = v___x_2544_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2555_; 
v_reuseFailAlloc_2555_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2555_, 0, v_id_2500_);
lean_ctor_set(v_reuseFailAlloc_2555_, 1, v_ringId_x3f_2501_);
lean_ctor_set(v_reuseFailAlloc_2555_, 2, v_type_2502_);
lean_ctor_set(v_reuseFailAlloc_2555_, 3, v_u_2503_);
lean_ctor_set(v_reuseFailAlloc_2555_, 4, v_intModuleInst_2504_);
lean_ctor_set(v_reuseFailAlloc_2555_, 5, v_leInst_x3f_2505_);
lean_ctor_set(v_reuseFailAlloc_2555_, 6, v_ltInst_x3f_2506_);
lean_ctor_set(v_reuseFailAlloc_2555_, 7, v_lawfulOrderLTInst_x3f_2507_);
lean_ctor_set(v_reuseFailAlloc_2555_, 8, v_isPreorderInst_x3f_2508_);
lean_ctor_set(v_reuseFailAlloc_2555_, 9, v_orderedAddInst_x3f_2509_);
lean_ctor_set(v_reuseFailAlloc_2555_, 10, v_isLinearInst_x3f_2510_);
lean_ctor_set(v_reuseFailAlloc_2555_, 11, v_noNatDivInst_x3f_2511_);
lean_ctor_set(v_reuseFailAlloc_2555_, 12, v_ringInst_x3f_2512_);
lean_ctor_set(v_reuseFailAlloc_2555_, 13, v_commRingInst_x3f_2513_);
lean_ctor_set(v_reuseFailAlloc_2555_, 14, v_orderedRingInst_x3f_2514_);
lean_ctor_set(v_reuseFailAlloc_2555_, 15, v_fieldInst_x3f_2515_);
lean_ctor_set(v_reuseFailAlloc_2555_, 16, v_charInst_x3f_2516_);
lean_ctor_set(v_reuseFailAlloc_2555_, 17, v_zero_2517_);
lean_ctor_set(v_reuseFailAlloc_2555_, 18, v_ofNatZero_2518_);
lean_ctor_set(v_reuseFailAlloc_2555_, 19, v_one_x3f_2519_);
lean_ctor_set(v_reuseFailAlloc_2555_, 20, v_leFn_x3f_2520_);
lean_ctor_set(v_reuseFailAlloc_2555_, 21, v_ltFn_x3f_2521_);
lean_ctor_set(v_reuseFailAlloc_2555_, 22, v_addFn_2522_);
lean_ctor_set(v_reuseFailAlloc_2555_, 23, v_zsmulFn_2523_);
lean_ctor_set(v_reuseFailAlloc_2555_, 24, v_nsmulFn_2524_);
lean_ctor_set(v_reuseFailAlloc_2555_, 25, v_zsmulFn_x3f_2525_);
lean_ctor_set(v_reuseFailAlloc_2555_, 26, v_nsmulFn_x3f_2526_);
lean_ctor_set(v_reuseFailAlloc_2555_, 27, v_homomulFn_x3f_2527_);
lean_ctor_set(v_reuseFailAlloc_2555_, 28, v_subFn_2528_);
lean_ctor_set(v_reuseFailAlloc_2555_, 29, v_negFn_2529_);
lean_ctor_set(v_reuseFailAlloc_2555_, 30, v_vars_2530_);
lean_ctor_set(v_reuseFailAlloc_2555_, 31, v_varMap_2531_);
lean_ctor_set(v_reuseFailAlloc_2555_, 32, v_lowers_2532_);
lean_ctor_set(v_reuseFailAlloc_2555_, 33, v___x_2548_);
lean_ctor_set(v_reuseFailAlloc_2555_, 34, v_diseqs_2534_);
lean_ctor_set(v_reuseFailAlloc_2555_, 35, v_assignment_2535_);
lean_ctor_set(v_reuseFailAlloc_2555_, 36, v_conflict_x3f_2537_);
lean_ctor_set(v_reuseFailAlloc_2555_, 37, v_diseqSplits_2538_);
lean_ctor_set(v_reuseFailAlloc_2555_, 38, v_elimEqs_2539_);
lean_ctor_set(v_reuseFailAlloc_2555_, 39, v_elimStack_2540_);
lean_ctor_set(v_reuseFailAlloc_2555_, 40, v_occurs_2541_);
lean_ctor_set(v_reuseFailAlloc_2555_, 41, v_ignored_2542_);
lean_ctor_set_uint8(v_reuseFailAlloc_2555_, sizeof(void*)*42, v_caseSplits_2536_);
v___x_2550_ = v_reuseFailAlloc_2555_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
lean_object* v___x_2551_; lean_object* v___x_2553_; 
v___x_2551_ = lean_array_fset(v_xs_x27_2547_, v_a_2482_, v___x_2550_);
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 0, v___x_2551_);
v___x_2553_ = v___x_2497_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v___x_2551_);
lean_ctor_set(v_reuseFailAlloc_2554_, 1, v_typeIdOf_2487_);
lean_ctor_set(v_reuseFailAlloc_2554_, 2, v_exprToStructId_2488_);
lean_ctor_set(v_reuseFailAlloc_2554_, 3, v_exprToStructIdEntries_2489_);
lean_ctor_set(v_reuseFailAlloc_2554_, 4, v_forbiddenNatModules_2490_);
lean_ctor_set(v_reuseFailAlloc_2554_, 5, v_natStructs_2491_);
lean_ctor_set(v_reuseFailAlloc_2554_, 6, v_natTypeIdOf_2492_);
lean_ctor_set(v_reuseFailAlloc_2554_, 7, v_exprToNatStructId_2493_);
v___x_2553_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
return v___x_2553_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed(lean_object* v_a_2566_, lean_object* v_y_2567_, lean_object* v_fst_2568_, lean_object* v_s_2569_){
_start:
{
lean_object* v_res_2570_; 
v_res_2570_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(v_a_2566_, v_y_2567_, v_fst_2568_, v_s_2569_);
lean_dec(v_y_2567_);
lean_dec(v_a_2566_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(lean_object* v_a_2571_, lean_object* v_x_2572_, lean_object* v_c_2573_, lean_object* v_y_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_){
_start:
{
lean_object* v___x_2587_; lean_object* v___x_2588_; 
v___x_2587_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
v___x_2588_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_);
if (lean_ptr_tag(v___x_2588_) == 0)
{
lean_object* v_a_2589_; lean_object* v___x_2591_; uint8_t v_isShared_2592_; uint8_t v_isSharedCheck_2622_; 
v_a_2589_ = lean_ctor_get(v___x_2588_, 0);
v_isSharedCheck_2622_ = !lean_is_exclusive(v___x_2588_);
if (v_isSharedCheck_2622_ == 0)
{
v___x_2591_ = v___x_2588_;
v_isShared_2592_ = v_isSharedCheck_2622_;
goto v_resetjp_2590_;
}
else
{
lean_inc(v_a_2589_);
lean_dec(v___x_2588_);
v___x_2591_ = lean_box(0);
v_isShared_2592_ = v_isSharedCheck_2622_;
goto v_resetjp_2590_;
}
v_resetjp_2590_:
{
uint8_t v___x_2593_; 
v___x_2593_ = lean_unbox(v_a_2589_);
lean_dec(v_a_2589_);
if (v___x_2593_ == 0)
{
lean_object* v___x_2594_; 
lean_del_object(v___x_2591_);
v___x_2594_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_);
if (lean_ptr_tag(v___x_2594_) == 0)
{
lean_object* v_a_2595_; lean_object* v___y_2597_; lean_object* v_uppers_2605_; lean_object* v_size_2606_; uint8_t v___x_2607_; 
v_a_2595_ = lean_ctor_get(v___x_2594_, 0);
lean_inc(v_a_2595_);
lean_dec_ref_known(v___x_2594_, 1);
v_uppers_2605_ = lean_ctor_get(v_a_2595_, 33);
lean_inc_ref(v_uppers_2605_);
lean_dec(v_a_2595_);
v_size_2606_ = lean_ctor_get(v_uppers_2605_, 2);
v___x_2607_ = lean_nat_dec_lt(v_y_2574_, v_size_2606_);
if (v___x_2607_ == 0)
{
lean_object* v___x_2608_; 
lean_dec_ref(v_uppers_2605_);
v___x_2608_ = l_outOfBounds___redArg(v___x_2587_);
v___y_2597_ = v___x_2608_;
goto v___jp_2596_;
}
else
{
lean_object* v___x_2609_; 
v___x_2609_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2587_, v_uppers_2605_, v_y_2574_);
lean_dec_ref(v_uppers_2605_);
v___y_2597_ = v___x_2609_;
goto v___jp_2596_;
}
v___jp_2596_:
{
lean_object* v___x_2598_; lean_object* v_fst_2599_; lean_object* v_snd_2600_; lean_object* v___f_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2598_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2572_, v___y_2597_);
lean_dec_ref(v___y_2597_);
v_fst_2599_ = lean_ctor_get(v___x_2598_, 0);
lean_inc(v_fst_2599_);
v_snd_2600_ = lean_ctor_get(v___x_2598_, 1);
lean_inc(v_snd_2600_);
lean_dec_ref(v___x_2598_);
lean_inc(v_a_2575_);
v___f_2601_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2601_, 0, v_a_2575_);
lean_closure_set(v___f_2601_, 1, v_y_2574_);
lean_closure_set(v___f_2601_, 2, v_fst_2599_);
v___x_2602_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2603_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2602_, v___f_2601_, v_a_2576_);
if (lean_ptr_tag(v___x_2603_) == 0)
{
lean_object* v___x_2604_; 
lean_dec_ref_known(v___x_2603_, 1);
v___x_2604_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_2571_, v_x_2572_, v_c_2573_, v_snd_2600_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_);
lean_dec(v_snd_2600_);
return v___x_2604_;
}
else
{
lean_dec(v_snd_2600_);
lean_dec_ref(v_c_2573_);
lean_dec(v_x_2572_);
lean_dec(v_a_2571_);
return v___x_2603_;
}
}
}
else
{
lean_object* v_a_2610_; lean_object* v___x_2612_; uint8_t v_isShared_2613_; uint8_t v_isSharedCheck_2617_; 
lean_dec(v_y_2574_);
lean_dec_ref(v_c_2573_);
lean_dec(v_x_2572_);
lean_dec(v_a_2571_);
v_a_2610_ = lean_ctor_get(v___x_2594_, 0);
v_isSharedCheck_2617_ = !lean_is_exclusive(v___x_2594_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2612_ = v___x_2594_;
v_isShared_2613_ = v_isSharedCheck_2617_;
goto v_resetjp_2611_;
}
else
{
lean_inc(v_a_2610_);
lean_dec(v___x_2594_);
v___x_2612_ = lean_box(0);
v_isShared_2613_ = v_isSharedCheck_2617_;
goto v_resetjp_2611_;
}
v_resetjp_2611_:
{
lean_object* v___x_2615_; 
if (v_isShared_2613_ == 0)
{
v___x_2615_ = v___x_2612_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v_a_2610_);
v___x_2615_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
return v___x_2615_;
}
}
}
}
else
{
lean_object* v___x_2618_; lean_object* v___x_2620_; 
lean_dec(v_y_2574_);
lean_dec_ref(v_c_2573_);
lean_dec(v_x_2572_);
lean_dec(v_a_2571_);
v___x_2618_ = lean_box(0);
if (v_isShared_2592_ == 0)
{
lean_ctor_set(v___x_2591_, 0, v___x_2618_);
v___x_2620_ = v___x_2591_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v___x_2618_);
v___x_2620_ = v_reuseFailAlloc_2621_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
return v___x_2620_;
}
}
}
}
else
{
lean_object* v_a_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2630_; 
lean_dec(v_y_2574_);
lean_dec_ref(v_c_2573_);
lean_dec(v_x_2572_);
lean_dec(v_a_2571_);
v_a_2623_ = lean_ctor_get(v___x_2588_, 0);
v_isSharedCheck_2630_ = !lean_is_exclusive(v___x_2588_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2625_ = v___x_2588_;
v_isShared_2626_ = v_isSharedCheck_2630_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_a_2623_);
lean_dec(v___x_2588_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2630_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v___x_2628_; 
if (v_isShared_2626_ == 0)
{
v___x_2628_ = v___x_2625_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v_a_2623_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___boxed(lean_object* v_a_2631_, lean_object* v_x_2632_, lean_object* v_c_2633_, lean_object* v_y_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(v_a_2631_, v_x_2632_, v_c_2633_, v_y_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_, v_a_2645_);
lean_dec(v_a_2645_);
lean_dec_ref(v_a_2644_);
lean_dec(v_a_2643_);
lean_dec_ref(v_a_2642_);
lean_dec(v_a_2641_);
lean_dec_ref(v_a_2640_);
lean_dec(v_a_2639_);
lean_dec_ref(v_a_2638_);
lean_dec(v_a_2637_);
lean_dec(v_a_2636_);
lean_dec(v_a_2635_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0(lean_object* v___y_2648_, lean_object* v_a_2649_, lean_object* v_s_2650_){
_start:
{
lean_object* v_structs_2651_; lean_object* v_typeIdOf_2652_; lean_object* v_exprToStructId_2653_; lean_object* v_exprToStructIdEntries_2654_; lean_object* v_forbiddenNatModules_2655_; lean_object* v_natStructs_2656_; lean_object* v_natTypeIdOf_2657_; lean_object* v_exprToNatStructId_2658_; lean_object* v___x_2659_; uint8_t v___x_2660_; 
v_structs_2651_ = lean_ctor_get(v_s_2650_, 0);
v_typeIdOf_2652_ = lean_ctor_get(v_s_2650_, 1);
v_exprToStructId_2653_ = lean_ctor_get(v_s_2650_, 2);
v_exprToStructIdEntries_2654_ = lean_ctor_get(v_s_2650_, 3);
v_forbiddenNatModules_2655_ = lean_ctor_get(v_s_2650_, 4);
v_natStructs_2656_ = lean_ctor_get(v_s_2650_, 5);
v_natTypeIdOf_2657_ = lean_ctor_get(v_s_2650_, 6);
v_exprToNatStructId_2658_ = lean_ctor_get(v_s_2650_, 7);
v___x_2659_ = lean_array_get_size(v_structs_2651_);
v___x_2660_ = lean_nat_dec_lt(v___y_2648_, v___x_2659_);
if (v___x_2660_ == 0)
{
lean_dec_ref(v_a_2649_);
return v_s_2650_;
}
else
{
lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2722_; 
lean_inc_ref(v_exprToNatStructId_2658_);
lean_inc_ref(v_natTypeIdOf_2657_);
lean_inc_ref(v_natStructs_2656_);
lean_inc_ref(v_forbiddenNatModules_2655_);
lean_inc_ref(v_exprToStructIdEntries_2654_);
lean_inc_ref(v_exprToStructId_2653_);
lean_inc_ref(v_typeIdOf_2652_);
lean_inc_ref(v_structs_2651_);
v_isSharedCheck_2722_ = !lean_is_exclusive(v_s_2650_);
if (v_isSharedCheck_2722_ == 0)
{
lean_object* v_unused_2723_; lean_object* v_unused_2724_; lean_object* v_unused_2725_; lean_object* v_unused_2726_; lean_object* v_unused_2727_; lean_object* v_unused_2728_; lean_object* v_unused_2729_; lean_object* v_unused_2730_; 
v_unused_2723_ = lean_ctor_get(v_s_2650_, 7);
lean_dec(v_unused_2723_);
v_unused_2724_ = lean_ctor_get(v_s_2650_, 6);
lean_dec(v_unused_2724_);
v_unused_2725_ = lean_ctor_get(v_s_2650_, 5);
lean_dec(v_unused_2725_);
v_unused_2726_ = lean_ctor_get(v_s_2650_, 4);
lean_dec(v_unused_2726_);
v_unused_2727_ = lean_ctor_get(v_s_2650_, 3);
lean_dec(v_unused_2727_);
v_unused_2728_ = lean_ctor_get(v_s_2650_, 2);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v_s_2650_, 1);
lean_dec(v_unused_2729_);
v_unused_2730_ = lean_ctor_get(v_s_2650_, 0);
lean_dec(v_unused_2730_);
v___x_2662_ = v_s_2650_;
v_isShared_2663_ = v_isSharedCheck_2722_;
goto v_resetjp_2661_;
}
else
{
lean_dec(v_s_2650_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2722_;
goto v_resetjp_2661_;
}
v_resetjp_2661_:
{
lean_object* v_v_2664_; lean_object* v_id_2665_; lean_object* v_ringId_x3f_2666_; lean_object* v_type_2667_; lean_object* v_u_2668_; lean_object* v_intModuleInst_2669_; lean_object* v_leInst_x3f_2670_; lean_object* v_ltInst_x3f_2671_; lean_object* v_lawfulOrderLTInst_x3f_2672_; lean_object* v_isPreorderInst_x3f_2673_; lean_object* v_orderedAddInst_x3f_2674_; lean_object* v_isLinearInst_x3f_2675_; lean_object* v_noNatDivInst_x3f_2676_; lean_object* v_ringInst_x3f_2677_; lean_object* v_commRingInst_x3f_2678_; lean_object* v_orderedRingInst_x3f_2679_; lean_object* v_fieldInst_x3f_2680_; lean_object* v_charInst_x3f_2681_; lean_object* v_zero_2682_; lean_object* v_ofNatZero_2683_; lean_object* v_one_x3f_2684_; lean_object* v_leFn_x3f_2685_; lean_object* v_ltFn_x3f_2686_; lean_object* v_addFn_2687_; lean_object* v_zsmulFn_2688_; lean_object* v_nsmulFn_2689_; lean_object* v_zsmulFn_x3f_2690_; lean_object* v_nsmulFn_x3f_2691_; lean_object* v_homomulFn_x3f_2692_; lean_object* v_subFn_2693_; lean_object* v_negFn_2694_; lean_object* v_vars_2695_; lean_object* v_varMap_2696_; lean_object* v_lowers_2697_; lean_object* v_uppers_2698_; lean_object* v_diseqs_2699_; lean_object* v_assignment_2700_; uint8_t v_caseSplits_2701_; lean_object* v_conflict_x3f_2702_; lean_object* v_diseqSplits_2703_; lean_object* v_elimEqs_2704_; lean_object* v_elimStack_2705_; lean_object* v_occurs_2706_; lean_object* v_ignored_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2721_; 
v_v_2664_ = lean_array_fget(v_structs_2651_, v___y_2648_);
v_id_2665_ = lean_ctor_get(v_v_2664_, 0);
v_ringId_x3f_2666_ = lean_ctor_get(v_v_2664_, 1);
v_type_2667_ = lean_ctor_get(v_v_2664_, 2);
v_u_2668_ = lean_ctor_get(v_v_2664_, 3);
v_intModuleInst_2669_ = lean_ctor_get(v_v_2664_, 4);
v_leInst_x3f_2670_ = lean_ctor_get(v_v_2664_, 5);
v_ltInst_x3f_2671_ = lean_ctor_get(v_v_2664_, 6);
v_lawfulOrderLTInst_x3f_2672_ = lean_ctor_get(v_v_2664_, 7);
v_isPreorderInst_x3f_2673_ = lean_ctor_get(v_v_2664_, 8);
v_orderedAddInst_x3f_2674_ = lean_ctor_get(v_v_2664_, 9);
v_isLinearInst_x3f_2675_ = lean_ctor_get(v_v_2664_, 10);
v_noNatDivInst_x3f_2676_ = lean_ctor_get(v_v_2664_, 11);
v_ringInst_x3f_2677_ = lean_ctor_get(v_v_2664_, 12);
v_commRingInst_x3f_2678_ = lean_ctor_get(v_v_2664_, 13);
v_orderedRingInst_x3f_2679_ = lean_ctor_get(v_v_2664_, 14);
v_fieldInst_x3f_2680_ = lean_ctor_get(v_v_2664_, 15);
v_charInst_x3f_2681_ = lean_ctor_get(v_v_2664_, 16);
v_zero_2682_ = lean_ctor_get(v_v_2664_, 17);
v_ofNatZero_2683_ = lean_ctor_get(v_v_2664_, 18);
v_one_x3f_2684_ = lean_ctor_get(v_v_2664_, 19);
v_leFn_x3f_2685_ = lean_ctor_get(v_v_2664_, 20);
v_ltFn_x3f_2686_ = lean_ctor_get(v_v_2664_, 21);
v_addFn_2687_ = lean_ctor_get(v_v_2664_, 22);
v_zsmulFn_2688_ = lean_ctor_get(v_v_2664_, 23);
v_nsmulFn_2689_ = lean_ctor_get(v_v_2664_, 24);
v_zsmulFn_x3f_2690_ = lean_ctor_get(v_v_2664_, 25);
v_nsmulFn_x3f_2691_ = lean_ctor_get(v_v_2664_, 26);
v_homomulFn_x3f_2692_ = lean_ctor_get(v_v_2664_, 27);
v_subFn_2693_ = lean_ctor_get(v_v_2664_, 28);
v_negFn_2694_ = lean_ctor_get(v_v_2664_, 29);
v_vars_2695_ = lean_ctor_get(v_v_2664_, 30);
v_varMap_2696_ = lean_ctor_get(v_v_2664_, 31);
v_lowers_2697_ = lean_ctor_get(v_v_2664_, 32);
v_uppers_2698_ = lean_ctor_get(v_v_2664_, 33);
v_diseqs_2699_ = lean_ctor_get(v_v_2664_, 34);
v_assignment_2700_ = lean_ctor_get(v_v_2664_, 35);
v_caseSplits_2701_ = lean_ctor_get_uint8(v_v_2664_, sizeof(void*)*42);
v_conflict_x3f_2702_ = lean_ctor_get(v_v_2664_, 36);
v_diseqSplits_2703_ = lean_ctor_get(v_v_2664_, 37);
v_elimEqs_2704_ = lean_ctor_get(v_v_2664_, 38);
v_elimStack_2705_ = lean_ctor_get(v_v_2664_, 39);
v_occurs_2706_ = lean_ctor_get(v_v_2664_, 40);
v_ignored_2707_ = lean_ctor_get(v_v_2664_, 41);
v_isSharedCheck_2721_ = !lean_is_exclusive(v_v_2664_);
if (v_isSharedCheck_2721_ == 0)
{
v___x_2709_ = v_v_2664_;
v_isShared_2710_ = v_isSharedCheck_2721_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_ignored_2707_);
lean_inc(v_occurs_2706_);
lean_inc(v_elimStack_2705_);
lean_inc(v_elimEqs_2704_);
lean_inc(v_diseqSplits_2703_);
lean_inc(v_conflict_x3f_2702_);
lean_inc(v_assignment_2700_);
lean_inc(v_diseqs_2699_);
lean_inc(v_uppers_2698_);
lean_inc(v_lowers_2697_);
lean_inc(v_varMap_2696_);
lean_inc(v_vars_2695_);
lean_inc(v_negFn_2694_);
lean_inc(v_subFn_2693_);
lean_inc(v_homomulFn_x3f_2692_);
lean_inc(v_nsmulFn_x3f_2691_);
lean_inc(v_zsmulFn_x3f_2690_);
lean_inc(v_nsmulFn_2689_);
lean_inc(v_zsmulFn_2688_);
lean_inc(v_addFn_2687_);
lean_inc(v_ltFn_x3f_2686_);
lean_inc(v_leFn_x3f_2685_);
lean_inc(v_one_x3f_2684_);
lean_inc(v_ofNatZero_2683_);
lean_inc(v_zero_2682_);
lean_inc(v_charInst_x3f_2681_);
lean_inc(v_fieldInst_x3f_2680_);
lean_inc(v_orderedRingInst_x3f_2679_);
lean_inc(v_commRingInst_x3f_2678_);
lean_inc(v_ringInst_x3f_2677_);
lean_inc(v_noNatDivInst_x3f_2676_);
lean_inc(v_isLinearInst_x3f_2675_);
lean_inc(v_orderedAddInst_x3f_2674_);
lean_inc(v_isPreorderInst_x3f_2673_);
lean_inc(v_lawfulOrderLTInst_x3f_2672_);
lean_inc(v_ltInst_x3f_2671_);
lean_inc(v_leInst_x3f_2670_);
lean_inc(v_intModuleInst_2669_);
lean_inc(v_u_2668_);
lean_inc(v_type_2667_);
lean_inc(v_ringId_x3f_2666_);
lean_inc(v_id_2665_);
lean_dec(v_v_2664_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2721_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v___x_2711_; lean_object* v_xs_x27_2712_; lean_object* v___x_2713_; lean_object* v___x_2715_; 
v___x_2711_ = lean_box(0);
v_xs_x27_2712_ = lean_array_fset(v_structs_2651_, v___y_2648_, v___x_2711_);
v___x_2713_ = l_Lean_PersistentArray_push___redArg(v_ignored_2707_, v_a_2649_);
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 41, v___x_2713_);
v___x_2715_ = v___x_2709_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_id_2665_);
lean_ctor_set(v_reuseFailAlloc_2720_, 1, v_ringId_x3f_2666_);
lean_ctor_set(v_reuseFailAlloc_2720_, 2, v_type_2667_);
lean_ctor_set(v_reuseFailAlloc_2720_, 3, v_u_2668_);
lean_ctor_set(v_reuseFailAlloc_2720_, 4, v_intModuleInst_2669_);
lean_ctor_set(v_reuseFailAlloc_2720_, 5, v_leInst_x3f_2670_);
lean_ctor_set(v_reuseFailAlloc_2720_, 6, v_ltInst_x3f_2671_);
lean_ctor_set(v_reuseFailAlloc_2720_, 7, v_lawfulOrderLTInst_x3f_2672_);
lean_ctor_set(v_reuseFailAlloc_2720_, 8, v_isPreorderInst_x3f_2673_);
lean_ctor_set(v_reuseFailAlloc_2720_, 9, v_orderedAddInst_x3f_2674_);
lean_ctor_set(v_reuseFailAlloc_2720_, 10, v_isLinearInst_x3f_2675_);
lean_ctor_set(v_reuseFailAlloc_2720_, 11, v_noNatDivInst_x3f_2676_);
lean_ctor_set(v_reuseFailAlloc_2720_, 12, v_ringInst_x3f_2677_);
lean_ctor_set(v_reuseFailAlloc_2720_, 13, v_commRingInst_x3f_2678_);
lean_ctor_set(v_reuseFailAlloc_2720_, 14, v_orderedRingInst_x3f_2679_);
lean_ctor_set(v_reuseFailAlloc_2720_, 15, v_fieldInst_x3f_2680_);
lean_ctor_set(v_reuseFailAlloc_2720_, 16, v_charInst_x3f_2681_);
lean_ctor_set(v_reuseFailAlloc_2720_, 17, v_zero_2682_);
lean_ctor_set(v_reuseFailAlloc_2720_, 18, v_ofNatZero_2683_);
lean_ctor_set(v_reuseFailAlloc_2720_, 19, v_one_x3f_2684_);
lean_ctor_set(v_reuseFailAlloc_2720_, 20, v_leFn_x3f_2685_);
lean_ctor_set(v_reuseFailAlloc_2720_, 21, v_ltFn_x3f_2686_);
lean_ctor_set(v_reuseFailAlloc_2720_, 22, v_addFn_2687_);
lean_ctor_set(v_reuseFailAlloc_2720_, 23, v_zsmulFn_2688_);
lean_ctor_set(v_reuseFailAlloc_2720_, 24, v_nsmulFn_2689_);
lean_ctor_set(v_reuseFailAlloc_2720_, 25, v_zsmulFn_x3f_2690_);
lean_ctor_set(v_reuseFailAlloc_2720_, 26, v_nsmulFn_x3f_2691_);
lean_ctor_set(v_reuseFailAlloc_2720_, 27, v_homomulFn_x3f_2692_);
lean_ctor_set(v_reuseFailAlloc_2720_, 28, v_subFn_2693_);
lean_ctor_set(v_reuseFailAlloc_2720_, 29, v_negFn_2694_);
lean_ctor_set(v_reuseFailAlloc_2720_, 30, v_vars_2695_);
lean_ctor_set(v_reuseFailAlloc_2720_, 31, v_varMap_2696_);
lean_ctor_set(v_reuseFailAlloc_2720_, 32, v_lowers_2697_);
lean_ctor_set(v_reuseFailAlloc_2720_, 33, v_uppers_2698_);
lean_ctor_set(v_reuseFailAlloc_2720_, 34, v_diseqs_2699_);
lean_ctor_set(v_reuseFailAlloc_2720_, 35, v_assignment_2700_);
lean_ctor_set(v_reuseFailAlloc_2720_, 36, v_conflict_x3f_2702_);
lean_ctor_set(v_reuseFailAlloc_2720_, 37, v_diseqSplits_2703_);
lean_ctor_set(v_reuseFailAlloc_2720_, 38, v_elimEqs_2704_);
lean_ctor_set(v_reuseFailAlloc_2720_, 39, v_elimStack_2705_);
lean_ctor_set(v_reuseFailAlloc_2720_, 40, v_occurs_2706_);
lean_ctor_set(v_reuseFailAlloc_2720_, 41, v___x_2713_);
lean_ctor_set_uint8(v_reuseFailAlloc_2720_, sizeof(void*)*42, v_caseSplits_2701_);
v___x_2715_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
lean_object* v___x_2716_; lean_object* v___x_2718_; 
v___x_2716_ = lean_array_fset(v_xs_x27_2712_, v___y_2648_, v___x_2715_);
if (v_isShared_2663_ == 0)
{
lean_ctor_set(v___x_2662_, 0, v___x_2716_);
v___x_2718_ = v___x_2662_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v___x_2716_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v_typeIdOf_2652_);
lean_ctor_set(v_reuseFailAlloc_2719_, 2, v_exprToStructId_2653_);
lean_ctor_set(v_reuseFailAlloc_2719_, 3, v_exprToStructIdEntries_2654_);
lean_ctor_set(v_reuseFailAlloc_2719_, 4, v_forbiddenNatModules_2655_);
lean_ctor_set(v_reuseFailAlloc_2719_, 5, v_natStructs_2656_);
lean_ctor_set(v_reuseFailAlloc_2719_, 6, v_natTypeIdOf_2657_);
lean_ctor_set(v_reuseFailAlloc_2719_, 7, v_exprToNatStructId_2658_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0___boxed(lean_object* v___y_2731_, lean_object* v_a_2732_, lean_object* v_s_2733_){
_start:
{
lean_object* v_res_2734_; 
v_res_2734_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0(v___y_2731_, v_a_2732_, v_s_2733_);
lean_dec(v___y_2731_);
return v_res_2734_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3(void){
_start:
{
lean_object* v_cls_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v_cls_2742_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2));
v___x_2743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_2744_ = l_Lean_Name_append(v___x_2743_, v_cls_2742_);
return v___x_2744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(lean_object* v_c_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_){
_start:
{
lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v_toCold_2783_; lean_object* v_options_2784_; uint8_t v_hasTrace_2785_; 
v_toCold_2783_ = lean_ctor_get(v_a_2755_, 0);
v_options_2784_ = lean_ctor_get(v_toCold_2783_, 2);
v_hasTrace_2785_ = lean_ctor_get_uint8(v_options_2784_, sizeof(void*)*1);
if (v_hasTrace_2785_ == 0)
{
v___y_2759_ = v_a_2746_;
v___y_2760_ = v_a_2747_;
v___y_2761_ = v_a_2748_;
v___y_2762_ = v_a_2749_;
v___y_2763_ = v_a_2750_;
v___y_2764_ = v_a_2751_;
v___y_2765_ = v_a_2752_;
v___y_2766_ = v_a_2753_;
v___y_2767_ = v_a_2754_;
v___y_2768_ = v_a_2755_;
v___y_2769_ = v_a_2756_;
goto v___jp_2758_;
}
else
{
lean_object* v_inheritedTraceOptions_2786_; lean_object* v_cls_2787_; lean_object* v___x_2788_; uint8_t v___x_2789_; 
v_inheritedTraceOptions_2786_ = lean_ctor_get(v_toCold_2783_, 11);
v_cls_2787_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2));
v___x_2788_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3);
v___x_2789_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2786_, v_options_2784_, v___x_2788_);
if (v___x_2789_ == 0)
{
v___y_2759_ = v_a_2746_;
v___y_2760_ = v_a_2747_;
v___y_2761_ = v_a_2748_;
v___y_2762_ = v_a_2749_;
v___y_2763_ = v_a_2750_;
v___y_2764_ = v_a_2751_;
v___y_2765_ = v_a_2752_;
v___y_2766_ = v_a_2753_;
v___y_2767_ = v_a_2754_;
v___y_2768_ = v_a_2755_;
v___y_2769_ = v_a_2756_;
goto v___jp_2758_;
}
else
{
lean_object* v___x_2790_; 
v___x_2790_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_2745_, v_a_2746_, v_a_2747_, v_a_2748_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_);
if (lean_ptr_tag(v___x_2790_) == 0)
{
lean_object* v_a_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; 
v_a_2791_ = lean_ctor_get(v___x_2790_, 0);
lean_inc(v_a_2791_);
lean_dec_ref_known(v___x_2790_, 1);
v___x_2792_ = l_Lean_MessageData_ofExpr(v_a_2791_);
v___x_2793_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_2787_, v___x_2792_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_);
if (lean_ptr_tag(v___x_2793_) == 0)
{
lean_dec_ref_known(v___x_2793_, 1);
v___y_2759_ = v_a_2746_;
v___y_2760_ = v_a_2747_;
v___y_2761_ = v_a_2748_;
v___y_2762_ = v_a_2749_;
v___y_2763_ = v_a_2750_;
v___y_2764_ = v_a_2751_;
v___y_2765_ = v_a_2752_;
v___y_2766_ = v_a_2753_;
v___y_2767_ = v_a_2754_;
v___y_2768_ = v_a_2755_;
v___y_2769_ = v_a_2756_;
goto v___jp_2758_;
}
else
{
return v___x_2793_;
}
}
else
{
lean_object* v_a_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2801_; 
v_a_2794_ = lean_ctor_get(v___x_2790_, 0);
v_isSharedCheck_2801_ = !lean_is_exclusive(v___x_2790_);
if (v_isSharedCheck_2801_ == 0)
{
v___x_2796_ = v___x_2790_;
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_a_2794_);
lean_dec(v___x_2790_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v___x_2799_; 
if (v_isShared_2797_ == 0)
{
v___x_2799_ = v___x_2796_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v_a_2794_);
v___x_2799_ = v_reuseFailAlloc_2800_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
return v___x_2799_;
}
}
}
}
}
v___jp_2758_:
{
lean_object* v___x_2770_; 
v___x_2770_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_2745_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_, v___y_2763_, v___y_2764_, v___y_2765_, v___y_2766_, v___y_2767_, v___y_2768_, v___y_2769_);
if (lean_ptr_tag(v___x_2770_) == 0)
{
lean_object* v_a_2771_; lean_object* v___f_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v_a_2771_ = lean_ctor_get(v___x_2770_, 0);
lean_inc(v_a_2771_);
lean_dec_ref_known(v___x_2770_, 1);
lean_inc(v___y_2759_);
v___f_2772_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2772_, 0, v___y_2759_);
lean_closure_set(v___f_2772_, 1, v_a_2771_);
v___x_2773_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2774_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2773_, v___f_2772_, v___y_2760_);
return v___x_2774_;
}
else
{
lean_object* v_a_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2782_; 
v_a_2775_ = lean_ctor_get(v___x_2770_, 0);
v_isSharedCheck_2782_ = !lean_is_exclusive(v___x_2770_);
if (v_isSharedCheck_2782_ == 0)
{
v___x_2777_ = v___x_2770_;
v_isShared_2778_ = v_isSharedCheck_2782_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_a_2775_);
lean_dec(v___x_2770_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2782_;
goto v_resetjp_2776_;
}
v_resetjp_2776_:
{
lean_object* v___x_2780_; 
if (v_isShared_2778_ == 0)
{
v___x_2780_ = v___x_2777_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v_a_2775_);
v___x_2780_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
return v___x_2780_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___boxed(lean_object* v_c_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_){
_start:
{
lean_object* v_res_2815_; 
v_res_2815_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_c_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_, v_a_2811_, v_a_2812_, v_a_2813_);
lean_dec(v_a_2813_);
lean_dec_ref(v_a_2812_);
lean_dec(v_a_2811_);
lean_dec_ref(v_a_2810_);
lean_dec(v_a_2809_);
lean_dec_ref(v_a_2808_);
lean_dec(v_a_2807_);
lean_dec_ref(v_a_2806_);
lean_dec(v_a_2805_);
lean_dec(v_a_2804_);
lean_dec(v_a_2803_);
lean_dec_ref(v_c_2802_);
return v_res_2815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(lean_object* v_c_u2082_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v_p_2829_; lean_object* v_toCold_2830_; lean_object* v_currRecDepth_2831_; lean_object* v_ref_2832_; uint16_t v_optionFlags_2833_; uint8_t v_suppressElabErrors_2834_; uint8_t v_checkDeprecated_2835_; uint8_t v_isRecordingDeps_2836_; lean_object* v_maxRecDepth_2888_; lean_object* v___x_2889_; uint8_t v___x_2890_; 
v_p_2829_ = lean_ctor_get(v_c_u2082_2816_, 0);
v_toCold_2830_ = lean_ctor_get(v_a_2826_, 0);
lean_inc_ref(v_toCold_2830_);
v_currRecDepth_2831_ = lean_ctor_get(v_a_2826_, 1);
lean_inc(v_currRecDepth_2831_);
v_ref_2832_ = lean_ctor_get(v_a_2826_, 2);
lean_inc(v_ref_2832_);
v_optionFlags_2833_ = lean_ctor_get_uint16(v_a_2826_, sizeof(void*)*3);
v_suppressElabErrors_2834_ = lean_ctor_get_uint8(v_a_2826_, sizeof(void*)*3 + 2);
v_checkDeprecated_2835_ = lean_ctor_get_uint8(v_a_2826_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2836_ = lean_ctor_get_uint8(v_a_2826_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_2826_);
v_maxRecDepth_2888_ = lean_ctor_get(v_toCold_2830_, 3);
v___x_2889_ = lean_unsigned_to_nat(0u);
v___x_2890_ = lean_nat_dec_eq(v_maxRecDepth_2888_, v___x_2889_);
if (v___x_2890_ == 0)
{
uint8_t v___x_2891_; 
v___x_2891_ = lean_nat_dec_eq(v_currRecDepth_2831_, v_maxRecDepth_2888_);
if (v___x_2891_ == 0)
{
goto v___jp_2837_;
}
else
{
lean_object* v___x_2892_; 
lean_dec(v_currRecDepth_2831_);
lean_dec_ref(v_toCold_2830_);
lean_dec_ref(v_c_u2082_2816_);
v___x_2892_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_2832_);
return v___x_2892_;
}
}
else
{
goto v___jp_2837_;
}
v___jp_2837_:
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
v___x_2838_ = lean_unsigned_to_nat(1u);
v___x_2839_ = lean_nat_add(v_currRecDepth_2831_, v___x_2838_);
lean_dec(v_currRecDepth_2831_);
v___x_2840_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2840_, 0, v_toCold_2830_);
lean_ctor_set(v___x_2840_, 1, v___x_2839_);
lean_ctor_set(v___x_2840_, 2, v_ref_2832_);
lean_ctor_set_uint16(v___x_2840_, sizeof(void*)*3, v_optionFlags_2833_);
lean_ctor_set_uint8(v___x_2840_, sizeof(void*)*3 + 2, v_suppressElabErrors_2834_);
lean_ctor_set_uint8(v___x_2840_, sizeof(void*)*3 + 3, v_checkDeprecated_2835_);
lean_ctor_set_uint8(v___x_2840_, sizeof(void*)*3 + 4, v_isRecordingDeps_2836_);
v___x_2841_ = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_2829_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_, v_a_2825_, v___x_2840_, v_a_2827_);
if (lean_ptr_tag(v___x_2841_) == 0)
{
lean_object* v_a_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2879_; 
v_a_2842_ = lean_ctor_get(v___x_2841_, 0);
v_isSharedCheck_2879_ = !lean_is_exclusive(v___x_2841_);
if (v_isSharedCheck_2879_ == 0)
{
v___x_2844_ = v___x_2841_;
v_isShared_2845_ = v_isSharedCheck_2879_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_a_2842_);
lean_dec(v___x_2841_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2879_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
if (lean_obj_tag(v_a_2842_) == 1)
{
lean_object* v_val_2846_; lean_object* v_snd_2847_; lean_object* v_snd_2848_; lean_object* v_fst_2849_; lean_object* v_fst_2850_; lean_object* v_p_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; 
lean_del_object(v___x_2844_);
v_val_2846_ = lean_ctor_get(v_a_2842_, 0);
lean_inc(v_val_2846_);
lean_dec_ref_known(v_a_2842_, 1);
v_snd_2847_ = lean_ctor_get(v_val_2846_, 1);
lean_inc(v_snd_2847_);
v_snd_2848_ = lean_ctor_get(v_snd_2847_, 1);
lean_inc(v_snd_2848_);
v_fst_2849_ = lean_ctor_get(v_val_2846_, 0);
lean_inc(v_fst_2849_);
lean_dec(v_val_2846_);
v_fst_2850_ = lean_ctor_get(v_snd_2847_, 0);
lean_inc(v_fst_2850_);
lean_dec(v_snd_2847_);
v_p_2851_ = lean_ctor_get(v_snd_2848_, 0);
v___x_2852_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2851_, v_fst_2850_);
lean_inc_ref(v_c_u2082_2816_);
v___x_2853_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v___x_2852_, v_fst_2850_, v_snd_2848_, v_fst_2849_, v_c_u2082_2816_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_, v_a_2825_, v___x_2840_, v_a_2827_);
lean_dec(v_fst_2850_);
lean_dec(v___x_2852_);
if (lean_ptr_tag(v___x_2853_) == 0)
{
lean_object* v_a_2854_; 
v_a_2854_ = lean_ctor_get(v___x_2853_, 0);
lean_inc(v_a_2854_);
lean_dec_ref_known(v___x_2853_, 1);
if (lean_obj_tag(v_a_2854_) == 1)
{
lean_object* v_val_2855_; 
lean_dec_ref(v_c_u2082_2816_);
v_val_2855_ = lean_ctor_get(v_a_2854_, 0);
lean_inc(v_val_2855_);
lean_dec_ref_known(v_a_2854_, 1);
v_c_u2082_2816_ = v_val_2855_;
v_a_2826_ = v___x_2840_;
goto _start;
}
else
{
lean_object* v___x_2857_; 
lean_dec(v_a_2854_);
v___x_2857_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_c_u2082_2816_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_, v_a_2825_, v___x_2840_, v_a_2827_);
lean_dec_ref_known(v___x_2840_, 3);
lean_dec_ref(v_c_u2082_2816_);
if (lean_ptr_tag(v___x_2857_) == 0)
{
lean_object* v___x_2859_; uint8_t v_isShared_2860_; uint8_t v_isSharedCheck_2865_; 
v_isSharedCheck_2865_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2865_ == 0)
{
lean_object* v_unused_2866_; 
v_unused_2866_ = lean_ctor_get(v___x_2857_, 0);
lean_dec(v_unused_2866_);
v___x_2859_ = v___x_2857_;
v_isShared_2860_ = v_isSharedCheck_2865_;
goto v_resetjp_2858_;
}
else
{
lean_dec(v___x_2857_);
v___x_2859_ = lean_box(0);
v_isShared_2860_ = v_isSharedCheck_2865_;
goto v_resetjp_2858_;
}
v_resetjp_2858_:
{
lean_object* v___x_2861_; lean_object* v___x_2863_; 
v___x_2861_ = lean_box(0);
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 0, v___x_2861_);
v___x_2863_ = v___x_2859_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v___x_2861_);
v___x_2863_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
return v___x_2863_;
}
}
}
else
{
lean_object* v_a_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2874_; 
v_a_2867_ = lean_ctor_get(v___x_2857_, 0);
v_isSharedCheck_2874_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2874_ == 0)
{
v___x_2869_ = v___x_2857_;
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_a_2867_);
lean_dec(v___x_2857_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2874_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
lean_object* v___x_2872_; 
if (v_isShared_2870_ == 0)
{
v___x_2872_ = v___x_2869_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v_a_2867_);
v___x_2872_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
return v___x_2872_;
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_2840_, 3);
lean_dec_ref(v_c_u2082_2816_);
return v___x_2853_;
}
}
else
{
lean_object* v___x_2875_; lean_object* v___x_2877_; 
lean_dec(v_a_2842_);
lean_dec_ref_known(v___x_2840_, 3);
v___x_2875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2875_, 0, v_c_u2082_2816_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 0, v___x_2875_);
v___x_2877_ = v___x_2844_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v___x_2875_);
v___x_2877_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
return v___x_2877_;
}
}
}
}
else
{
lean_object* v_a_2880_; lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2887_; 
lean_dec_ref_known(v___x_2840_, 3);
lean_dec_ref(v_c_u2082_2816_);
v_a_2880_ = lean_ctor_get(v___x_2841_, 0);
v_isSharedCheck_2887_ = !lean_is_exclusive(v___x_2841_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2882_ = v___x_2841_;
v_isShared_2883_ = v_isSharedCheck_2887_;
goto v_resetjp_2881_;
}
else
{
lean_inc(v_a_2880_);
lean_dec(v___x_2841_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2887_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___x_2885_; 
if (v_isShared_2883_ == 0)
{
v___x_2885_ = v___x_2882_;
goto v_reusejp_2884_;
}
else
{
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_a_2880_);
v___x_2885_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
return v___x_2885_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f___boxed(lean_object* v_c_u2082_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_){
_start:
{
lean_object* v_res_2906_; 
v_res_2906_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(v_c_u2082_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_, v_a_2904_);
lean_dec(v_a_2904_);
lean_dec(v_a_2902_);
lean_dec_ref(v_a_2901_);
lean_dec(v_a_2900_);
lean_dec_ref(v_a_2899_);
lean_dec(v_a_2898_);
lean_dec_ref(v_a_2897_);
lean_dec(v_a_2896_);
lean_dec(v_a_2895_);
lean_dec(v_a_2894_);
return v_res_2906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(lean_object* v_val_2907_, lean_object* v_x_2908_, size_t v_x_2909_, size_t v_x_2910_){
_start:
{
if (lean_ptr_tag(v_x_2908_) == 0)
{
lean_object* v_cs_2911_; size_t v_j_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; uint8_t v___x_2915_; 
v_cs_2911_ = lean_ctor_get(v_x_2908_, 0);
v_j_2912_ = lean_usize_shift_right(v_x_2909_, v_x_2910_);
v___x_2913_ = lean_usize_to_nat(v_j_2912_);
v___x_2914_ = lean_array_get_size(v_cs_2911_);
v___x_2915_ = lean_nat_dec_lt(v___x_2913_, v___x_2914_);
if (v___x_2915_ == 0)
{
lean_dec(v___x_2913_);
lean_dec_ref(v_val_2907_);
return v_x_2908_;
}
else
{
lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2934_; 
lean_inc_ref(v_cs_2911_);
v_isSharedCheck_2934_ = !lean_is_exclusive(v_x_2908_);
if (v_isSharedCheck_2934_ == 0)
{
lean_object* v_unused_2935_; 
v_unused_2935_ = lean_ctor_get(v_x_2908_, 0);
lean_dec(v_unused_2935_);
v___x_2917_ = v_x_2908_;
v_isShared_2918_ = v_isSharedCheck_2934_;
goto v_resetjp_2916_;
}
else
{
lean_dec(v_x_2908_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2934_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
size_t v___x_2919_; size_t v___x_2920_; size_t v___x_2921_; size_t v_i_2922_; size_t v___x_2923_; size_t v_shift_2924_; lean_object* v_xs_2925_; lean_object* v_v_2926_; lean_object* v___x_2927_; lean_object* v_xs_x27_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2932_; 
v___x_2919_ = ((size_t)1ULL);
v___x_2920_ = lean_usize_shift_left(v___x_2919_, v_x_2910_);
v___x_2921_ = lean_usize_sub(v___x_2920_, v___x_2919_);
v_i_2922_ = lean_usize_land(v_x_2909_, v___x_2921_);
v___x_2923_ = ((size_t)5ULL);
v_shift_2924_ = lean_usize_sub(v_x_2910_, v___x_2923_);
v_xs_2925_ = lean_ensure_exclusive_array(v_cs_2911_);
v_v_2926_ = lean_array_fget_borrowed(v_xs_2925_, v___x_2913_);
v___x_2927_ = lean_box(0);
v_xs_x27_2928_ = lean_array_fset_exclusive_no_dec(v_xs_2925_, v___x_2913_, v___x_2927_);
v___x_2929_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2907_, v_v_2926_, v_i_2922_, v_shift_2924_);
v___x_2930_ = lean_array_fset(v_xs_x27_2928_, v___x_2913_, v___x_2929_);
lean_dec(v___x_2913_);
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 0, v___x_2930_);
v___x_2932_ = v___x_2917_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v___x_2930_);
v___x_2932_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
return v___x_2932_;
}
}
}
}
else
{
lean_object* v_vs_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; uint8_t v___x_2939_; 
v_vs_2936_ = lean_ctor_get(v_x_2908_, 0);
v___x_2937_ = lean_usize_to_nat(v_x_2909_);
v___x_2938_ = lean_array_get_size(v_vs_2936_);
v___x_2939_ = lean_nat_dec_lt(v___x_2937_, v___x_2938_);
if (v___x_2939_ == 0)
{
lean_dec(v___x_2937_);
lean_dec_ref(v_val_2907_);
return v_x_2908_;
}
else
{
lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2952_; 
lean_inc_ref(v_vs_2936_);
v_isSharedCheck_2952_ = !lean_is_exclusive(v_x_2908_);
if (v_isSharedCheck_2952_ == 0)
{
lean_object* v_unused_2953_; 
v_unused_2953_ = lean_ctor_get(v_x_2908_, 0);
lean_dec(v_unused_2953_);
v___x_2941_ = v_x_2908_;
v_isShared_2942_ = v_isSharedCheck_2952_;
goto v_resetjp_2940_;
}
else
{
lean_dec(v_x_2908_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2952_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v_xs_2943_; lean_object* v_v_2944_; lean_object* v___x_2945_; lean_object* v_xs_x27_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2950_; 
v_xs_2943_ = lean_ensure_exclusive_array(v_vs_2936_);
v_v_2944_ = lean_array_fget_borrowed(v_xs_2943_, v___x_2937_);
v___x_2945_ = lean_box(0);
v_xs_x27_2946_ = lean_array_fset_exclusive_no_dec(v_xs_2943_, v___x_2937_, v___x_2945_);
v___x_2947_ = l_Lean_PersistentArray_push___redArg(v_v_2944_, v_val_2907_);
v___x_2948_ = lean_array_fset(v_xs_x27_2946_, v___x_2937_, v___x_2947_);
lean_dec(v___x_2937_);
if (v_isShared_2942_ == 0)
{
lean_ctor_set(v___x_2941_, 0, v___x_2948_);
v___x_2950_ = v___x_2941_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v___x_2948_);
v___x_2950_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
return v___x_2950_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0___boxed(lean_object* v_val_2954_, lean_object* v_x_2955_, lean_object* v_x_2956_, lean_object* v_x_2957_){
_start:
{
size_t v_x_38127__boxed_2958_; size_t v_x_38128__boxed_2959_; lean_object* v_res_2960_; 
v_x_38127__boxed_2958_ = lean_unbox_usize(v_x_2956_);
lean_dec(v_x_2956_);
v_x_38128__boxed_2959_ = lean_unbox_usize(v_x_2957_);
lean_dec(v_x_2957_);
v_res_2960_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2954_, v_x_2955_, v_x_38127__boxed_2958_, v_x_38128__boxed_2959_);
return v_res_2960_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(lean_object* v_val_2961_, lean_object* v_t_2962_, lean_object* v_i_2963_){
_start:
{
lean_object* v_root_2964_; lean_object* v_tail_2965_; lean_object* v_size_2966_; size_t v_shift_2967_; lean_object* v_tailOff_2968_; lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_2993_; 
v_root_2964_ = lean_ctor_get(v_t_2962_, 0);
v_tail_2965_ = lean_ctor_get(v_t_2962_, 1);
v_size_2966_ = lean_ctor_get(v_t_2962_, 2);
v_shift_2967_ = lean_ctor_get_usize(v_t_2962_, 4);
v_tailOff_2968_ = lean_ctor_get(v_t_2962_, 3);
v_isSharedCheck_2993_ = !lean_is_exclusive(v_t_2962_);
if (v_isSharedCheck_2993_ == 0)
{
v___x_2970_ = v_t_2962_;
v_isShared_2971_ = v_isSharedCheck_2993_;
goto v_resetjp_2969_;
}
else
{
lean_inc(v_tailOff_2968_);
lean_inc(v_size_2966_);
lean_inc(v_tail_2965_);
lean_inc(v_root_2964_);
lean_dec(v_t_2962_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_2993_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
uint8_t v___x_2972_; 
v___x_2972_ = lean_nat_dec_le(v_tailOff_2968_, v_i_2963_);
if (v___x_2972_ == 0)
{
size_t v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2976_; 
v___x_2973_ = lean_usize_of_nat(v_i_2963_);
v___x_2974_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2961_, v_root_2964_, v___x_2973_, v_shift_2967_);
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 0, v___x_2974_);
v___x_2976_ = v___x_2970_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v___x_2974_);
lean_ctor_set(v_reuseFailAlloc_2977_, 1, v_tail_2965_);
lean_ctor_set(v_reuseFailAlloc_2977_, 2, v_size_2966_);
lean_ctor_set(v_reuseFailAlloc_2977_, 3, v_tailOff_2968_);
lean_ctor_set_usize(v_reuseFailAlloc_2977_, 4, v_shift_2967_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
else
{
lean_object* v___x_2978_; lean_object* v___x_2979_; uint8_t v___x_2980_; 
v___x_2978_ = lean_nat_sub(v_i_2963_, v_tailOff_2968_);
v___x_2979_ = lean_array_get_size(v_tail_2965_);
v___x_2980_ = lean_nat_dec_lt(v___x_2978_, v___x_2979_);
if (v___x_2980_ == 0)
{
lean_object* v___x_2982_; 
lean_dec(v___x_2978_);
lean_dec_ref(v_val_2961_);
if (v_isShared_2971_ == 0)
{
v___x_2982_ = v___x_2970_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v_root_2964_);
lean_ctor_set(v_reuseFailAlloc_2983_, 1, v_tail_2965_);
lean_ctor_set(v_reuseFailAlloc_2983_, 2, v_size_2966_);
lean_ctor_set(v_reuseFailAlloc_2983_, 3, v_tailOff_2968_);
lean_ctor_set_usize(v_reuseFailAlloc_2983_, 4, v_shift_2967_);
v___x_2982_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
return v___x_2982_;
}
}
else
{
lean_object* v_xs_2984_; lean_object* v_v_2985_; lean_object* v___x_2986_; lean_object* v_xs_x27_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2991_; 
v_xs_2984_ = lean_ensure_exclusive_array(v_tail_2965_);
v_v_2985_ = lean_array_fget_borrowed(v_xs_2984_, v___x_2978_);
v___x_2986_ = lean_box(0);
v_xs_x27_2987_ = lean_array_fset_exclusive_no_dec(v_xs_2984_, v___x_2978_, v___x_2986_);
v___x_2988_ = l_Lean_PersistentArray_push___redArg(v_v_2985_, v_val_2961_);
v___x_2989_ = lean_array_fset(v_xs_x27_2987_, v___x_2978_, v___x_2988_);
lean_dec(v___x_2978_);
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 1, v___x_2989_);
v___x_2991_ = v___x_2970_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v_root_2964_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v___x_2989_);
lean_ctor_set(v_reuseFailAlloc_2992_, 2, v_size_2966_);
lean_ctor_set(v_reuseFailAlloc_2992_, 3, v_tailOff_2968_);
lean_ctor_set_usize(v_reuseFailAlloc_2992_, 4, v_shift_2967_);
v___x_2991_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
return v___x_2991_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0___boxed(lean_object* v_val_2994_, lean_object* v_t_2995_, lean_object* v_i_2996_){
_start:
{
lean_object* v_res_2997_; 
v_res_2997_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(v_val_2994_, v_t_2995_, v_i_2996_);
lean_dec(v_i_2996_);
return v_res_2997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0(lean_object* v___y_2998_, lean_object* v_val_2999_, lean_object* v_v_3000_, lean_object* v_s_3001_){
_start:
{
lean_object* v_structs_3002_; lean_object* v_typeIdOf_3003_; lean_object* v_exprToStructId_3004_; lean_object* v_exprToStructIdEntries_3005_; lean_object* v_forbiddenNatModules_3006_; lean_object* v_natStructs_3007_; lean_object* v_natTypeIdOf_3008_; lean_object* v_exprToNatStructId_3009_; lean_object* v___x_3010_; uint8_t v___x_3011_; 
v_structs_3002_ = lean_ctor_get(v_s_3001_, 0);
v_typeIdOf_3003_ = lean_ctor_get(v_s_3001_, 1);
v_exprToStructId_3004_ = lean_ctor_get(v_s_3001_, 2);
v_exprToStructIdEntries_3005_ = lean_ctor_get(v_s_3001_, 3);
v_forbiddenNatModules_3006_ = lean_ctor_get(v_s_3001_, 4);
v_natStructs_3007_ = lean_ctor_get(v_s_3001_, 5);
v_natTypeIdOf_3008_ = lean_ctor_get(v_s_3001_, 6);
v_exprToNatStructId_3009_ = lean_ctor_get(v_s_3001_, 7);
v___x_3010_ = lean_array_get_size(v_structs_3002_);
v___x_3011_ = lean_nat_dec_lt(v___y_2998_, v___x_3010_);
if (v___x_3011_ == 0)
{
lean_dec_ref(v_val_2999_);
return v_s_3001_;
}
else
{
lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3073_; 
lean_inc_ref(v_exprToNatStructId_3009_);
lean_inc_ref(v_natTypeIdOf_3008_);
lean_inc_ref(v_natStructs_3007_);
lean_inc_ref(v_forbiddenNatModules_3006_);
lean_inc_ref(v_exprToStructIdEntries_3005_);
lean_inc_ref(v_exprToStructId_3004_);
lean_inc_ref(v_typeIdOf_3003_);
lean_inc_ref(v_structs_3002_);
v_isSharedCheck_3073_ = !lean_is_exclusive(v_s_3001_);
if (v_isSharedCheck_3073_ == 0)
{
lean_object* v_unused_3074_; lean_object* v_unused_3075_; lean_object* v_unused_3076_; lean_object* v_unused_3077_; lean_object* v_unused_3078_; lean_object* v_unused_3079_; lean_object* v_unused_3080_; lean_object* v_unused_3081_; 
v_unused_3074_ = lean_ctor_get(v_s_3001_, 7);
lean_dec(v_unused_3074_);
v_unused_3075_ = lean_ctor_get(v_s_3001_, 6);
lean_dec(v_unused_3075_);
v_unused_3076_ = lean_ctor_get(v_s_3001_, 5);
lean_dec(v_unused_3076_);
v_unused_3077_ = lean_ctor_get(v_s_3001_, 4);
lean_dec(v_unused_3077_);
v_unused_3078_ = lean_ctor_get(v_s_3001_, 3);
lean_dec(v_unused_3078_);
v_unused_3079_ = lean_ctor_get(v_s_3001_, 2);
lean_dec(v_unused_3079_);
v_unused_3080_ = lean_ctor_get(v_s_3001_, 1);
lean_dec(v_unused_3080_);
v_unused_3081_ = lean_ctor_get(v_s_3001_, 0);
lean_dec(v_unused_3081_);
v___x_3013_ = v_s_3001_;
v_isShared_3014_ = v_isSharedCheck_3073_;
goto v_resetjp_3012_;
}
else
{
lean_dec(v_s_3001_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3073_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v_v_3015_; lean_object* v_id_3016_; lean_object* v_ringId_x3f_3017_; lean_object* v_type_3018_; lean_object* v_u_3019_; lean_object* v_intModuleInst_3020_; lean_object* v_leInst_x3f_3021_; lean_object* v_ltInst_x3f_3022_; lean_object* v_lawfulOrderLTInst_x3f_3023_; lean_object* v_isPreorderInst_x3f_3024_; lean_object* v_orderedAddInst_x3f_3025_; lean_object* v_isLinearInst_x3f_3026_; lean_object* v_noNatDivInst_x3f_3027_; lean_object* v_ringInst_x3f_3028_; lean_object* v_commRingInst_x3f_3029_; lean_object* v_orderedRingInst_x3f_3030_; lean_object* v_fieldInst_x3f_3031_; lean_object* v_charInst_x3f_3032_; lean_object* v_zero_3033_; lean_object* v_ofNatZero_3034_; lean_object* v_one_x3f_3035_; lean_object* v_leFn_x3f_3036_; lean_object* v_ltFn_x3f_3037_; lean_object* v_addFn_3038_; lean_object* v_zsmulFn_3039_; lean_object* v_nsmulFn_3040_; lean_object* v_zsmulFn_x3f_3041_; lean_object* v_nsmulFn_x3f_3042_; lean_object* v_homomulFn_x3f_3043_; lean_object* v_subFn_3044_; lean_object* v_negFn_3045_; lean_object* v_vars_3046_; lean_object* v_varMap_3047_; lean_object* v_lowers_3048_; lean_object* v_uppers_3049_; lean_object* v_diseqs_3050_; lean_object* v_assignment_3051_; uint8_t v_caseSplits_3052_; lean_object* v_conflict_x3f_3053_; lean_object* v_diseqSplits_3054_; lean_object* v_elimEqs_3055_; lean_object* v_elimStack_3056_; lean_object* v_occurs_3057_; lean_object* v_ignored_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3072_; 
v_v_3015_ = lean_array_fget(v_structs_3002_, v___y_2998_);
v_id_3016_ = lean_ctor_get(v_v_3015_, 0);
v_ringId_x3f_3017_ = lean_ctor_get(v_v_3015_, 1);
v_type_3018_ = lean_ctor_get(v_v_3015_, 2);
v_u_3019_ = lean_ctor_get(v_v_3015_, 3);
v_intModuleInst_3020_ = lean_ctor_get(v_v_3015_, 4);
v_leInst_x3f_3021_ = lean_ctor_get(v_v_3015_, 5);
v_ltInst_x3f_3022_ = lean_ctor_get(v_v_3015_, 6);
v_lawfulOrderLTInst_x3f_3023_ = lean_ctor_get(v_v_3015_, 7);
v_isPreorderInst_x3f_3024_ = lean_ctor_get(v_v_3015_, 8);
v_orderedAddInst_x3f_3025_ = lean_ctor_get(v_v_3015_, 9);
v_isLinearInst_x3f_3026_ = lean_ctor_get(v_v_3015_, 10);
v_noNatDivInst_x3f_3027_ = lean_ctor_get(v_v_3015_, 11);
v_ringInst_x3f_3028_ = lean_ctor_get(v_v_3015_, 12);
v_commRingInst_x3f_3029_ = lean_ctor_get(v_v_3015_, 13);
v_orderedRingInst_x3f_3030_ = lean_ctor_get(v_v_3015_, 14);
v_fieldInst_x3f_3031_ = lean_ctor_get(v_v_3015_, 15);
v_charInst_x3f_3032_ = lean_ctor_get(v_v_3015_, 16);
v_zero_3033_ = lean_ctor_get(v_v_3015_, 17);
v_ofNatZero_3034_ = lean_ctor_get(v_v_3015_, 18);
v_one_x3f_3035_ = lean_ctor_get(v_v_3015_, 19);
v_leFn_x3f_3036_ = lean_ctor_get(v_v_3015_, 20);
v_ltFn_x3f_3037_ = lean_ctor_get(v_v_3015_, 21);
v_addFn_3038_ = lean_ctor_get(v_v_3015_, 22);
v_zsmulFn_3039_ = lean_ctor_get(v_v_3015_, 23);
v_nsmulFn_3040_ = lean_ctor_get(v_v_3015_, 24);
v_zsmulFn_x3f_3041_ = lean_ctor_get(v_v_3015_, 25);
v_nsmulFn_x3f_3042_ = lean_ctor_get(v_v_3015_, 26);
v_homomulFn_x3f_3043_ = lean_ctor_get(v_v_3015_, 27);
v_subFn_3044_ = lean_ctor_get(v_v_3015_, 28);
v_negFn_3045_ = lean_ctor_get(v_v_3015_, 29);
v_vars_3046_ = lean_ctor_get(v_v_3015_, 30);
v_varMap_3047_ = lean_ctor_get(v_v_3015_, 31);
v_lowers_3048_ = lean_ctor_get(v_v_3015_, 32);
v_uppers_3049_ = lean_ctor_get(v_v_3015_, 33);
v_diseqs_3050_ = lean_ctor_get(v_v_3015_, 34);
v_assignment_3051_ = lean_ctor_get(v_v_3015_, 35);
v_caseSplits_3052_ = lean_ctor_get_uint8(v_v_3015_, sizeof(void*)*42);
v_conflict_x3f_3053_ = lean_ctor_get(v_v_3015_, 36);
v_diseqSplits_3054_ = lean_ctor_get(v_v_3015_, 37);
v_elimEqs_3055_ = lean_ctor_get(v_v_3015_, 38);
v_elimStack_3056_ = lean_ctor_get(v_v_3015_, 39);
v_occurs_3057_ = lean_ctor_get(v_v_3015_, 40);
v_ignored_3058_ = lean_ctor_get(v_v_3015_, 41);
v_isSharedCheck_3072_ = !lean_is_exclusive(v_v_3015_);
if (v_isSharedCheck_3072_ == 0)
{
v___x_3060_ = v_v_3015_;
v_isShared_3061_ = v_isSharedCheck_3072_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_ignored_3058_);
lean_inc(v_occurs_3057_);
lean_inc(v_elimStack_3056_);
lean_inc(v_elimEqs_3055_);
lean_inc(v_diseqSplits_3054_);
lean_inc(v_conflict_x3f_3053_);
lean_inc(v_assignment_3051_);
lean_inc(v_diseqs_3050_);
lean_inc(v_uppers_3049_);
lean_inc(v_lowers_3048_);
lean_inc(v_varMap_3047_);
lean_inc(v_vars_3046_);
lean_inc(v_negFn_3045_);
lean_inc(v_subFn_3044_);
lean_inc(v_homomulFn_x3f_3043_);
lean_inc(v_nsmulFn_x3f_3042_);
lean_inc(v_zsmulFn_x3f_3041_);
lean_inc(v_nsmulFn_3040_);
lean_inc(v_zsmulFn_3039_);
lean_inc(v_addFn_3038_);
lean_inc(v_ltFn_x3f_3037_);
lean_inc(v_leFn_x3f_3036_);
lean_inc(v_one_x3f_3035_);
lean_inc(v_ofNatZero_3034_);
lean_inc(v_zero_3033_);
lean_inc(v_charInst_x3f_3032_);
lean_inc(v_fieldInst_x3f_3031_);
lean_inc(v_orderedRingInst_x3f_3030_);
lean_inc(v_commRingInst_x3f_3029_);
lean_inc(v_ringInst_x3f_3028_);
lean_inc(v_noNatDivInst_x3f_3027_);
lean_inc(v_isLinearInst_x3f_3026_);
lean_inc(v_orderedAddInst_x3f_3025_);
lean_inc(v_isPreorderInst_x3f_3024_);
lean_inc(v_lawfulOrderLTInst_x3f_3023_);
lean_inc(v_ltInst_x3f_3022_);
lean_inc(v_leInst_x3f_3021_);
lean_inc(v_intModuleInst_3020_);
lean_inc(v_u_3019_);
lean_inc(v_type_3018_);
lean_inc(v_ringId_x3f_3017_);
lean_inc(v_id_3016_);
lean_dec(v_v_3015_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3072_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v___x_3062_; lean_object* v_xs_x27_3063_; lean_object* v___x_3064_; lean_object* v___x_3066_; 
v___x_3062_ = lean_box(0);
v_xs_x27_3063_ = lean_array_fset(v_structs_3002_, v___y_2998_, v___x_3062_);
v___x_3064_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(v_val_2999_, v_diseqs_3050_, v_v_3000_);
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 34, v___x_3064_);
v___x_3066_ = v___x_3060_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v_id_3016_);
lean_ctor_set(v_reuseFailAlloc_3071_, 1, v_ringId_x3f_3017_);
lean_ctor_set(v_reuseFailAlloc_3071_, 2, v_type_3018_);
lean_ctor_set(v_reuseFailAlloc_3071_, 3, v_u_3019_);
lean_ctor_set(v_reuseFailAlloc_3071_, 4, v_intModuleInst_3020_);
lean_ctor_set(v_reuseFailAlloc_3071_, 5, v_leInst_x3f_3021_);
lean_ctor_set(v_reuseFailAlloc_3071_, 6, v_ltInst_x3f_3022_);
lean_ctor_set(v_reuseFailAlloc_3071_, 7, v_lawfulOrderLTInst_x3f_3023_);
lean_ctor_set(v_reuseFailAlloc_3071_, 8, v_isPreorderInst_x3f_3024_);
lean_ctor_set(v_reuseFailAlloc_3071_, 9, v_orderedAddInst_x3f_3025_);
lean_ctor_set(v_reuseFailAlloc_3071_, 10, v_isLinearInst_x3f_3026_);
lean_ctor_set(v_reuseFailAlloc_3071_, 11, v_noNatDivInst_x3f_3027_);
lean_ctor_set(v_reuseFailAlloc_3071_, 12, v_ringInst_x3f_3028_);
lean_ctor_set(v_reuseFailAlloc_3071_, 13, v_commRingInst_x3f_3029_);
lean_ctor_set(v_reuseFailAlloc_3071_, 14, v_orderedRingInst_x3f_3030_);
lean_ctor_set(v_reuseFailAlloc_3071_, 15, v_fieldInst_x3f_3031_);
lean_ctor_set(v_reuseFailAlloc_3071_, 16, v_charInst_x3f_3032_);
lean_ctor_set(v_reuseFailAlloc_3071_, 17, v_zero_3033_);
lean_ctor_set(v_reuseFailAlloc_3071_, 18, v_ofNatZero_3034_);
lean_ctor_set(v_reuseFailAlloc_3071_, 19, v_one_x3f_3035_);
lean_ctor_set(v_reuseFailAlloc_3071_, 20, v_leFn_x3f_3036_);
lean_ctor_set(v_reuseFailAlloc_3071_, 21, v_ltFn_x3f_3037_);
lean_ctor_set(v_reuseFailAlloc_3071_, 22, v_addFn_3038_);
lean_ctor_set(v_reuseFailAlloc_3071_, 23, v_zsmulFn_3039_);
lean_ctor_set(v_reuseFailAlloc_3071_, 24, v_nsmulFn_3040_);
lean_ctor_set(v_reuseFailAlloc_3071_, 25, v_zsmulFn_x3f_3041_);
lean_ctor_set(v_reuseFailAlloc_3071_, 26, v_nsmulFn_x3f_3042_);
lean_ctor_set(v_reuseFailAlloc_3071_, 27, v_homomulFn_x3f_3043_);
lean_ctor_set(v_reuseFailAlloc_3071_, 28, v_subFn_3044_);
lean_ctor_set(v_reuseFailAlloc_3071_, 29, v_negFn_3045_);
lean_ctor_set(v_reuseFailAlloc_3071_, 30, v_vars_3046_);
lean_ctor_set(v_reuseFailAlloc_3071_, 31, v_varMap_3047_);
lean_ctor_set(v_reuseFailAlloc_3071_, 32, v_lowers_3048_);
lean_ctor_set(v_reuseFailAlloc_3071_, 33, v_uppers_3049_);
lean_ctor_set(v_reuseFailAlloc_3071_, 34, v___x_3064_);
lean_ctor_set(v_reuseFailAlloc_3071_, 35, v_assignment_3051_);
lean_ctor_set(v_reuseFailAlloc_3071_, 36, v_conflict_x3f_3053_);
lean_ctor_set(v_reuseFailAlloc_3071_, 37, v_diseqSplits_3054_);
lean_ctor_set(v_reuseFailAlloc_3071_, 38, v_elimEqs_3055_);
lean_ctor_set(v_reuseFailAlloc_3071_, 39, v_elimStack_3056_);
lean_ctor_set(v_reuseFailAlloc_3071_, 40, v_occurs_3057_);
lean_ctor_set(v_reuseFailAlloc_3071_, 41, v_ignored_3058_);
lean_ctor_set_uint8(v_reuseFailAlloc_3071_, sizeof(void*)*42, v_caseSplits_3052_);
v___x_3066_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
lean_object* v___x_3067_; lean_object* v___x_3069_; 
v___x_3067_ = lean_array_fset(v_xs_x27_3063_, v___y_2998_, v___x_3066_);
if (v_isShared_3014_ == 0)
{
lean_ctor_set(v___x_3013_, 0, v___x_3067_);
v___x_3069_ = v___x_3013_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v___x_3067_);
lean_ctor_set(v_reuseFailAlloc_3070_, 1, v_typeIdOf_3003_);
lean_ctor_set(v_reuseFailAlloc_3070_, 2, v_exprToStructId_3004_);
lean_ctor_set(v_reuseFailAlloc_3070_, 3, v_exprToStructIdEntries_3005_);
lean_ctor_set(v_reuseFailAlloc_3070_, 4, v_forbiddenNatModules_3006_);
lean_ctor_set(v_reuseFailAlloc_3070_, 5, v_natStructs_3007_);
lean_ctor_set(v_reuseFailAlloc_3070_, 6, v_natTypeIdOf_3008_);
lean_ctor_set(v_reuseFailAlloc_3070_, 7, v_exprToNatStructId_3009_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0___boxed(lean_object* v___y_3082_, lean_object* v_val_3083_, lean_object* v_v_3084_, lean_object* v_s_3085_){
_start:
{
lean_object* v_res_3086_; 
v_res_3086_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0(v___y_3082_, v_val_3083_, v_v_3084_, v_s_3085_);
lean_dec(v_v_3084_);
lean_dec(v___y_3082_);
return v_res_3086_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2(void){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3092_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1));
v___x_3093_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3094_ = l_Lean_Name_append(v___x_3093_, v___x_3092_);
return v___x_3094_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5(void){
_start:
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; 
v___x_3101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_3102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3103_ = l_Lean_Name_append(v___x_3102_, v___x_3101_);
return v___x_3103_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7(void){
_start:
{
lean_object* v_cls_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; 
v_cls_3108_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_3109_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3110_ = l_Lean_Name_append(v___x_3109_, v_cls_3108_);
return v___x_3110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(lean_object* v_c_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_, lean_object* v_a_3120_, lean_object* v_a_3121_, lean_object* v_a_3122_){
_start:
{
lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; lean_object* v___y_3136_; lean_object* v___y_3137_; lean_object* v___y_3138_; lean_object* v___y_3139_; lean_object* v___y_3140_; lean_object* v___y_3168_; lean_object* v___y_3169_; lean_object* v___y_3170_; lean_object* v___y_3171_; lean_object* v___y_3172_; lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v_toCold_3182_; lean_object* v_options_3183_; lean_object* v_inheritedTraceOptions_3184_; uint8_t v_hasTrace_3185_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; 
v_toCold_3182_ = lean_ctor_get(v_a_3121_, 0);
v_options_3183_ = lean_ctor_get(v_toCold_3182_, 2);
v_inheritedTraceOptions_3184_ = lean_ctor_get(v_toCold_3182_, 11);
v_hasTrace_3185_ = lean_ctor_get_uint8(v_options_3183_, sizeof(void*)*1);
if (v_hasTrace_3185_ == 0)
{
v___y_3187_ = v_a_3112_;
v___y_3188_ = v_a_3113_;
v___y_3189_ = v_a_3114_;
v___y_3190_ = v_a_3115_;
v___y_3191_ = v_a_3116_;
v___y_3192_ = v_a_3117_;
v___y_3193_ = v_a_3118_;
v___y_3194_ = v_a_3119_;
v___y_3195_ = v_a_3120_;
v___y_3196_ = v_a_3121_;
v___y_3197_ = v_a_3122_;
goto v___jp_3186_;
}
else
{
lean_object* v_cls_3258_; lean_object* v___x_3259_; uint8_t v___x_3260_; 
v_cls_3258_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_3259_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7);
v___x_3260_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3184_, v_options_3183_, v___x_3259_);
if (v___x_3260_ == 0)
{
v___y_3187_ = v_a_3112_;
v___y_3188_ = v_a_3113_;
v___y_3189_ = v_a_3114_;
v___y_3190_ = v_a_3115_;
v___y_3191_ = v_a_3116_;
v___y_3192_ = v_a_3117_;
v___y_3193_ = v_a_3118_;
v___y_3194_ = v_a_3119_;
v___y_3195_ = v_a_3120_;
v___y_3196_ = v_a_3121_;
v___y_3197_ = v_a_3122_;
goto v___jp_3186_;
}
else
{
lean_object* v___x_3261_; 
v___x_3261_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_3111_, v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_, v_a_3119_, v_a_3120_, v_a_3121_, v_a_3122_);
if (lean_ptr_tag(v___x_3261_) == 0)
{
lean_object* v_a_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; 
v_a_3262_ = lean_ctor_get(v___x_3261_, 0);
lean_inc(v_a_3262_);
lean_dec_ref_known(v___x_3261_, 1);
v___x_3263_ = l_Lean_MessageData_ofExpr(v_a_3262_);
v___x_3264_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_3258_, v___x_3263_, v_a_3119_, v_a_3120_, v_a_3121_, v_a_3122_);
if (lean_ptr_tag(v___x_3264_) == 0)
{
lean_dec_ref_known(v___x_3264_, 1);
v___y_3187_ = v_a_3112_;
v___y_3188_ = v_a_3113_;
v___y_3189_ = v_a_3114_;
v___y_3190_ = v_a_3115_;
v___y_3191_ = v_a_3116_;
v___y_3192_ = v_a_3117_;
v___y_3193_ = v_a_3118_;
v___y_3194_ = v_a_3119_;
v___y_3195_ = v_a_3120_;
v___y_3196_ = v_a_3121_;
v___y_3197_ = v_a_3122_;
goto v___jp_3186_;
}
else
{
lean_dec_ref(v_c_3111_);
return v___x_3264_;
}
}
else
{
lean_object* v_a_3265_; lean_object* v___x_3267_; uint8_t v_isShared_3268_; uint8_t v_isSharedCheck_3272_; 
lean_dec_ref(v_c_3111_);
v_a_3265_ = lean_ctor_get(v___x_3261_, 0);
v_isSharedCheck_3272_ = !lean_is_exclusive(v___x_3261_);
if (v_isSharedCheck_3272_ == 0)
{
v___x_3267_ = v___x_3261_;
v_isShared_3268_ = v_isSharedCheck_3272_;
goto v_resetjp_3266_;
}
else
{
lean_inc(v_a_3265_);
lean_dec(v___x_3261_);
v___x_3267_ = lean_box(0);
v_isShared_3268_ = v_isSharedCheck_3272_;
goto v_resetjp_3266_;
}
v_resetjp_3266_:
{
lean_object* v___x_3270_; 
if (v_isShared_3268_ == 0)
{
v___x_3270_ = v___x_3267_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v_a_3265_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
return v___x_3270_;
}
}
}
}
}
v___jp_3124_:
{
lean_object* v___f_3141_; lean_object* v___x_3142_; 
lean_inc(v___y_3130_);
v___f_3141_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3141_, 0, v___y_3130_);
lean_closure_set(v___f_3141_, 1, v___y_3126_);
lean_closure_set(v___f_3141_, 2, v___y_3125_);
v___x_3142_ = l_Lean_Grind_Linarith_Poly_updateOccs(v___y_3127_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
if (lean_ptr_tag(v___x_3142_) == 0)
{
lean_object* v___x_3143_; lean_object* v___x_3144_; 
lean_dec_ref_known(v___x_3142_, 1);
v___x_3143_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_3144_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3143_, v___f_3141_, v___y_3131_);
if (lean_ptr_tag(v___x_3144_) == 0)
{
lean_object* v___x_3145_; 
lean_dec_ref_known(v___x_3144_, 1);
v___x_3145_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
if (lean_ptr_tag(v___x_3145_) == 0)
{
lean_object* v_a_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3158_; 
v_a_3146_ = lean_ctor_get(v___x_3145_, 0);
v_isSharedCheck_3158_ = !lean_is_exclusive(v___x_3145_);
if (v_isSharedCheck_3158_ == 0)
{
v___x_3148_ = v___x_3145_;
v_isShared_3149_ = v_isSharedCheck_3158_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_a_3146_);
lean_dec(v___x_3145_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3158_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
uint8_t v___x_3150_; uint8_t v___x_3151_; uint8_t v___x_3152_; 
v___x_3150_ = 0;
v___x_3151_ = lean_unbox(v_a_3146_);
lean_dec(v_a_3146_);
v___x_3152_ = l_Lean_instBEqLBool_beq(v___x_3151_, v___x_3150_);
if (v___x_3152_ == 0)
{
lean_object* v___x_3153_; lean_object* v___x_3155_; 
lean_dec(v___y_3128_);
v___x_3153_ = lean_box(0);
if (v_isShared_3149_ == 0)
{
lean_ctor_set(v___x_3148_, 0, v___x_3153_);
v___x_3155_ = v___x_3148_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v___x_3153_);
v___x_3155_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
return v___x_3155_;
}
}
else
{
lean_object* v___x_3157_; 
lean_del_object(v___x_3148_);
v___x_3157_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v___y_3128_, v___y_3130_, v___y_3131_);
return v___x_3157_;
}
}
}
else
{
lean_object* v_a_3159_; lean_object* v___x_3161_; uint8_t v_isShared_3162_; uint8_t v_isSharedCheck_3166_; 
lean_dec(v___y_3128_);
v_a_3159_ = lean_ctor_get(v___x_3145_, 0);
v_isSharedCheck_3166_ = !lean_is_exclusive(v___x_3145_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3161_ = v___x_3145_;
v_isShared_3162_ = v_isSharedCheck_3166_;
goto v_resetjp_3160_;
}
else
{
lean_inc(v_a_3159_);
lean_dec(v___x_3145_);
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
else
{
lean_dec_ref(v___y_3129_);
lean_dec(v___y_3128_);
return v___x_3144_;
}
}
else
{
lean_dec_ref(v___f_3141_);
lean_dec_ref(v___y_3129_);
lean_dec(v___y_3128_);
return v___x_3142_;
}
}
v___jp_3167_:
{
lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3180_, 0, v___y_3168_);
v___x_3181_ = l_Lean_Meta_Grind_Arith_Linear_setInconsistent(v___x_3180_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_);
return v___x_3181_;
}
v___jp_3186_:
{
lean_object* v___x_3198_; 
lean_inc_ref(v___y_3196_);
v___x_3198_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(v_c_3111_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3198_) == 0)
{
lean_object* v_a_3199_; lean_object* v___x_3201_; uint8_t v_isShared_3202_; uint8_t v_isSharedCheck_3249_; 
v_a_3199_ = lean_ctor_get(v___x_3198_, 0);
v_isSharedCheck_3249_ = !lean_is_exclusive(v___x_3198_);
if (v_isSharedCheck_3249_ == 0)
{
v___x_3201_ = v___x_3198_;
v_isShared_3202_ = v_isSharedCheck_3249_;
goto v_resetjp_3200_;
}
else
{
lean_inc(v_a_3199_);
lean_dec(v___x_3198_);
v___x_3201_ = lean_box(0);
v_isShared_3202_ = v_isSharedCheck_3249_;
goto v_resetjp_3200_;
}
v_resetjp_3200_:
{
if (lean_obj_tag(v_a_3199_) == 1)
{
lean_object* v_val_3203_; lean_object* v_p_3204_; 
lean_del_object(v___x_3201_);
v_val_3203_ = lean_ctor_get(v_a_3199_, 0);
lean_inc(v_val_3203_);
lean_dec_ref_known(v_a_3199_, 1);
v_p_3204_ = lean_ctor_get(v_val_3203_, 0);
if (!lean_is_scalar(v_p_3204_))
{
lean_object* v_toCold_3224_; lean_object* v_options_3225_; uint8_t v_hasTrace_3226_; 
lean_inc_ref(v_p_3204_);
v_toCold_3224_ = lean_ctor_get(v___y_3196_, 0);
v_options_3225_ = lean_ctor_get(v_toCold_3224_, 2);
v_hasTrace_3226_ = lean_ctor_get_uint8(v_options_3225_, sizeof(void*)*1);
if (v_hasTrace_3226_ == 0)
{
lean_object* v_v_3227_; 
v_v_3227_ = lean_ctor_get(v_p_3204_, 1);
lean_inc_n(v_v_3227_, 2);
lean_inc(v_val_3203_);
v___y_3125_ = v_v_3227_;
v___y_3126_ = v_val_3203_;
v___y_3127_ = v_p_3204_;
v___y_3128_ = v_v_3227_;
v___y_3129_ = v_val_3203_;
v___y_3130_ = v___y_3187_;
v___y_3131_ = v___y_3188_;
v___y_3132_ = v___y_3189_;
v___y_3133_ = v___y_3190_;
v___y_3134_ = v___y_3191_;
v___y_3135_ = v___y_3192_;
v___y_3136_ = v___y_3193_;
v___y_3137_ = v___y_3194_;
v___y_3138_ = v___y_3195_;
v___y_3139_ = v___y_3196_;
v___y_3140_ = v___y_3197_;
goto v___jp_3124_;
}
else
{
lean_object* v_v_3228_; lean_object* v_inheritedTraceOptions_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; uint8_t v___x_3232_; 
v_v_3228_ = lean_ctor_get(v_p_3204_, 1);
lean_inc(v_v_3228_);
v_inheritedTraceOptions_3229_ = lean_ctor_get(v_toCold_3224_, 11);
v___x_3230_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_3231_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5);
v___x_3232_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3229_, v_options_3225_, v___x_3231_);
if (v___x_3232_ == 0)
{
lean_inc(v_val_3203_);
lean_inc(v_v_3228_);
v___y_3125_ = v_v_3228_;
v___y_3126_ = v_val_3203_;
v___y_3127_ = v_p_3204_;
v___y_3128_ = v_v_3228_;
v___y_3129_ = v_val_3203_;
v___y_3130_ = v___y_3187_;
v___y_3131_ = v___y_3188_;
v___y_3132_ = v___y_3189_;
v___y_3133_ = v___y_3190_;
v___y_3134_ = v___y_3191_;
v___y_3135_ = v___y_3192_;
v___y_3136_ = v___y_3193_;
v___y_3137_ = v___y_3194_;
v___y_3138_ = v___y_3195_;
v___y_3139_ = v___y_3196_;
v___y_3140_ = v___y_3197_;
goto v___jp_3124_;
}
else
{
lean_object* v___x_3233_; 
v___x_3233_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_val_3203_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3233_) == 0)
{
lean_object* v_a_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v_a_3234_ = lean_ctor_get(v___x_3233_, 0);
lean_inc(v_a_3234_);
lean_dec_ref_known(v___x_3233_, 1);
v___x_3235_ = l_Lean_MessageData_ofExpr(v_a_3234_);
v___x_3236_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_3230_, v___x_3235_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3236_) == 0)
{
lean_dec_ref_known(v___x_3236_, 1);
lean_inc(v_val_3203_);
lean_inc(v_v_3228_);
v___y_3125_ = v_v_3228_;
v___y_3126_ = v_val_3203_;
v___y_3127_ = v_p_3204_;
v___y_3128_ = v_v_3228_;
v___y_3129_ = v_val_3203_;
v___y_3130_ = v___y_3187_;
v___y_3131_ = v___y_3188_;
v___y_3132_ = v___y_3189_;
v___y_3133_ = v___y_3190_;
v___y_3134_ = v___y_3191_;
v___y_3135_ = v___y_3192_;
v___y_3136_ = v___y_3193_;
v___y_3137_ = v___y_3194_;
v___y_3138_ = v___y_3195_;
v___y_3139_ = v___y_3196_;
v___y_3140_ = v___y_3197_;
goto v___jp_3124_;
}
else
{
lean_dec(v_v_3228_);
lean_dec_ref_known(v_p_3204_, 3);
lean_dec(v_val_3203_);
return v___x_3236_;
}
}
else
{
lean_object* v_a_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3244_; 
lean_dec(v_v_3228_);
lean_dec_ref_known(v_p_3204_, 3);
lean_dec(v_val_3203_);
v_a_3237_ = lean_ctor_get(v___x_3233_, 0);
v_isSharedCheck_3244_ = !lean_is_exclusive(v___x_3233_);
if (v_isSharedCheck_3244_ == 0)
{
v___x_3239_ = v___x_3233_;
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_a_3237_);
lean_dec(v___x_3233_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v___x_3242_; 
if (v_isShared_3240_ == 0)
{
v___x_3242_ = v___x_3239_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3243_; 
v_reuseFailAlloc_3243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3243_, 0, v_a_3237_);
v___x_3242_ = v_reuseFailAlloc_3243_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
return v___x_3242_;
}
}
}
}
}
}
else
{
lean_object* v_toCold_3205_; lean_object* v_options_3206_; uint8_t v_hasTrace_3207_; 
v_toCold_3205_ = lean_ctor_get(v___y_3196_, 0);
v_options_3206_ = lean_ctor_get(v_toCold_3205_, 2);
v_hasTrace_3207_ = lean_ctor_get_uint8(v_options_3206_, sizeof(void*)*1);
if (v_hasTrace_3207_ == 0)
{
v___y_3168_ = v_val_3203_;
v___y_3169_ = v___y_3187_;
v___y_3170_ = v___y_3188_;
v___y_3171_ = v___y_3189_;
v___y_3172_ = v___y_3190_;
v___y_3173_ = v___y_3191_;
v___y_3174_ = v___y_3192_;
v___y_3175_ = v___y_3193_;
v___y_3176_ = v___y_3194_;
v___y_3177_ = v___y_3195_;
v___y_3178_ = v___y_3196_;
v___y_3179_ = v___y_3197_;
goto v___jp_3167_;
}
else
{
lean_object* v_inheritedTraceOptions_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; uint8_t v___x_3211_; 
v_inheritedTraceOptions_3208_ = lean_ctor_get(v_toCold_3205_, 11);
v___x_3209_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1));
v___x_3210_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2);
v___x_3211_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3208_, v_options_3206_, v___x_3210_);
if (v___x_3211_ == 0)
{
v___y_3168_ = v_val_3203_;
v___y_3169_ = v___y_3187_;
v___y_3170_ = v___y_3188_;
v___y_3171_ = v___y_3189_;
v___y_3172_ = v___y_3190_;
v___y_3173_ = v___y_3191_;
v___y_3174_ = v___y_3192_;
v___y_3175_ = v___y_3193_;
v___y_3176_ = v___y_3194_;
v___y_3177_ = v___y_3195_;
v___y_3178_ = v___y_3196_;
v___y_3179_ = v___y_3197_;
goto v___jp_3167_;
}
else
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_val_3203_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3212_) == 0)
{
lean_object* v_a_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; 
v_a_3213_ = lean_ctor_get(v___x_3212_, 0);
lean_inc(v_a_3213_);
lean_dec_ref_known(v___x_3212_, 1);
v___x_3214_ = l_Lean_MessageData_ofExpr(v_a_3213_);
v___x_3215_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_3209_, v___x_3214_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3215_) == 0)
{
lean_dec_ref_known(v___x_3215_, 1);
v___y_3168_ = v_val_3203_;
v___y_3169_ = v___y_3187_;
v___y_3170_ = v___y_3188_;
v___y_3171_ = v___y_3189_;
v___y_3172_ = v___y_3190_;
v___y_3173_ = v___y_3191_;
v___y_3174_ = v___y_3192_;
v___y_3175_ = v___y_3193_;
v___y_3176_ = v___y_3194_;
v___y_3177_ = v___y_3195_;
v___y_3178_ = v___y_3196_;
v___y_3179_ = v___y_3197_;
goto v___jp_3167_;
}
else
{
lean_dec(v_val_3203_);
return v___x_3215_;
}
}
else
{
lean_object* v_a_3216_; lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3223_; 
lean_dec(v_val_3203_);
v_a_3216_ = lean_ctor_get(v___x_3212_, 0);
v_isSharedCheck_3223_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3223_ == 0)
{
v___x_3218_ = v___x_3212_;
v_isShared_3219_ = v_isSharedCheck_3223_;
goto v_resetjp_3217_;
}
else
{
lean_inc(v_a_3216_);
lean_dec(v___x_3212_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3223_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
lean_object* v___x_3221_; 
if (v_isShared_3219_ == 0)
{
v___x_3221_ = v___x_3218_;
goto v_reusejp_3220_;
}
else
{
lean_object* v_reuseFailAlloc_3222_; 
v_reuseFailAlloc_3222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3222_, 0, v_a_3216_);
v___x_3221_ = v_reuseFailAlloc_3222_;
goto v_reusejp_3220_;
}
v_reusejp_3220_:
{
return v___x_3221_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3245_; lean_object* v___x_3247_; 
lean_dec(v_a_3199_);
v___x_3245_ = lean_box(0);
if (v_isShared_3202_ == 0)
{
lean_ctor_set(v___x_3201_, 0, v___x_3245_);
v___x_3247_ = v___x_3201_;
goto v_reusejp_3246_;
}
else
{
lean_object* v_reuseFailAlloc_3248_; 
v_reuseFailAlloc_3248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3248_, 0, v___x_3245_);
v___x_3247_ = v_reuseFailAlloc_3248_;
goto v_reusejp_3246_;
}
v_reusejp_3246_:
{
return v___x_3247_;
}
}
}
}
else
{
lean_object* v_a_3250_; lean_object* v___x_3252_; uint8_t v_isShared_3253_; uint8_t v_isSharedCheck_3257_; 
v_a_3250_ = lean_ctor_get(v___x_3198_, 0);
v_isSharedCheck_3257_ = !lean_is_exclusive(v___x_3198_);
if (v_isSharedCheck_3257_ == 0)
{
v___x_3252_ = v___x_3198_;
v_isShared_3253_ = v_isSharedCheck_3257_;
goto v_resetjp_3251_;
}
else
{
lean_inc(v_a_3250_);
lean_dec(v___x_3198_);
v___x_3252_ = lean_box(0);
v_isShared_3253_ = v_isSharedCheck_3257_;
goto v_resetjp_3251_;
}
v_resetjp_3251_:
{
lean_object* v___x_3255_; 
if (v_isShared_3253_ == 0)
{
v___x_3255_ = v___x_3252_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v_a_3250_);
v___x_3255_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
return v___x_3255_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___boxed(lean_object* v_c_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_, lean_object* v_a_3283_, lean_object* v_a_3284_, lean_object* v_a_3285_){
_start:
{
lean_object* v_res_3286_; 
v_res_3286_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v_c_3273_, v_a_3274_, v_a_3275_, v_a_3276_, v_a_3277_, v_a_3278_, v_a_3279_, v_a_3280_, v_a_3281_, v_a_3282_, v_a_3283_, v_a_3284_);
lean_dec(v_a_3284_);
lean_dec_ref(v_a_3283_);
lean_dec(v_a_3282_);
lean_dec_ref(v_a_3281_);
lean_dec(v_a_3280_);
lean_dec_ref(v_a_3279_);
lean_dec(v_a_3278_);
lean_dec_ref(v_a_3277_);
lean_dec(v_a_3276_);
lean_dec(v_a_3275_);
lean_dec(v_a_3274_);
return v_res_3286_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_3287_, lean_object* v_as_3288_, size_t v_sz_3289_, size_t v_i_3290_, lean_object* v_b_3291_){
_start:
{
uint8_t v___x_3292_; 
v___x_3292_ = lean_usize_dec_lt(v_i_3290_, v_sz_3289_);
if (v___x_3292_ == 0)
{
return v_b_3291_;
}
else
{
lean_object* v_snd_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3334_; 
v_snd_3293_ = lean_ctor_get(v_b_3291_, 1);
v_isSharedCheck_3334_ = !lean_is_exclusive(v_b_3291_);
if (v_isSharedCheck_3334_ == 0)
{
lean_object* v_unused_3335_; 
v_unused_3335_ = lean_ctor_get(v_b_3291_, 0);
lean_dec(v_unused_3335_);
v___x_3295_ = v_b_3291_;
v_isShared_3296_ = v_isSharedCheck_3334_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_snd_3293_);
lean_dec(v_b_3291_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3334_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v_fst_3297_; lean_object* v_snd_3298_; lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3333_; 
v_fst_3297_ = lean_ctor_get(v_snd_3293_, 0);
v_snd_3298_ = lean_ctor_get(v_snd_3293_, 1);
v_isSharedCheck_3333_ = !lean_is_exclusive(v_snd_3293_);
if (v_isSharedCheck_3333_ == 0)
{
v___x_3300_ = v_snd_3293_;
v_isShared_3301_ = v_isSharedCheck_3333_;
goto v_resetjp_3299_;
}
else
{
lean_inc(v_snd_3298_);
lean_inc(v_fst_3297_);
lean_dec(v_snd_3293_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3333_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
lean_object* v_a_3302_; lean_object* v_p_3303_; lean_object* v___x_3304_; lean_object* v_a_3306_; lean_object* v_b_3313_; lean_object* v___x_3314_; uint8_t v___x_3315_; 
v_a_3302_ = lean_array_uget(v_as_3288_, v_i_3290_);
v_p_3303_ = lean_ctor_get(v_a_3302_, 0);
v___x_3304_ = lean_box(0);
v_b_3313_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3303_, v_x_3287_);
v___x_3314_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3315_ = lean_int_dec_eq(v_b_3313_, v___x_3314_);
if (v___x_3315_ == 0)
{
lean_object* v___x_3317_; 
lean_inc(v_a_3302_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 1, v_a_3302_);
lean_ctor_set(v___x_3295_, 0, v_b_3313_);
v___x_3317_ = v___x_3295_;
goto v_reusejp_3316_;
}
else
{
lean_object* v_reuseFailAlloc_3328_; 
v_reuseFailAlloc_3328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3328_, 0, v_b_3313_);
lean_ctor_set(v_reuseFailAlloc_3328_, 1, v_a_3302_);
v___x_3317_ = v_reuseFailAlloc_3328_;
goto v_reusejp_3316_;
}
v_reusejp_3316_:
{
lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3325_; 
v_isSharedCheck_3325_ = !lean_is_exclusive(v_a_3302_);
if (v_isSharedCheck_3325_ == 0)
{
lean_object* v_unused_3326_; lean_object* v_unused_3327_; 
v_unused_3326_ = lean_ctor_get(v_a_3302_, 1);
lean_dec(v_unused_3326_);
v_unused_3327_ = lean_ctor_get(v_a_3302_, 0);
lean_dec(v_unused_3327_);
v___x_3319_ = v_a_3302_;
v_isShared_3320_ = v_isSharedCheck_3325_;
goto v_resetjp_3318_;
}
else
{
lean_dec(v_a_3302_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3325_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
lean_object* v_todo_3321_; lean_object* v___x_3323_; 
v_todo_3321_ = lean_array_push(v_snd_3298_, v___x_3317_);
if (v_isShared_3320_ == 0)
{
lean_ctor_set(v___x_3319_, 1, v_todo_3321_);
lean_ctor_set(v___x_3319_, 0, v_fst_3297_);
v___x_3323_ = v___x_3319_;
goto v_reusejp_3322_;
}
else
{
lean_object* v_reuseFailAlloc_3324_; 
v_reuseFailAlloc_3324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3324_, 0, v_fst_3297_);
lean_ctor_set(v_reuseFailAlloc_3324_, 1, v_todo_3321_);
v___x_3323_ = v_reuseFailAlloc_3324_;
goto v_reusejp_3322_;
}
v_reusejp_3322_:
{
v_a_3306_ = v___x_3323_;
goto v___jp_3305_;
}
}
}
}
else
{
lean_object* v_cs_x27_3329_; lean_object* v___x_3331_; 
lean_dec(v_b_3313_);
v_cs_x27_3329_ = l_Lean_PersistentArray_push___redArg(v_fst_3297_, v_a_3302_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 1, v_snd_3298_);
lean_ctor_set(v___x_3295_, 0, v_cs_x27_3329_);
v___x_3331_ = v___x_3295_;
goto v_reusejp_3330_;
}
else
{
lean_object* v_reuseFailAlloc_3332_; 
v_reuseFailAlloc_3332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3332_, 0, v_cs_x27_3329_);
lean_ctor_set(v_reuseFailAlloc_3332_, 1, v_snd_3298_);
v___x_3331_ = v_reuseFailAlloc_3332_;
goto v_reusejp_3330_;
}
v_reusejp_3330_:
{
v_a_3306_ = v___x_3331_;
goto v___jp_3305_;
}
}
v___jp_3305_:
{
lean_object* v___x_3308_; 
if (v_isShared_3301_ == 0)
{
lean_ctor_set(v___x_3300_, 1, v_a_3306_);
lean_ctor_set(v___x_3300_, 0, v___x_3304_);
v___x_3308_ = v___x_3300_;
goto v_reusejp_3307_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v___x_3304_);
lean_ctor_set(v_reuseFailAlloc_3312_, 1, v_a_3306_);
v___x_3308_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3307_;
}
v_reusejp_3307_:
{
size_t v___x_3309_; size_t v___x_3310_; 
v___x_3309_ = ((size_t)1ULL);
v___x_3310_ = lean_usize_add(v_i_3290_, v___x_3309_);
v_i_3290_ = v___x_3310_;
v_b_3291_ = v___x_3308_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_x_3336_, lean_object* v_as_3337_, lean_object* v_sz_3338_, lean_object* v_i_3339_, lean_object* v_b_3340_){
_start:
{
size_t v_sz_boxed_3341_; size_t v_i_boxed_3342_; lean_object* v_res_3343_; 
v_sz_boxed_3341_ = lean_unbox_usize(v_sz_3338_);
lean_dec(v_sz_3338_);
v_i_boxed_3342_ = lean_unbox_usize(v_i_3339_);
lean_dec(v_i_3339_);
v_res_3343_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(v_x_3336_, v_as_3337_, v_sz_boxed_3341_, v_i_boxed_3342_, v_b_3340_);
lean_dec_ref(v_as_3337_);
lean_dec(v_x_3336_);
return v_res_3343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(lean_object* v_x_3344_, lean_object* v_as_3345_, size_t v_sz_3346_, size_t v_i_3347_, lean_object* v_b_3348_){
_start:
{
uint8_t v___x_3349_; 
v___x_3349_ = lean_usize_dec_lt(v_i_3347_, v_sz_3346_);
if (v___x_3349_ == 0)
{
return v_b_3348_;
}
else
{
lean_object* v_snd_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3391_; 
v_snd_3350_ = lean_ctor_get(v_b_3348_, 1);
v_isSharedCheck_3391_ = !lean_is_exclusive(v_b_3348_);
if (v_isSharedCheck_3391_ == 0)
{
lean_object* v_unused_3392_; 
v_unused_3392_ = lean_ctor_get(v_b_3348_, 0);
lean_dec(v_unused_3392_);
v___x_3352_ = v_b_3348_;
v_isShared_3353_ = v_isSharedCheck_3391_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_snd_3350_);
lean_dec(v_b_3348_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3391_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
lean_object* v_fst_3354_; lean_object* v_snd_3355_; lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3390_; 
v_fst_3354_ = lean_ctor_get(v_snd_3350_, 0);
v_snd_3355_ = lean_ctor_get(v_snd_3350_, 1);
v_isSharedCheck_3390_ = !lean_is_exclusive(v_snd_3350_);
if (v_isSharedCheck_3390_ == 0)
{
v___x_3357_ = v_snd_3350_;
v_isShared_3358_ = v_isSharedCheck_3390_;
goto v_resetjp_3356_;
}
else
{
lean_inc(v_snd_3355_);
lean_inc(v_fst_3354_);
lean_dec(v_snd_3350_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3390_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v_a_3359_; lean_object* v_p_3360_; lean_object* v___x_3361_; lean_object* v_a_3363_; lean_object* v_b_3370_; lean_object* v___x_3371_; uint8_t v___x_3372_; 
v_a_3359_ = lean_array_uget(v_as_3345_, v_i_3347_);
v_p_3360_ = lean_ctor_get(v_a_3359_, 0);
v___x_3361_ = lean_box(0);
v_b_3370_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3360_, v_x_3344_);
v___x_3371_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3372_ = lean_int_dec_eq(v_b_3370_, v___x_3371_);
if (v___x_3372_ == 0)
{
lean_object* v___x_3374_; 
lean_inc(v_a_3359_);
if (v_isShared_3353_ == 0)
{
lean_ctor_set(v___x_3352_, 1, v_a_3359_);
lean_ctor_set(v___x_3352_, 0, v_b_3370_);
v___x_3374_ = v___x_3352_;
goto v_reusejp_3373_;
}
else
{
lean_object* v_reuseFailAlloc_3385_; 
v_reuseFailAlloc_3385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3385_, 0, v_b_3370_);
lean_ctor_set(v_reuseFailAlloc_3385_, 1, v_a_3359_);
v___x_3374_ = v_reuseFailAlloc_3385_;
goto v_reusejp_3373_;
}
v_reusejp_3373_:
{
lean_object* v___x_3376_; uint8_t v_isShared_3377_; uint8_t v_isSharedCheck_3382_; 
v_isSharedCheck_3382_ = !lean_is_exclusive(v_a_3359_);
if (v_isSharedCheck_3382_ == 0)
{
lean_object* v_unused_3383_; lean_object* v_unused_3384_; 
v_unused_3383_ = lean_ctor_get(v_a_3359_, 1);
lean_dec(v_unused_3383_);
v_unused_3384_ = lean_ctor_get(v_a_3359_, 0);
lean_dec(v_unused_3384_);
v___x_3376_ = v_a_3359_;
v_isShared_3377_ = v_isSharedCheck_3382_;
goto v_resetjp_3375_;
}
else
{
lean_dec(v_a_3359_);
v___x_3376_ = lean_box(0);
v_isShared_3377_ = v_isSharedCheck_3382_;
goto v_resetjp_3375_;
}
v_resetjp_3375_:
{
lean_object* v_todo_3378_; lean_object* v___x_3380_; 
v_todo_3378_ = lean_array_push(v_snd_3355_, v___x_3374_);
if (v_isShared_3377_ == 0)
{
lean_ctor_set(v___x_3376_, 1, v_todo_3378_);
lean_ctor_set(v___x_3376_, 0, v_fst_3354_);
v___x_3380_ = v___x_3376_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v_fst_3354_);
lean_ctor_set(v_reuseFailAlloc_3381_, 1, v_todo_3378_);
v___x_3380_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
v_a_3363_ = v___x_3380_;
goto v___jp_3362_;
}
}
}
}
else
{
lean_object* v_cs_x27_3386_; lean_object* v___x_3388_; 
lean_dec(v_b_3370_);
v_cs_x27_3386_ = l_Lean_PersistentArray_push___redArg(v_fst_3354_, v_a_3359_);
if (v_isShared_3353_ == 0)
{
lean_ctor_set(v___x_3352_, 1, v_snd_3355_);
lean_ctor_set(v___x_3352_, 0, v_cs_x27_3386_);
v___x_3388_ = v___x_3352_;
goto v_reusejp_3387_;
}
else
{
lean_object* v_reuseFailAlloc_3389_; 
v_reuseFailAlloc_3389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3389_, 0, v_cs_x27_3386_);
lean_ctor_set(v_reuseFailAlloc_3389_, 1, v_snd_3355_);
v___x_3388_ = v_reuseFailAlloc_3389_;
goto v_reusejp_3387_;
}
v_reusejp_3387_:
{
v_a_3363_ = v___x_3388_;
goto v___jp_3362_;
}
}
v___jp_3362_:
{
lean_object* v___x_3365_; 
if (v_isShared_3358_ == 0)
{
lean_ctor_set(v___x_3357_, 1, v_a_3363_);
lean_ctor_set(v___x_3357_, 0, v___x_3361_);
v___x_3365_ = v___x_3357_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3369_; 
v_reuseFailAlloc_3369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3369_, 0, v___x_3361_);
lean_ctor_set(v_reuseFailAlloc_3369_, 1, v_a_3363_);
v___x_3365_ = v_reuseFailAlloc_3369_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
size_t v___x_3366_; size_t v___x_3367_; lean_object* v___x_3368_; 
v___x_3366_ = ((size_t)1ULL);
v___x_3367_ = lean_usize_add(v_i_3347_, v___x_3366_);
v___x_3368_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(v_x_3344_, v_as_3345_, v_sz_3346_, v___x_3367_, v___x_3365_);
return v___x_3368_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2___boxed(lean_object* v_x_3393_, lean_object* v_as_3394_, lean_object* v_sz_3395_, lean_object* v_i_3396_, lean_object* v_b_3397_){
_start:
{
size_t v_sz_boxed_3398_; size_t v_i_boxed_3399_; lean_object* v_res_3400_; 
v_sz_boxed_3398_ = lean_unbox_usize(v_sz_3395_);
lean_dec(v_sz_3395_);
v_i_boxed_3399_ = lean_unbox_usize(v_i_3396_);
lean_dec(v_i_3396_);
v_res_3400_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(v_x_3393_, v_as_3394_, v_sz_boxed_3398_, v_i_boxed_3399_, v_b_3397_);
lean_dec_ref(v_as_3394_);
lean_dec(v_x_3393_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_x_3401_, lean_object* v_as_3402_, size_t v_sz_3403_, size_t v_i_3404_, lean_object* v_b_3405_){
_start:
{
uint8_t v___x_3406_; 
v___x_3406_ = lean_usize_dec_lt(v_i_3404_, v_sz_3403_);
if (v___x_3406_ == 0)
{
return v_b_3405_;
}
else
{
lean_object* v_snd_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3448_; 
v_snd_3407_ = lean_ctor_get(v_b_3405_, 1);
v_isSharedCheck_3448_ = !lean_is_exclusive(v_b_3405_);
if (v_isSharedCheck_3448_ == 0)
{
lean_object* v_unused_3449_; 
v_unused_3449_ = lean_ctor_get(v_b_3405_, 0);
lean_dec(v_unused_3449_);
v___x_3409_ = v_b_3405_;
v_isShared_3410_ = v_isSharedCheck_3448_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_snd_3407_);
lean_dec(v_b_3405_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3448_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v_fst_3411_; lean_object* v_snd_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3447_; 
v_fst_3411_ = lean_ctor_get(v_snd_3407_, 0);
v_snd_3412_ = lean_ctor_get(v_snd_3407_, 1);
v_isSharedCheck_3447_ = !lean_is_exclusive(v_snd_3407_);
if (v_isSharedCheck_3447_ == 0)
{
v___x_3414_ = v_snd_3407_;
v_isShared_3415_ = v_isSharedCheck_3447_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_snd_3412_);
lean_inc(v_fst_3411_);
lean_dec(v_snd_3407_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3447_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v_a_3416_; lean_object* v_p_3417_; lean_object* v___x_3418_; lean_object* v_a_3420_; lean_object* v_b_3427_; lean_object* v___x_3428_; uint8_t v___x_3429_; 
v_a_3416_ = lean_array_uget(v_as_3402_, v_i_3404_);
v_p_3417_ = lean_ctor_get(v_a_3416_, 0);
v___x_3418_ = lean_box(0);
v_b_3427_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3417_, v_x_3401_);
v___x_3428_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3429_ = lean_int_dec_eq(v_b_3427_, v___x_3428_);
if (v___x_3429_ == 0)
{
lean_object* v___x_3431_; 
lean_inc(v_a_3416_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 1, v_a_3416_);
lean_ctor_set(v___x_3409_, 0, v_b_3427_);
v___x_3431_ = v___x_3409_;
goto v_reusejp_3430_;
}
else
{
lean_object* v_reuseFailAlloc_3442_; 
v_reuseFailAlloc_3442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3442_, 0, v_b_3427_);
lean_ctor_set(v_reuseFailAlloc_3442_, 1, v_a_3416_);
v___x_3431_ = v_reuseFailAlloc_3442_;
goto v_reusejp_3430_;
}
v_reusejp_3430_:
{
lean_object* v___x_3433_; uint8_t v_isShared_3434_; uint8_t v_isSharedCheck_3439_; 
v_isSharedCheck_3439_ = !lean_is_exclusive(v_a_3416_);
if (v_isSharedCheck_3439_ == 0)
{
lean_object* v_unused_3440_; lean_object* v_unused_3441_; 
v_unused_3440_ = lean_ctor_get(v_a_3416_, 1);
lean_dec(v_unused_3440_);
v_unused_3441_ = lean_ctor_get(v_a_3416_, 0);
lean_dec(v_unused_3441_);
v___x_3433_ = v_a_3416_;
v_isShared_3434_ = v_isSharedCheck_3439_;
goto v_resetjp_3432_;
}
else
{
lean_dec(v_a_3416_);
v___x_3433_ = lean_box(0);
v_isShared_3434_ = v_isSharedCheck_3439_;
goto v_resetjp_3432_;
}
v_resetjp_3432_:
{
lean_object* v_todo_3435_; lean_object* v___x_3437_; 
v_todo_3435_ = lean_array_push(v_snd_3412_, v___x_3431_);
if (v_isShared_3434_ == 0)
{
lean_ctor_set(v___x_3433_, 1, v_todo_3435_);
lean_ctor_set(v___x_3433_, 0, v_fst_3411_);
v___x_3437_ = v___x_3433_;
goto v_reusejp_3436_;
}
else
{
lean_object* v_reuseFailAlloc_3438_; 
v_reuseFailAlloc_3438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3438_, 0, v_fst_3411_);
lean_ctor_set(v_reuseFailAlloc_3438_, 1, v_todo_3435_);
v___x_3437_ = v_reuseFailAlloc_3438_;
goto v_reusejp_3436_;
}
v_reusejp_3436_:
{
v_a_3420_ = v___x_3437_;
goto v___jp_3419_;
}
}
}
}
else
{
lean_object* v_cs_x27_3443_; lean_object* v___x_3445_; 
lean_dec(v_b_3427_);
v_cs_x27_3443_ = l_Lean_PersistentArray_push___redArg(v_fst_3411_, v_a_3416_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 1, v_snd_3412_);
lean_ctor_set(v___x_3409_, 0, v_cs_x27_3443_);
v___x_3445_ = v___x_3409_;
goto v_reusejp_3444_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v_cs_x27_3443_);
lean_ctor_set(v_reuseFailAlloc_3446_, 1, v_snd_3412_);
v___x_3445_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3444_;
}
v_reusejp_3444_:
{
v_a_3420_ = v___x_3445_;
goto v___jp_3419_;
}
}
v___jp_3419_:
{
lean_object* v___x_3422_; 
if (v_isShared_3415_ == 0)
{
lean_ctor_set(v___x_3414_, 1, v_a_3420_);
lean_ctor_set(v___x_3414_, 0, v___x_3418_);
v___x_3422_ = v___x_3414_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v___x_3418_);
lean_ctor_set(v_reuseFailAlloc_3426_, 1, v_a_3420_);
v___x_3422_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
size_t v___x_3423_; size_t v___x_3424_; 
v___x_3423_ = ((size_t)1ULL);
v___x_3424_ = lean_usize_add(v_i_3404_, v___x_3423_);
v_i_3404_ = v___x_3424_;
v_b_3405_ = v___x_3422_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_x_3450_, lean_object* v_as_3451_, lean_object* v_sz_3452_, lean_object* v_i_3453_, lean_object* v_b_3454_){
_start:
{
size_t v_sz_boxed_3455_; size_t v_i_boxed_3456_; lean_object* v_res_3457_; 
v_sz_boxed_3455_ = lean_unbox_usize(v_sz_3452_);
lean_dec(v_sz_3452_);
v_i_boxed_3456_ = lean_unbox_usize(v_i_3453_);
lean_dec(v_i_3453_);
v_res_3457_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_3450_, v_as_3451_, v_sz_boxed_3455_, v_i_boxed_3456_, v_b_3454_);
lean_dec_ref(v_as_3451_);
lean_dec(v_x_3450_);
return v_res_3457_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_3458_, lean_object* v_as_3459_, size_t v_sz_3460_, size_t v_i_3461_, lean_object* v_b_3462_){
_start:
{
uint8_t v___x_3463_; 
v___x_3463_ = lean_usize_dec_lt(v_i_3461_, v_sz_3460_);
if (v___x_3463_ == 0)
{
return v_b_3462_;
}
else
{
lean_object* v_snd_3464_; lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3505_; 
v_snd_3464_ = lean_ctor_get(v_b_3462_, 1);
v_isSharedCheck_3505_ = !lean_is_exclusive(v_b_3462_);
if (v_isSharedCheck_3505_ == 0)
{
lean_object* v_unused_3506_; 
v_unused_3506_ = lean_ctor_get(v_b_3462_, 0);
lean_dec(v_unused_3506_);
v___x_3466_ = v_b_3462_;
v_isShared_3467_ = v_isSharedCheck_3505_;
goto v_resetjp_3465_;
}
else
{
lean_inc(v_snd_3464_);
lean_dec(v_b_3462_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3505_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v_fst_3468_; lean_object* v_snd_3469_; lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3504_; 
v_fst_3468_ = lean_ctor_get(v_snd_3464_, 0);
v_snd_3469_ = lean_ctor_get(v_snd_3464_, 1);
v_isSharedCheck_3504_ = !lean_is_exclusive(v_snd_3464_);
if (v_isSharedCheck_3504_ == 0)
{
v___x_3471_ = v_snd_3464_;
v_isShared_3472_ = v_isSharedCheck_3504_;
goto v_resetjp_3470_;
}
else
{
lean_inc(v_snd_3469_);
lean_inc(v_fst_3468_);
lean_dec(v_snd_3464_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3504_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
lean_object* v_a_3473_; lean_object* v_p_3474_; lean_object* v___x_3475_; lean_object* v_a_3477_; lean_object* v_b_3484_; lean_object* v___x_3485_; uint8_t v___x_3486_; 
v_a_3473_ = lean_array_uget(v_as_3459_, v_i_3461_);
v_p_3474_ = lean_ctor_get(v_a_3473_, 0);
v___x_3475_ = lean_box(0);
v_b_3484_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3474_, v_x_3458_);
v___x_3485_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3486_ = lean_int_dec_eq(v_b_3484_, v___x_3485_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3488_; 
lean_inc(v_a_3473_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 1, v_a_3473_);
lean_ctor_set(v___x_3466_, 0, v_b_3484_);
v___x_3488_ = v___x_3466_;
goto v_reusejp_3487_;
}
else
{
lean_object* v_reuseFailAlloc_3499_; 
v_reuseFailAlloc_3499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3499_, 0, v_b_3484_);
lean_ctor_set(v_reuseFailAlloc_3499_, 1, v_a_3473_);
v___x_3488_ = v_reuseFailAlloc_3499_;
goto v_reusejp_3487_;
}
v_reusejp_3487_:
{
lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3496_; 
v_isSharedCheck_3496_ = !lean_is_exclusive(v_a_3473_);
if (v_isSharedCheck_3496_ == 0)
{
lean_object* v_unused_3497_; lean_object* v_unused_3498_; 
v_unused_3497_ = lean_ctor_get(v_a_3473_, 1);
lean_dec(v_unused_3497_);
v_unused_3498_ = lean_ctor_get(v_a_3473_, 0);
lean_dec(v_unused_3498_);
v___x_3490_ = v_a_3473_;
v_isShared_3491_ = v_isSharedCheck_3496_;
goto v_resetjp_3489_;
}
else
{
lean_dec(v_a_3473_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3496_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v_todo_3492_; lean_object* v___x_3494_; 
v_todo_3492_ = lean_array_push(v_snd_3469_, v___x_3488_);
if (v_isShared_3491_ == 0)
{
lean_ctor_set(v___x_3490_, 1, v_todo_3492_);
lean_ctor_set(v___x_3490_, 0, v_fst_3468_);
v___x_3494_ = v___x_3490_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3495_; 
v_reuseFailAlloc_3495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3495_, 0, v_fst_3468_);
lean_ctor_set(v_reuseFailAlloc_3495_, 1, v_todo_3492_);
v___x_3494_ = v_reuseFailAlloc_3495_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
v_a_3477_ = v___x_3494_;
goto v___jp_3476_;
}
}
}
}
else
{
lean_object* v_cs_x27_3500_; lean_object* v___x_3502_; 
lean_dec(v_b_3484_);
v_cs_x27_3500_ = l_Lean_PersistentArray_push___redArg(v_fst_3468_, v_a_3473_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 1, v_snd_3469_);
lean_ctor_set(v___x_3466_, 0, v_cs_x27_3500_);
v___x_3502_ = v___x_3466_;
goto v_reusejp_3501_;
}
else
{
lean_object* v_reuseFailAlloc_3503_; 
v_reuseFailAlloc_3503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3503_, 0, v_cs_x27_3500_);
lean_ctor_set(v_reuseFailAlloc_3503_, 1, v_snd_3469_);
v___x_3502_ = v_reuseFailAlloc_3503_;
goto v_reusejp_3501_;
}
v_reusejp_3501_:
{
v_a_3477_ = v___x_3502_;
goto v___jp_3476_;
}
}
v___jp_3476_:
{
lean_object* v___x_3479_; 
if (v_isShared_3472_ == 0)
{
lean_ctor_set(v___x_3471_, 1, v_a_3477_);
lean_ctor_set(v___x_3471_, 0, v___x_3475_);
v___x_3479_ = v___x_3471_;
goto v_reusejp_3478_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v___x_3475_);
lean_ctor_set(v_reuseFailAlloc_3483_, 1, v_a_3477_);
v___x_3479_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3478_;
}
v_reusejp_3478_:
{
size_t v___x_3480_; size_t v___x_3481_; lean_object* v___x_3482_; 
v___x_3480_ = ((size_t)1ULL);
v___x_3481_ = lean_usize_add(v_i_3461_, v___x_3480_);
v___x_3482_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_3458_, v_as_3459_, v_sz_3460_, v___x_3481_, v___x_3479_);
return v___x_3482_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_3507_, lean_object* v_as_3508_, lean_object* v_sz_3509_, lean_object* v_i_3510_, lean_object* v_b_3511_){
_start:
{
size_t v_sz_boxed_3512_; size_t v_i_boxed_3513_; lean_object* v_res_3514_; 
v_sz_boxed_3512_ = lean_unbox_usize(v_sz_3509_);
lean_dec(v_sz_3509_);
v_i_boxed_3513_ = lean_unbox_usize(v_i_3510_);
lean_dec(v_i_3510_);
v_res_3514_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(v_x_3507_, v_as_3508_, v_sz_boxed_3512_, v_i_boxed_3513_, v_b_3511_);
lean_dec_ref(v_as_3508_);
lean_dec(v_x_3507_);
return v_res_3514_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(lean_object* v_init_3515_, lean_object* v_x_3516_, lean_object* v_n_3517_, lean_object* v_b_3518_){
_start:
{
if (lean_ptr_tag(v_n_3517_) == 0)
{
lean_object* v_cs_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; size_t v_sz_3522_; size_t v___x_3523_; lean_object* v___x_3524_; lean_object* v_fst_3525_; 
v_cs_3519_ = lean_ctor_get(v_n_3517_, 0);
v___x_3520_ = lean_box(0);
v___x_3521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3521_, 0, v___x_3520_);
lean_ctor_set(v___x_3521_, 1, v_b_3518_);
v_sz_3522_ = lean_array_size(v_cs_3519_);
v___x_3523_ = ((size_t)0ULL);
v___x_3524_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(v_init_3515_, v_x_3516_, v_cs_3519_, v_sz_3522_, v___x_3523_, v___x_3521_);
v_fst_3525_ = lean_ctor_get(v___x_3524_, 0);
if (!lean_is_scalar(v_fst_3525_))
{
lean_object* v_val_3528_; 
lean_inc_ref(v_fst_3525_);
lean_dec_ref(v___x_3524_);
v_val_3528_ = lean_ctor_get(v_fst_3525_, 0);
lean_inc(v_val_3528_);
lean_dec_ref_known(v_fst_3525_, 1);
return v_val_3528_;
}
else
{
lean_object* v_snd_3526_; lean_object* v___x_3527_; 
v_snd_3526_ = lean_ctor_get(v___x_3524_, 1);
lean_inc(v_snd_3526_);
lean_dec_ref(v___x_3524_);
v___x_3527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3527_, 0, v_snd_3526_);
return v___x_3527_;
}
}
else
{
lean_object* v_vs_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; size_t v_sz_3532_; size_t v___x_3533_; lean_object* v___x_3534_; lean_object* v_fst_3535_; 
v_vs_3529_ = lean_ctor_get(v_n_3517_, 0);
v___x_3530_ = lean_box(0);
v___x_3531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3531_, 0, v___x_3530_);
lean_ctor_set(v___x_3531_, 1, v_b_3518_);
v_sz_3532_ = lean_array_size(v_vs_3529_);
v___x_3533_ = ((size_t)0ULL);
v___x_3534_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(v_x_3516_, v_vs_3529_, v_sz_3532_, v___x_3533_, v___x_3531_);
v_fst_3535_ = lean_ctor_get(v___x_3534_, 0);
if (!lean_is_scalar(v_fst_3535_))
{
lean_object* v_val_3538_; 
lean_inc_ref(v_fst_3535_);
lean_dec_ref(v___x_3534_);
v_val_3538_ = lean_ctor_get(v_fst_3535_, 0);
lean_inc(v_val_3538_);
lean_dec_ref_known(v_fst_3535_, 1);
return v_val_3538_;
}
else
{
lean_object* v_snd_3536_; lean_object* v___x_3537_; 
v_snd_3536_ = lean_ctor_get(v___x_3534_, 1);
lean_inc(v_snd_3536_);
lean_dec_ref(v___x_3534_);
v___x_3537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3537_, 0, v_snd_3536_);
return v___x_3537_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(lean_object* v_init_3539_, lean_object* v_x_3540_, lean_object* v_as_3541_, size_t v_sz_3542_, size_t v_i_3543_, lean_object* v_b_3544_){
_start:
{
uint8_t v___x_3545_; 
v___x_3545_ = lean_usize_dec_lt(v_i_3543_, v_sz_3542_);
if (v___x_3545_ == 0)
{
return v_b_3544_;
}
else
{
lean_object* v_snd_3546_; lean_object* v___x_3548_; uint8_t v_isShared_3549_; uint8_t v_isSharedCheck_3564_; 
v_snd_3546_ = lean_ctor_get(v_b_3544_, 1);
v_isSharedCheck_3564_ = !lean_is_exclusive(v_b_3544_);
if (v_isSharedCheck_3564_ == 0)
{
lean_object* v_unused_3565_; 
v_unused_3565_ = lean_ctor_get(v_b_3544_, 0);
lean_dec(v_unused_3565_);
v___x_3548_ = v_b_3544_;
v_isShared_3549_ = v_isSharedCheck_3564_;
goto v_resetjp_3547_;
}
else
{
lean_inc(v_snd_3546_);
lean_dec(v_b_3544_);
v___x_3548_ = lean_box(0);
v_isShared_3549_ = v_isSharedCheck_3564_;
goto v_resetjp_3547_;
}
v_resetjp_3547_:
{
lean_object* v_a_3550_; lean_object* v___x_3551_; 
v_a_3550_ = lean_array_uget_borrowed(v_as_3541_, v_i_3543_);
lean_inc(v_snd_3546_);
v___x_3551_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_3539_, v_x_3540_, v_a_3550_, v_snd_3546_);
if (lean_ptr_tag(v___x_3551_) == 0)
{
lean_object* v___x_3552_; lean_object* v___x_3554_; 
v___x_3552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3552_, 0, v___x_3551_);
if (v_isShared_3549_ == 0)
{
lean_ctor_set(v___x_3548_, 0, v___x_3552_);
v___x_3554_ = v___x_3548_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v___x_3552_);
lean_ctor_set(v_reuseFailAlloc_3555_, 1, v_snd_3546_);
v___x_3554_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
return v___x_3554_;
}
}
else
{
lean_object* v_a_3556_; lean_object* v___x_3557_; lean_object* v___x_3559_; 
lean_dec(v_snd_3546_);
v_a_3556_ = lean_ctor_get(v___x_3551_, 0);
lean_inc(v_a_3556_);
lean_dec_ref_known(v___x_3551_, 1);
v___x_3557_ = lean_box(0);
if (v_isShared_3549_ == 0)
{
lean_ctor_set(v___x_3548_, 1, v_a_3556_);
lean_ctor_set(v___x_3548_, 0, v___x_3557_);
v___x_3559_ = v___x_3548_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v___x_3557_);
lean_ctor_set(v_reuseFailAlloc_3563_, 1, v_a_3556_);
v___x_3559_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
size_t v___x_3560_; size_t v___x_3561_; 
v___x_3560_ = ((size_t)1ULL);
v___x_3561_ = lean_usize_add(v_i_3543_, v___x_3560_);
v_i_3543_ = v___x_3561_;
v_b_3544_ = v___x_3559_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_init_3566_, lean_object* v_x_3567_, lean_object* v_as_3568_, lean_object* v_sz_3569_, lean_object* v_i_3570_, lean_object* v_b_3571_){
_start:
{
size_t v_sz_boxed_3572_; size_t v_i_boxed_3573_; lean_object* v_res_3574_; 
v_sz_boxed_3572_ = lean_unbox_usize(v_sz_3569_);
lean_dec(v_sz_3569_);
v_i_boxed_3573_ = lean_unbox_usize(v_i_3570_);
lean_dec(v_i_3570_);
v_res_3574_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(v_init_3566_, v_x_3567_, v_as_3568_, v_sz_boxed_3572_, v_i_boxed_3573_, v_b_3571_);
lean_dec_ref(v_as_3568_);
lean_dec(v_x_3567_);
lean_dec_ref(v_init_3566_);
return v_res_3574_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1___boxed(lean_object* v_init_3575_, lean_object* v_x_3576_, lean_object* v_n_3577_, lean_object* v_b_3578_){
_start:
{
lean_object* v_res_3579_; 
v_res_3579_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_3575_, v_x_3576_, v_n_3577_, v_b_3578_);
lean_dec_ref(v_n_3577_);
lean_dec(v_x_3576_);
lean_dec_ref(v_init_3575_);
return v_res_3579_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(lean_object* v_x_3580_, lean_object* v_t_3581_, lean_object* v_init_3582_){
_start:
{
lean_object* v_root_3583_; lean_object* v_tail_3584_; lean_object* v___x_3585_; 
v_root_3583_ = lean_ctor_get(v_t_3581_, 0);
v_tail_3584_ = lean_ctor_get(v_t_3581_, 1);
lean_inc_ref(v_init_3582_);
v___x_3585_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_3582_, v_x_3580_, v_root_3583_, v_init_3582_);
lean_dec_ref(v_init_3582_);
if (lean_ptr_tag(v___x_3585_) == 0)
{
lean_object* v_a_3586_; 
v_a_3586_ = lean_ctor_get(v___x_3585_, 0);
lean_inc(v_a_3586_);
lean_dec_ref_known(v___x_3585_, 1);
return v_a_3586_;
}
else
{
lean_object* v_a_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; size_t v_sz_3590_; size_t v___x_3591_; lean_object* v___x_3592_; lean_object* v_fst_3593_; 
v_a_3587_ = lean_ctor_get(v___x_3585_, 0);
lean_inc(v_a_3587_);
lean_dec_ref_known(v___x_3585_, 1);
v___x_3588_ = lean_box(0);
v___x_3589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3589_, 0, v___x_3588_);
lean_ctor_set(v___x_3589_, 1, v_a_3587_);
v_sz_3590_ = lean_array_size(v_tail_3584_);
v___x_3591_ = ((size_t)0ULL);
v___x_3592_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(v_x_3580_, v_tail_3584_, v_sz_3590_, v___x_3591_, v___x_3589_);
v_fst_3593_ = lean_ctor_get(v___x_3592_, 0);
if (!lean_is_scalar(v_fst_3593_))
{
lean_object* v_val_3595_; 
lean_inc_ref(v_fst_3593_);
lean_dec_ref(v___x_3592_);
v_val_3595_ = lean_ctor_get(v_fst_3593_, 0);
lean_inc(v_val_3595_);
lean_dec_ref_known(v_fst_3593_, 1);
return v_val_3595_;
}
else
{
lean_object* v_snd_3594_; 
v_snd_3594_ = lean_ctor_get(v___x_3592_, 1);
lean_inc(v_snd_3594_);
lean_dec_ref(v___x_3592_);
return v_snd_3594_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0___boxed(lean_object* v_x_3596_, lean_object* v_t_3597_, lean_object* v_init_3598_){
_start:
{
lean_object* v_res_3599_; 
v_res_3599_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(v_x_3596_, v_t_3597_, v_init_3598_);
lean_dec_ref(v_t_3597_);
lean_dec(v_x_3596_);
return v_res_3599_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
v___x_3600_ = lean_unsigned_to_nat(32u);
v___x_3601_ = lean_mk_empty_array_with_capacity(v___x_3600_);
v___x_3602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3602_, 0, v___x_3601_);
return v___x_3602_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1(void){
_start:
{
size_t v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v_cs_x27_3608_; 
v___x_3603_ = ((size_t)5ULL);
v___x_3604_ = lean_unsigned_to_nat(0u);
v___x_3605_ = lean_unsigned_to_nat(32u);
v___x_3606_ = lean_mk_empty_array_with_capacity(v___x_3605_);
v___x_3607_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0);
v_cs_x27_3608_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_cs_x27_3608_, 0, v___x_3607_);
lean_ctor_set(v_cs_x27_3608_, 1, v___x_3606_);
lean_ctor_set(v_cs_x27_3608_, 2, v___x_3604_);
lean_ctor_set(v_cs_x27_3608_, 3, v___x_3604_);
lean_ctor_set_usize(v_cs_x27_3608_, 4, v___x_3603_);
return v_cs_x27_3608_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3(void){
_start:
{
lean_object* v_todo_3611_; lean_object* v_cs_x27_3612_; lean_object* v___x_3613_; 
v_todo_3611_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__2));
v_cs_x27_3612_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1);
v___x_3613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3613_, 0, v_cs_x27_3612_);
lean_ctor_set(v___x_3613_, 1, v_todo_3611_);
return v___x_3613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(lean_object* v_x_3614_, lean_object* v_cs_3615_){
_start:
{
lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v_fst_3618_; lean_object* v_snd_3619_; lean_object* v___x_3621_; uint8_t v_isShared_3622_; uint8_t v_isSharedCheck_3626_; 
v___x_3616_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3);
v___x_3617_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(v_x_3614_, v_cs_3615_, v___x_3616_);
v_fst_3618_ = lean_ctor_get(v___x_3617_, 0);
v_snd_3619_ = lean_ctor_get(v___x_3617_, 1);
v_isSharedCheck_3626_ = !lean_is_exclusive(v___x_3617_);
if (v_isSharedCheck_3626_ == 0)
{
v___x_3621_ = v___x_3617_;
v_isShared_3622_ = v_isSharedCheck_3626_;
goto v_resetjp_3620_;
}
else
{
lean_inc(v_snd_3619_);
lean_inc(v_fst_3618_);
lean_dec(v___x_3617_);
v___x_3621_ = lean_box(0);
v_isShared_3622_ = v_isSharedCheck_3626_;
goto v_resetjp_3620_;
}
v_resetjp_3620_:
{
lean_object* v___x_3624_; 
if (v_isShared_3622_ == 0)
{
v___x_3624_ = v___x_3621_;
goto v_reusejp_3623_;
}
else
{
lean_object* v_reuseFailAlloc_3625_; 
v_reuseFailAlloc_3625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3625_, 0, v_fst_3618_);
lean_ctor_set(v_reuseFailAlloc_3625_, 1, v_snd_3619_);
v___x_3624_ = v_reuseFailAlloc_3625_;
goto v_reusejp_3623_;
}
v_reusejp_3623_:
{
return v___x_3624_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___boxed(lean_object* v_x_3627_, lean_object* v_cs_3628_){
_start:
{
lean_object* v_res_3629_; 
v_res_3629_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3627_, v_cs_3628_);
lean_dec_ref(v_cs_3628_);
lean_dec(v_x_3627_);
return v_res_3629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs(lean_object* v_x_3630_, lean_object* v_cs_3631_){
_start:
{
lean_object* v___x_3632_; 
v___x_3632_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3630_, v_cs_3631_);
return v___x_3632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs___boxed(lean_object* v_x_3633_, lean_object* v_cs_3634_){
_start:
{
lean_object* v_res_3635_; 
v_res_3635_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs(v_x_3633_, v_cs_3634_);
lean_dec_ref(v_cs_3634_);
lean_dec(v_x_3633_);
return v_res_3635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0(lean_object* v_a_3636_, lean_object* v_y_3637_, lean_object* v_fst_3638_, lean_object* v_s_3639_){
_start:
{
lean_object* v_structs_3640_; lean_object* v_typeIdOf_3641_; lean_object* v_exprToStructId_3642_; lean_object* v_exprToStructIdEntries_3643_; lean_object* v_forbiddenNatModules_3644_; lean_object* v_natStructs_3645_; lean_object* v_natTypeIdOf_3646_; lean_object* v_exprToNatStructId_3647_; lean_object* v___x_3648_; uint8_t v___x_3649_; 
v_structs_3640_ = lean_ctor_get(v_s_3639_, 0);
v_typeIdOf_3641_ = lean_ctor_get(v_s_3639_, 1);
v_exprToStructId_3642_ = lean_ctor_get(v_s_3639_, 2);
v_exprToStructIdEntries_3643_ = lean_ctor_get(v_s_3639_, 3);
v_forbiddenNatModules_3644_ = lean_ctor_get(v_s_3639_, 4);
v_natStructs_3645_ = lean_ctor_get(v_s_3639_, 5);
v_natTypeIdOf_3646_ = lean_ctor_get(v_s_3639_, 6);
v_exprToNatStructId_3647_ = lean_ctor_get(v_s_3639_, 7);
v___x_3648_ = lean_array_get_size(v_structs_3640_);
v___x_3649_ = lean_nat_dec_lt(v_a_3636_, v___x_3648_);
if (v___x_3649_ == 0)
{
lean_dec_ref(v_fst_3638_);
return v_s_3639_;
}
else
{
lean_object* v___x_3651_; uint8_t v_isShared_3652_; uint8_t v_isSharedCheck_3711_; 
lean_inc_ref(v_exprToNatStructId_3647_);
lean_inc_ref(v_natTypeIdOf_3646_);
lean_inc_ref(v_natStructs_3645_);
lean_inc_ref(v_forbiddenNatModules_3644_);
lean_inc_ref(v_exprToStructIdEntries_3643_);
lean_inc_ref(v_exprToStructId_3642_);
lean_inc_ref(v_typeIdOf_3641_);
lean_inc_ref(v_structs_3640_);
v_isSharedCheck_3711_ = !lean_is_exclusive(v_s_3639_);
if (v_isSharedCheck_3711_ == 0)
{
lean_object* v_unused_3712_; lean_object* v_unused_3713_; lean_object* v_unused_3714_; lean_object* v_unused_3715_; lean_object* v_unused_3716_; lean_object* v_unused_3717_; lean_object* v_unused_3718_; lean_object* v_unused_3719_; 
v_unused_3712_ = lean_ctor_get(v_s_3639_, 7);
lean_dec(v_unused_3712_);
v_unused_3713_ = lean_ctor_get(v_s_3639_, 6);
lean_dec(v_unused_3713_);
v_unused_3714_ = lean_ctor_get(v_s_3639_, 5);
lean_dec(v_unused_3714_);
v_unused_3715_ = lean_ctor_get(v_s_3639_, 4);
lean_dec(v_unused_3715_);
v_unused_3716_ = lean_ctor_get(v_s_3639_, 3);
lean_dec(v_unused_3716_);
v_unused_3717_ = lean_ctor_get(v_s_3639_, 2);
lean_dec(v_unused_3717_);
v_unused_3718_ = lean_ctor_get(v_s_3639_, 1);
lean_dec(v_unused_3718_);
v_unused_3719_ = lean_ctor_get(v_s_3639_, 0);
lean_dec(v_unused_3719_);
v___x_3651_ = v_s_3639_;
v_isShared_3652_ = v_isSharedCheck_3711_;
goto v_resetjp_3650_;
}
else
{
lean_dec(v_s_3639_);
v___x_3651_ = lean_box(0);
v_isShared_3652_ = v_isSharedCheck_3711_;
goto v_resetjp_3650_;
}
v_resetjp_3650_:
{
lean_object* v_v_3653_; lean_object* v_id_3654_; lean_object* v_ringId_x3f_3655_; lean_object* v_type_3656_; lean_object* v_u_3657_; lean_object* v_intModuleInst_3658_; lean_object* v_leInst_x3f_3659_; lean_object* v_ltInst_x3f_3660_; lean_object* v_lawfulOrderLTInst_x3f_3661_; lean_object* v_isPreorderInst_x3f_3662_; lean_object* v_orderedAddInst_x3f_3663_; lean_object* v_isLinearInst_x3f_3664_; lean_object* v_noNatDivInst_x3f_3665_; lean_object* v_ringInst_x3f_3666_; lean_object* v_commRingInst_x3f_3667_; lean_object* v_orderedRingInst_x3f_3668_; lean_object* v_fieldInst_x3f_3669_; lean_object* v_charInst_x3f_3670_; lean_object* v_zero_3671_; lean_object* v_ofNatZero_3672_; lean_object* v_one_x3f_3673_; lean_object* v_leFn_x3f_3674_; lean_object* v_ltFn_x3f_3675_; lean_object* v_addFn_3676_; lean_object* v_zsmulFn_3677_; lean_object* v_nsmulFn_3678_; lean_object* v_zsmulFn_x3f_3679_; lean_object* v_nsmulFn_x3f_3680_; lean_object* v_homomulFn_x3f_3681_; lean_object* v_subFn_3682_; lean_object* v_negFn_3683_; lean_object* v_vars_3684_; lean_object* v_varMap_3685_; lean_object* v_lowers_3686_; lean_object* v_uppers_3687_; lean_object* v_diseqs_3688_; lean_object* v_assignment_3689_; uint8_t v_caseSplits_3690_; lean_object* v_conflict_x3f_3691_; lean_object* v_diseqSplits_3692_; lean_object* v_elimEqs_3693_; lean_object* v_elimStack_3694_; lean_object* v_occurs_3695_; lean_object* v_ignored_3696_; lean_object* v___x_3698_; uint8_t v_isShared_3699_; uint8_t v_isSharedCheck_3710_; 
v_v_3653_ = lean_array_fget(v_structs_3640_, v_a_3636_);
v_id_3654_ = lean_ctor_get(v_v_3653_, 0);
v_ringId_x3f_3655_ = lean_ctor_get(v_v_3653_, 1);
v_type_3656_ = lean_ctor_get(v_v_3653_, 2);
v_u_3657_ = lean_ctor_get(v_v_3653_, 3);
v_intModuleInst_3658_ = lean_ctor_get(v_v_3653_, 4);
v_leInst_x3f_3659_ = lean_ctor_get(v_v_3653_, 5);
v_ltInst_x3f_3660_ = lean_ctor_get(v_v_3653_, 6);
v_lawfulOrderLTInst_x3f_3661_ = lean_ctor_get(v_v_3653_, 7);
v_isPreorderInst_x3f_3662_ = lean_ctor_get(v_v_3653_, 8);
v_orderedAddInst_x3f_3663_ = lean_ctor_get(v_v_3653_, 9);
v_isLinearInst_x3f_3664_ = lean_ctor_get(v_v_3653_, 10);
v_noNatDivInst_x3f_3665_ = lean_ctor_get(v_v_3653_, 11);
v_ringInst_x3f_3666_ = lean_ctor_get(v_v_3653_, 12);
v_commRingInst_x3f_3667_ = lean_ctor_get(v_v_3653_, 13);
v_orderedRingInst_x3f_3668_ = lean_ctor_get(v_v_3653_, 14);
v_fieldInst_x3f_3669_ = lean_ctor_get(v_v_3653_, 15);
v_charInst_x3f_3670_ = lean_ctor_get(v_v_3653_, 16);
v_zero_3671_ = lean_ctor_get(v_v_3653_, 17);
v_ofNatZero_3672_ = lean_ctor_get(v_v_3653_, 18);
v_one_x3f_3673_ = lean_ctor_get(v_v_3653_, 19);
v_leFn_x3f_3674_ = lean_ctor_get(v_v_3653_, 20);
v_ltFn_x3f_3675_ = lean_ctor_get(v_v_3653_, 21);
v_addFn_3676_ = lean_ctor_get(v_v_3653_, 22);
v_zsmulFn_3677_ = lean_ctor_get(v_v_3653_, 23);
v_nsmulFn_3678_ = lean_ctor_get(v_v_3653_, 24);
v_zsmulFn_x3f_3679_ = lean_ctor_get(v_v_3653_, 25);
v_nsmulFn_x3f_3680_ = lean_ctor_get(v_v_3653_, 26);
v_homomulFn_x3f_3681_ = lean_ctor_get(v_v_3653_, 27);
v_subFn_3682_ = lean_ctor_get(v_v_3653_, 28);
v_negFn_3683_ = lean_ctor_get(v_v_3653_, 29);
v_vars_3684_ = lean_ctor_get(v_v_3653_, 30);
v_varMap_3685_ = lean_ctor_get(v_v_3653_, 31);
v_lowers_3686_ = lean_ctor_get(v_v_3653_, 32);
v_uppers_3687_ = lean_ctor_get(v_v_3653_, 33);
v_diseqs_3688_ = lean_ctor_get(v_v_3653_, 34);
v_assignment_3689_ = lean_ctor_get(v_v_3653_, 35);
v_caseSplits_3690_ = lean_ctor_get_uint8(v_v_3653_, sizeof(void*)*42);
v_conflict_x3f_3691_ = lean_ctor_get(v_v_3653_, 36);
v_diseqSplits_3692_ = lean_ctor_get(v_v_3653_, 37);
v_elimEqs_3693_ = lean_ctor_get(v_v_3653_, 38);
v_elimStack_3694_ = lean_ctor_get(v_v_3653_, 39);
v_occurs_3695_ = lean_ctor_get(v_v_3653_, 40);
v_ignored_3696_ = lean_ctor_get(v_v_3653_, 41);
v_isSharedCheck_3710_ = !lean_is_exclusive(v_v_3653_);
if (v_isSharedCheck_3710_ == 0)
{
v___x_3698_ = v_v_3653_;
v_isShared_3699_ = v_isSharedCheck_3710_;
goto v_resetjp_3697_;
}
else
{
lean_inc(v_ignored_3696_);
lean_inc(v_occurs_3695_);
lean_inc(v_elimStack_3694_);
lean_inc(v_elimEqs_3693_);
lean_inc(v_diseqSplits_3692_);
lean_inc(v_conflict_x3f_3691_);
lean_inc(v_assignment_3689_);
lean_inc(v_diseqs_3688_);
lean_inc(v_uppers_3687_);
lean_inc(v_lowers_3686_);
lean_inc(v_varMap_3685_);
lean_inc(v_vars_3684_);
lean_inc(v_negFn_3683_);
lean_inc(v_subFn_3682_);
lean_inc(v_homomulFn_x3f_3681_);
lean_inc(v_nsmulFn_x3f_3680_);
lean_inc(v_zsmulFn_x3f_3679_);
lean_inc(v_nsmulFn_3678_);
lean_inc(v_zsmulFn_3677_);
lean_inc(v_addFn_3676_);
lean_inc(v_ltFn_x3f_3675_);
lean_inc(v_leFn_x3f_3674_);
lean_inc(v_one_x3f_3673_);
lean_inc(v_ofNatZero_3672_);
lean_inc(v_zero_3671_);
lean_inc(v_charInst_x3f_3670_);
lean_inc(v_fieldInst_x3f_3669_);
lean_inc(v_orderedRingInst_x3f_3668_);
lean_inc(v_commRingInst_x3f_3667_);
lean_inc(v_ringInst_x3f_3666_);
lean_inc(v_noNatDivInst_x3f_3665_);
lean_inc(v_isLinearInst_x3f_3664_);
lean_inc(v_orderedAddInst_x3f_3663_);
lean_inc(v_isPreorderInst_x3f_3662_);
lean_inc(v_lawfulOrderLTInst_x3f_3661_);
lean_inc(v_ltInst_x3f_3660_);
lean_inc(v_leInst_x3f_3659_);
lean_inc(v_intModuleInst_3658_);
lean_inc(v_u_3657_);
lean_inc(v_type_3656_);
lean_inc(v_ringId_x3f_3655_);
lean_inc(v_id_3654_);
lean_dec(v_v_3653_);
v___x_3698_ = lean_box(0);
v_isShared_3699_ = v_isSharedCheck_3710_;
goto v_resetjp_3697_;
}
v_resetjp_3697_:
{
lean_object* v___x_3700_; lean_object* v_xs_x27_3701_; lean_object* v___x_3702_; lean_object* v___x_3704_; 
v___x_3700_ = lean_box(0);
v_xs_x27_3701_ = lean_array_fset(v_structs_3640_, v_a_3636_, v___x_3700_);
v___x_3702_ = l_Lean_PersistentArray_set___redArg(v_diseqs_3688_, v_y_3637_, v_fst_3638_);
if (v_isShared_3699_ == 0)
{
lean_ctor_set(v___x_3698_, 34, v___x_3702_);
v___x_3704_ = v___x_3698_;
goto v_reusejp_3703_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_id_3654_);
lean_ctor_set(v_reuseFailAlloc_3709_, 1, v_ringId_x3f_3655_);
lean_ctor_set(v_reuseFailAlloc_3709_, 2, v_type_3656_);
lean_ctor_set(v_reuseFailAlloc_3709_, 3, v_u_3657_);
lean_ctor_set(v_reuseFailAlloc_3709_, 4, v_intModuleInst_3658_);
lean_ctor_set(v_reuseFailAlloc_3709_, 5, v_leInst_x3f_3659_);
lean_ctor_set(v_reuseFailAlloc_3709_, 6, v_ltInst_x3f_3660_);
lean_ctor_set(v_reuseFailAlloc_3709_, 7, v_lawfulOrderLTInst_x3f_3661_);
lean_ctor_set(v_reuseFailAlloc_3709_, 8, v_isPreorderInst_x3f_3662_);
lean_ctor_set(v_reuseFailAlloc_3709_, 9, v_orderedAddInst_x3f_3663_);
lean_ctor_set(v_reuseFailAlloc_3709_, 10, v_isLinearInst_x3f_3664_);
lean_ctor_set(v_reuseFailAlloc_3709_, 11, v_noNatDivInst_x3f_3665_);
lean_ctor_set(v_reuseFailAlloc_3709_, 12, v_ringInst_x3f_3666_);
lean_ctor_set(v_reuseFailAlloc_3709_, 13, v_commRingInst_x3f_3667_);
lean_ctor_set(v_reuseFailAlloc_3709_, 14, v_orderedRingInst_x3f_3668_);
lean_ctor_set(v_reuseFailAlloc_3709_, 15, v_fieldInst_x3f_3669_);
lean_ctor_set(v_reuseFailAlloc_3709_, 16, v_charInst_x3f_3670_);
lean_ctor_set(v_reuseFailAlloc_3709_, 17, v_zero_3671_);
lean_ctor_set(v_reuseFailAlloc_3709_, 18, v_ofNatZero_3672_);
lean_ctor_set(v_reuseFailAlloc_3709_, 19, v_one_x3f_3673_);
lean_ctor_set(v_reuseFailAlloc_3709_, 20, v_leFn_x3f_3674_);
lean_ctor_set(v_reuseFailAlloc_3709_, 21, v_ltFn_x3f_3675_);
lean_ctor_set(v_reuseFailAlloc_3709_, 22, v_addFn_3676_);
lean_ctor_set(v_reuseFailAlloc_3709_, 23, v_zsmulFn_3677_);
lean_ctor_set(v_reuseFailAlloc_3709_, 24, v_nsmulFn_3678_);
lean_ctor_set(v_reuseFailAlloc_3709_, 25, v_zsmulFn_x3f_3679_);
lean_ctor_set(v_reuseFailAlloc_3709_, 26, v_nsmulFn_x3f_3680_);
lean_ctor_set(v_reuseFailAlloc_3709_, 27, v_homomulFn_x3f_3681_);
lean_ctor_set(v_reuseFailAlloc_3709_, 28, v_subFn_3682_);
lean_ctor_set(v_reuseFailAlloc_3709_, 29, v_negFn_3683_);
lean_ctor_set(v_reuseFailAlloc_3709_, 30, v_vars_3684_);
lean_ctor_set(v_reuseFailAlloc_3709_, 31, v_varMap_3685_);
lean_ctor_set(v_reuseFailAlloc_3709_, 32, v_lowers_3686_);
lean_ctor_set(v_reuseFailAlloc_3709_, 33, v_uppers_3687_);
lean_ctor_set(v_reuseFailAlloc_3709_, 34, v___x_3702_);
lean_ctor_set(v_reuseFailAlloc_3709_, 35, v_assignment_3689_);
lean_ctor_set(v_reuseFailAlloc_3709_, 36, v_conflict_x3f_3691_);
lean_ctor_set(v_reuseFailAlloc_3709_, 37, v_diseqSplits_3692_);
lean_ctor_set(v_reuseFailAlloc_3709_, 38, v_elimEqs_3693_);
lean_ctor_set(v_reuseFailAlloc_3709_, 39, v_elimStack_3694_);
lean_ctor_set(v_reuseFailAlloc_3709_, 40, v_occurs_3695_);
lean_ctor_set(v_reuseFailAlloc_3709_, 41, v_ignored_3696_);
lean_ctor_set_uint8(v_reuseFailAlloc_3709_, sizeof(void*)*42, v_caseSplits_3690_);
v___x_3704_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3703_;
}
v_reusejp_3703_:
{
lean_object* v___x_3705_; lean_object* v___x_3707_; 
v___x_3705_ = lean_array_fset(v_xs_x27_3701_, v_a_3636_, v___x_3704_);
if (v_isShared_3652_ == 0)
{
lean_ctor_set(v___x_3651_, 0, v___x_3705_);
v___x_3707_ = v___x_3651_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v___x_3705_);
lean_ctor_set(v_reuseFailAlloc_3708_, 1, v_typeIdOf_3641_);
lean_ctor_set(v_reuseFailAlloc_3708_, 2, v_exprToStructId_3642_);
lean_ctor_set(v_reuseFailAlloc_3708_, 3, v_exprToStructIdEntries_3643_);
lean_ctor_set(v_reuseFailAlloc_3708_, 4, v_forbiddenNatModules_3644_);
lean_ctor_set(v_reuseFailAlloc_3708_, 5, v_natStructs_3645_);
lean_ctor_set(v_reuseFailAlloc_3708_, 6, v_natTypeIdOf_3646_);
lean_ctor_set(v_reuseFailAlloc_3708_, 7, v_exprToNatStructId_3647_);
v___x_3707_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
return v___x_3707_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0___boxed(lean_object* v_a_3720_, lean_object* v_y_3721_, lean_object* v_fst_3722_, lean_object* v_s_3723_){
_start:
{
lean_object* v_res_3724_; 
v_res_3724_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0(v_a_3720_, v_y_3721_, v_fst_3722_, v_s_3723_);
lean_dec(v_y_3721_);
lean_dec(v_a_3720_);
return v_res_3724_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(lean_object* v_a_3725_, lean_object* v_x_3726_, lean_object* v_c_3727_, lean_object* v_as_3728_, size_t v_sz_3729_, size_t v_i_3730_, lean_object* v_b_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_){
_start:
{
lean_object* v_a_3745_; uint8_t v___x_3749_; 
v___x_3749_ = lean_usize_dec_lt(v_i_3730_, v_sz_3729_);
if (v___x_3749_ == 0)
{
lean_object* v___x_3750_; 
lean_dec_ref(v_c_3727_);
v___x_3750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3750_, 0, v_b_3731_);
return v___x_3750_;
}
else
{
lean_object* v_a_3751_; lean_object* v_fst_3752_; lean_object* v_snd_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; 
lean_dec_ref(v_b_3731_);
v_a_3751_ = lean_array_uget_borrowed(v_as_3728_, v_i_3730_);
v_fst_3752_ = lean_ctor_get(v_a_3751_, 0);
v_snd_3753_ = lean_ctor_get(v_a_3751_, 1);
v___x_3754_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
lean_inc(v_snd_3753_);
lean_inc(v_fst_3752_);
lean_inc_ref(v_c_3727_);
v___x_3755_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v_a_3725_, v_x_3726_, v_c_3727_, v_fst_3752_, v_snd_3753_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_);
if (lean_ptr_tag(v___x_3755_) == 0)
{
lean_object* v_a_3756_; 
v_a_3756_ = lean_ctor_get(v___x_3755_, 0);
lean_inc(v_a_3756_);
lean_dec_ref_known(v___x_3755_, 1);
if (lean_obj_tag(v_a_3756_) == 1)
{
lean_object* v_val_3757_; lean_object* v___x_3758_; 
v_val_3757_ = lean_ctor_get(v_a_3756_, 0);
lean_inc(v_val_3757_);
lean_dec_ref_known(v_a_3756_, 1);
v___x_3758_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v_val_3757_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_);
if (lean_ptr_tag(v___x_3758_) == 0)
{
lean_object* v___x_3759_; 
lean_dec_ref_known(v___x_3758_, 1);
v___x_3759_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_);
if (lean_ptr_tag(v___x_3759_) == 0)
{
lean_object* v_a_3760_; lean_object* v___x_3762_; uint8_t v_isShared_3763_; uint8_t v_isSharedCheck_3769_; 
v_a_3760_ = lean_ctor_get(v___x_3759_, 0);
v_isSharedCheck_3769_ = !lean_is_exclusive(v___x_3759_);
if (v_isSharedCheck_3769_ == 0)
{
v___x_3762_ = v___x_3759_;
v_isShared_3763_ = v_isSharedCheck_3769_;
goto v_resetjp_3761_;
}
else
{
lean_inc(v_a_3760_);
lean_dec(v___x_3759_);
v___x_3762_ = lean_box(0);
v_isShared_3763_ = v_isSharedCheck_3769_;
goto v_resetjp_3761_;
}
v_resetjp_3761_:
{
uint8_t v___x_3764_; 
v___x_3764_ = lean_unbox(v_a_3760_);
lean_dec(v_a_3760_);
if (v___x_3764_ == 0)
{
lean_del_object(v___x_3762_);
v_a_3745_ = v___x_3754_;
goto v___jp_3744_;
}
else
{
lean_object* v___x_3765_; lean_object* v___x_3767_; 
lean_dec_ref(v_c_3727_);
v___x_3765_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2));
if (v_isShared_3763_ == 0)
{
lean_ctor_set(v___x_3762_, 0, v___x_3765_);
v___x_3767_ = v___x_3762_;
goto v_reusejp_3766_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v___x_3765_);
v___x_3767_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3766_;
}
v_reusejp_3766_:
{
return v___x_3767_;
}
}
}
}
else
{
lean_object* v_a_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3777_; 
lean_dec_ref(v_c_3727_);
v_a_3770_ = lean_ctor_get(v___x_3759_, 0);
v_isSharedCheck_3777_ = !lean_is_exclusive(v___x_3759_);
if (v_isSharedCheck_3777_ == 0)
{
v___x_3772_ = v___x_3759_;
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_a_3770_);
lean_dec(v___x_3759_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3775_; 
if (v_isShared_3773_ == 0)
{
v___x_3775_ = v___x_3772_;
goto v_reusejp_3774_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_a_3770_);
v___x_3775_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3774_;
}
v_reusejp_3774_:
{
return v___x_3775_;
}
}
}
}
else
{
lean_object* v_a_3778_; lean_object* v___x_3780_; uint8_t v_isShared_3781_; uint8_t v_isSharedCheck_3785_; 
lean_dec_ref(v_c_3727_);
v_a_3778_ = lean_ctor_get(v___x_3758_, 0);
v_isSharedCheck_3785_ = !lean_is_exclusive(v___x_3758_);
if (v_isSharedCheck_3785_ == 0)
{
v___x_3780_ = v___x_3758_;
v_isShared_3781_ = v_isSharedCheck_3785_;
goto v_resetjp_3779_;
}
else
{
lean_inc(v_a_3778_);
lean_dec(v___x_3758_);
v___x_3780_ = lean_box(0);
v_isShared_3781_ = v_isSharedCheck_3785_;
goto v_resetjp_3779_;
}
v_resetjp_3779_:
{
lean_object* v___x_3783_; 
if (v_isShared_3781_ == 0)
{
v___x_3783_ = v___x_3780_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v_a_3778_);
v___x_3783_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
return v___x_3783_;
}
}
}
}
else
{
lean_object* v___x_3786_; 
lean_dec(v_a_3756_);
v___x_3786_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_snd_3753_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_);
if (lean_ptr_tag(v___x_3786_) == 0)
{
lean_dec_ref_known(v___x_3786_, 1);
v_a_3745_ = v___x_3754_;
goto v___jp_3744_;
}
else
{
lean_object* v_a_3787_; lean_object* v___x_3789_; uint8_t v_isShared_3790_; uint8_t v_isSharedCheck_3794_; 
lean_dec_ref(v_c_3727_);
v_a_3787_ = lean_ctor_get(v___x_3786_, 0);
v_isSharedCheck_3794_ = !lean_is_exclusive(v___x_3786_);
if (v_isSharedCheck_3794_ == 0)
{
v___x_3789_ = v___x_3786_;
v_isShared_3790_ = v_isSharedCheck_3794_;
goto v_resetjp_3788_;
}
else
{
lean_inc(v_a_3787_);
lean_dec(v___x_3786_);
v___x_3789_ = lean_box(0);
v_isShared_3790_ = v_isSharedCheck_3794_;
goto v_resetjp_3788_;
}
v_resetjp_3788_:
{
lean_object* v___x_3792_; 
if (v_isShared_3790_ == 0)
{
v___x_3792_ = v___x_3789_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_a_3787_);
v___x_3792_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
return v___x_3792_;
}
}
}
}
}
else
{
lean_object* v_a_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3802_; 
lean_dec_ref(v_c_3727_);
v_a_3795_ = lean_ctor_get(v___x_3755_, 0);
v_isSharedCheck_3802_ = !lean_is_exclusive(v___x_3755_);
if (v_isSharedCheck_3802_ == 0)
{
v___x_3797_ = v___x_3755_;
v_isShared_3798_ = v_isSharedCheck_3802_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_a_3795_);
lean_dec(v___x_3755_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3802_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v___x_3800_; 
if (v_isShared_3798_ == 0)
{
v___x_3800_ = v___x_3797_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v_a_3795_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
}
}
v___jp_3744_:
{
size_t v___x_3746_; size_t v___x_3747_; 
v___x_3746_ = ((size_t)1ULL);
v___x_3747_ = lean_usize_add(v_i_3730_, v___x_3746_);
lean_inc_ref(v_a_3745_);
v_i_3730_ = v___x_3747_;
v_b_3731_ = v_a_3745_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0___boxed(lean_object** _args){
lean_object* v_a_3803_ = _args[0];
lean_object* v_x_3804_ = _args[1];
lean_object* v_c_3805_ = _args[2];
lean_object* v_as_3806_ = _args[3];
lean_object* v_sz_3807_ = _args[4];
lean_object* v_i_3808_ = _args[5];
lean_object* v_b_3809_ = _args[6];
lean_object* v___y_3810_ = _args[7];
lean_object* v___y_3811_ = _args[8];
lean_object* v___y_3812_ = _args[9];
lean_object* v___y_3813_ = _args[10];
lean_object* v___y_3814_ = _args[11];
lean_object* v___y_3815_ = _args[12];
lean_object* v___y_3816_ = _args[13];
lean_object* v___y_3817_ = _args[14];
lean_object* v___y_3818_ = _args[15];
lean_object* v___y_3819_ = _args[16];
lean_object* v___y_3820_ = _args[17];
lean_object* v___y_3821_ = _args[18];
_start:
{
size_t v_sz_boxed_3822_; size_t v_i_boxed_3823_; lean_object* v_res_3824_; 
v_sz_boxed_3822_ = lean_unbox_usize(v_sz_3807_);
lean_dec(v_sz_3807_);
v_i_boxed_3823_ = lean_unbox_usize(v_i_3808_);
lean_dec(v_i_3808_);
v_res_3824_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(v_a_3803_, v_x_3804_, v_c_3805_, v_as_3806_, v_sz_boxed_3822_, v_i_boxed_3823_, v_b_3809_, v___y_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_);
lean_dec(v___y_3820_);
lean_dec_ref(v___y_3819_);
lean_dec(v___y_3818_);
lean_dec_ref(v___y_3817_);
lean_dec(v___y_3816_);
lean_dec_ref(v___y_3815_);
lean_dec(v___y_3814_);
lean_dec_ref(v___y_3813_);
lean_dec(v___y_3812_);
lean_dec(v___y_3811_);
lean_dec(v___y_3810_);
lean_dec_ref(v_as_3806_);
lean_dec(v_x_3804_);
lean_dec(v_a_3803_);
return v_res_3824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(lean_object* v_a_3825_, lean_object* v_x_3826_, lean_object* v_c_3827_, lean_object* v_y_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_, lean_object* v_a_3839_){
_start:
{
lean_object* v___x_3841_; lean_object* v___x_3842_; 
v___x_3841_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
v___x_3842_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_3829_, v_a_3830_, v_a_3831_, v_a_3832_, v_a_3833_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_);
if (lean_ptr_tag(v___x_3842_) == 0)
{
lean_object* v_a_3843_; lean_object* v___x_3845_; uint8_t v_isShared_3846_; uint8_t v_isSharedCheck_3901_; 
v_a_3843_ = lean_ctor_get(v___x_3842_, 0);
v_isSharedCheck_3901_ = !lean_is_exclusive(v___x_3842_);
if (v_isSharedCheck_3901_ == 0)
{
v___x_3845_ = v___x_3842_;
v_isShared_3846_ = v_isSharedCheck_3901_;
goto v_resetjp_3844_;
}
else
{
lean_inc(v_a_3843_);
lean_dec(v___x_3842_);
v___x_3845_ = lean_box(0);
v_isShared_3846_ = v_isSharedCheck_3901_;
goto v_resetjp_3844_;
}
v_resetjp_3844_:
{
uint8_t v___x_3847_; 
v___x_3847_ = lean_unbox(v_a_3843_);
lean_dec(v_a_3843_);
if (v___x_3847_ == 0)
{
lean_object* v___x_3848_; 
lean_del_object(v___x_3845_);
v___x_3848_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_3829_, v_a_3830_, v_a_3831_, v_a_3832_, v_a_3833_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_);
if (lean_ptr_tag(v___x_3848_) == 0)
{
lean_object* v_a_3849_; lean_object* v___y_3851_; lean_object* v_diseqs_3884_; lean_object* v_size_3885_; uint8_t v___x_3886_; 
v_a_3849_ = lean_ctor_get(v___x_3848_, 0);
lean_inc(v_a_3849_);
lean_dec_ref_known(v___x_3848_, 1);
v_diseqs_3884_ = lean_ctor_get(v_a_3849_, 34);
lean_inc_ref(v_diseqs_3884_);
lean_dec(v_a_3849_);
v_size_3885_ = lean_ctor_get(v_diseqs_3884_, 2);
v___x_3886_ = lean_nat_dec_lt(v_y_3828_, v_size_3885_);
if (v___x_3886_ == 0)
{
lean_object* v___x_3887_; 
lean_dec_ref(v_diseqs_3884_);
v___x_3887_ = l_outOfBounds___redArg(v___x_3841_);
v___y_3851_ = v___x_3887_;
goto v___jp_3850_;
}
else
{
lean_object* v___x_3888_; 
v___x_3888_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3841_, v_diseqs_3884_, v_y_3828_);
lean_dec_ref(v_diseqs_3884_);
v___y_3851_ = v___x_3888_;
goto v___jp_3850_;
}
v___jp_3850_:
{
lean_object* v___x_3852_; lean_object* v_fst_3853_; lean_object* v_snd_3854_; lean_object* v___f_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; 
v___x_3852_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3826_, v___y_3851_);
lean_dec_ref(v___y_3851_);
v_fst_3853_ = lean_ctor_get(v___x_3852_, 0);
lean_inc(v_fst_3853_);
v_snd_3854_ = lean_ctor_get(v___x_3852_, 1);
lean_inc(v_snd_3854_);
lean_dec_ref(v___x_3852_);
lean_inc(v_a_3829_);
v___f_3855_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3855_, 0, v_a_3829_);
lean_closure_set(v___f_3855_, 1, v_y_3828_);
lean_closure_set(v___f_3855_, 2, v_fst_3853_);
v___x_3856_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_3857_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3856_, v___f_3855_, v_a_3830_);
if (lean_ptr_tag(v___x_3857_) == 0)
{
lean_object* v___x_3858_; lean_object* v___x_3859_; size_t v_sz_3860_; size_t v___x_3861_; lean_object* v___x_3862_; 
lean_dec_ref_known(v___x_3857_, 1);
v___x_3858_ = lean_box(0);
v___x_3859_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
v_sz_3860_ = lean_array_size(v_snd_3854_);
v___x_3861_ = ((size_t)0ULL);
v___x_3862_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(v_a_3825_, v_x_3826_, v_c_3827_, v_snd_3854_, v_sz_3860_, v___x_3861_, v___x_3859_, v_a_3829_, v_a_3830_, v_a_3831_, v_a_3832_, v_a_3833_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_);
lean_dec(v_snd_3854_);
if (lean_ptr_tag(v___x_3862_) == 0)
{
lean_object* v_a_3863_; lean_object* v___x_3865_; uint8_t v_isShared_3866_; uint8_t v_isSharedCheck_3875_; 
v_a_3863_ = lean_ctor_get(v___x_3862_, 0);
v_isSharedCheck_3875_ = !lean_is_exclusive(v___x_3862_);
if (v_isSharedCheck_3875_ == 0)
{
v___x_3865_ = v___x_3862_;
v_isShared_3866_ = v_isSharedCheck_3875_;
goto v_resetjp_3864_;
}
else
{
lean_inc(v_a_3863_);
lean_dec(v___x_3862_);
v___x_3865_ = lean_box(0);
v_isShared_3866_ = v_isSharedCheck_3875_;
goto v_resetjp_3864_;
}
v_resetjp_3864_:
{
lean_object* v_fst_3867_; 
v_fst_3867_ = lean_ctor_get(v_a_3863_, 0);
lean_inc(v_fst_3867_);
lean_dec(v_a_3863_);
if (!lean_is_scalar(v_fst_3867_))
{
lean_object* v_val_3871_; lean_object* v___x_3873_; 
v_val_3871_ = lean_ctor_get(v_fst_3867_, 0);
lean_inc(v_val_3871_);
lean_dec_ref_known(v_fst_3867_, 1);
if (v_isShared_3866_ == 0)
{
lean_ctor_set(v___x_3865_, 0, v_val_3871_);
v___x_3873_ = v___x_3865_;
goto v_reusejp_3872_;
}
else
{
lean_object* v_reuseFailAlloc_3874_; 
v_reuseFailAlloc_3874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3874_, 0, v_val_3871_);
v___x_3873_ = v_reuseFailAlloc_3874_;
goto v_reusejp_3872_;
}
v_reusejp_3872_:
{
return v___x_3873_;
}
}
else
{
lean_object* v___x_3869_; 
if (v_isShared_3866_ == 0)
{
lean_ctor_set(v___x_3865_, 0, v___x_3858_);
v___x_3869_ = v___x_3865_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v___x_3858_);
v___x_3869_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
return v___x_3869_;
}
}
}
}
else
{
lean_object* v_a_3876_; lean_object* v___x_3878_; uint8_t v_isShared_3879_; uint8_t v_isSharedCheck_3883_; 
v_a_3876_ = lean_ctor_get(v___x_3862_, 0);
v_isSharedCheck_3883_ = !lean_is_exclusive(v___x_3862_);
if (v_isSharedCheck_3883_ == 0)
{
v___x_3878_ = v___x_3862_;
v_isShared_3879_ = v_isSharedCheck_3883_;
goto v_resetjp_3877_;
}
else
{
lean_inc(v_a_3876_);
lean_dec(v___x_3862_);
v___x_3878_ = lean_box(0);
v_isShared_3879_ = v_isSharedCheck_3883_;
goto v_resetjp_3877_;
}
v_resetjp_3877_:
{
lean_object* v___x_3881_; 
if (v_isShared_3879_ == 0)
{
v___x_3881_ = v___x_3878_;
goto v_reusejp_3880_;
}
else
{
lean_object* v_reuseFailAlloc_3882_; 
v_reuseFailAlloc_3882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3882_, 0, v_a_3876_);
v___x_3881_ = v_reuseFailAlloc_3882_;
goto v_reusejp_3880_;
}
v_reusejp_3880_:
{
return v___x_3881_;
}
}
}
}
else
{
lean_dec(v_snd_3854_);
lean_dec_ref(v_c_3827_);
return v___x_3857_;
}
}
}
else
{
lean_object* v_a_3889_; lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_3896_; 
lean_dec(v_y_3828_);
lean_dec_ref(v_c_3827_);
v_a_3889_ = lean_ctor_get(v___x_3848_, 0);
v_isSharedCheck_3896_ = !lean_is_exclusive(v___x_3848_);
if (v_isSharedCheck_3896_ == 0)
{
v___x_3891_ = v___x_3848_;
v_isShared_3892_ = v_isSharedCheck_3896_;
goto v_resetjp_3890_;
}
else
{
lean_inc(v_a_3889_);
lean_dec(v___x_3848_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_3896_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___x_3894_; 
if (v_isShared_3892_ == 0)
{
v___x_3894_ = v___x_3891_;
goto v_reusejp_3893_;
}
else
{
lean_object* v_reuseFailAlloc_3895_; 
v_reuseFailAlloc_3895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3895_, 0, v_a_3889_);
v___x_3894_ = v_reuseFailAlloc_3895_;
goto v_reusejp_3893_;
}
v_reusejp_3893_:
{
return v___x_3894_;
}
}
}
}
else
{
lean_object* v___x_3897_; lean_object* v___x_3899_; 
lean_dec(v_y_3828_);
lean_dec_ref(v_c_3827_);
v___x_3897_ = lean_box(0);
if (v_isShared_3846_ == 0)
{
lean_ctor_set(v___x_3845_, 0, v___x_3897_);
v___x_3899_ = v___x_3845_;
goto v_reusejp_3898_;
}
else
{
lean_object* v_reuseFailAlloc_3900_; 
v_reuseFailAlloc_3900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3900_, 0, v___x_3897_);
v___x_3899_ = v_reuseFailAlloc_3900_;
goto v_reusejp_3898_;
}
v_reusejp_3898_:
{
return v___x_3899_;
}
}
}
}
else
{
lean_object* v_a_3902_; lean_object* v___x_3904_; uint8_t v_isShared_3905_; uint8_t v_isSharedCheck_3909_; 
lean_dec(v_y_3828_);
lean_dec_ref(v_c_3827_);
v_a_3902_ = lean_ctor_get(v___x_3842_, 0);
v_isSharedCheck_3909_ = !lean_is_exclusive(v___x_3842_);
if (v_isSharedCheck_3909_ == 0)
{
v___x_3904_ = v___x_3842_;
v_isShared_3905_ = v_isSharedCheck_3909_;
goto v_resetjp_3903_;
}
else
{
lean_inc(v_a_3902_);
lean_dec(v___x_3842_);
v___x_3904_ = lean_box(0);
v_isShared_3905_ = v_isSharedCheck_3909_;
goto v_resetjp_3903_;
}
v_resetjp_3903_:
{
lean_object* v___x_3907_; 
if (v_isShared_3905_ == 0)
{
v___x_3907_ = v___x_3904_;
goto v_reusejp_3906_;
}
else
{
lean_object* v_reuseFailAlloc_3908_; 
v_reuseFailAlloc_3908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3908_, 0, v_a_3902_);
v___x_3907_ = v_reuseFailAlloc_3908_;
goto v_reusejp_3906_;
}
v_reusejp_3906_:
{
return v___x_3907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___boxed(lean_object* v_a_3910_, lean_object* v_x_3911_, lean_object* v_c_3912_, lean_object* v_y_3913_, lean_object* v_a_3914_, lean_object* v_a_3915_, lean_object* v_a_3916_, lean_object* v_a_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_, lean_object* v_a_3923_, lean_object* v_a_3924_, lean_object* v_a_3925_){
_start:
{
lean_object* v_res_3926_; 
v_res_3926_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(v_a_3910_, v_x_3911_, v_c_3912_, v_y_3913_, v_a_3914_, v_a_3915_, v_a_3916_, v_a_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_);
lean_dec(v_a_3924_);
lean_dec_ref(v_a_3923_);
lean_dec(v_a_3922_);
lean_dec_ref(v_a_3921_);
lean_dec(v_a_3920_);
lean_dec_ref(v_a_3919_);
lean_dec(v_a_3918_);
lean_dec_ref(v_a_3917_);
lean_dec(v_a_3916_);
lean_dec(v_a_3915_);
lean_dec(v_a_3914_);
lean_dec(v_x_3911_);
lean_dec(v_a_3910_);
return v_res_3926_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(lean_object* v_a_3927_, lean_object* v_x_3928_, lean_object* v_c_3929_, lean_object* v_y_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_){
_start:
{
lean_object* v___x_3943_; 
lean_inc(v_y_3930_);
lean_inc_ref(v_c_3929_);
lean_inc(v_x_3928_);
lean_inc(v_a_3927_);
v___x_3943_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(v_a_3927_, v_x_3928_, v_c_3929_, v_y_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_);
if (lean_ptr_tag(v___x_3943_) == 0)
{
lean_object* v___x_3944_; 
lean_dec_ref_known(v___x_3943_, 1);
lean_inc(v_y_3930_);
lean_inc_ref(v_c_3929_);
lean_inc(v_x_3928_);
lean_inc(v_a_3927_);
v___x_3944_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(v_a_3927_, v_x_3928_, v_c_3929_, v_y_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_);
if (lean_ptr_tag(v___x_3944_) == 0)
{
lean_object* v___x_3945_; lean_object* v___x_3946_; 
lean_dec_ref_known(v___x_3944_, 1);
v___x_3945_ = lean_nat_to_int(v_a_3927_);
v___x_3946_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(v___x_3945_, v_x_3928_, v_c_3929_, v_y_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_);
lean_dec(v_x_3928_);
lean_dec(v___x_3945_);
return v___x_3946_;
}
else
{
lean_dec(v_y_3930_);
lean_dec_ref(v_c_3929_);
lean_dec(v_x_3928_);
lean_dec(v_a_3927_);
return v___x_3944_;
}
}
else
{
lean_dec(v_y_3930_);
lean_dec_ref(v_c_3929_);
lean_dec(v_x_3928_);
lean_dec(v_a_3927_);
return v___x_3943_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt___boxed(lean_object* v_a_3947_, lean_object* v_x_3948_, lean_object* v_c_3949_, lean_object* v_y_3950_, lean_object* v_a_3951_, lean_object* v_a_3952_, lean_object* v_a_3953_, lean_object* v_a_3954_, lean_object* v_a_3955_, lean_object* v_a_3956_, lean_object* v_a_3957_, lean_object* v_a_3958_, lean_object* v_a_3959_, lean_object* v_a_3960_, lean_object* v_a_3961_, lean_object* v_a_3962_){
_start:
{
lean_object* v_res_3963_; 
v_res_3963_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_3947_, v_x_3948_, v_c_3949_, v_y_3950_, v_a_3951_, v_a_3952_, v_a_3953_, v_a_3954_, v_a_3955_, v_a_3956_, v_a_3957_, v_a_3958_, v_a_3959_, v_a_3960_, v_a_3961_);
lean_dec(v_a_3961_);
lean_dec_ref(v_a_3960_);
lean_dec(v_a_3959_);
lean_dec_ref(v_a_3958_);
lean_dec(v_a_3957_);
lean_dec_ref(v_a_3956_);
lean_dec(v_a_3955_);
lean_dec_ref(v_a_3954_);
lean_dec(v_a_3953_);
lean_dec(v_a_3952_);
lean_dec(v_a_3951_);
return v_res_3963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(lean_object* v_a_3964_, lean_object* v_x_3965_, lean_object* v_s_3966_){
_start:
{
lean_object* v_structs_3967_; lean_object* v_typeIdOf_3968_; lean_object* v_exprToStructId_3969_; lean_object* v_exprToStructIdEntries_3970_; lean_object* v_forbiddenNatModules_3971_; lean_object* v_natStructs_3972_; lean_object* v_natTypeIdOf_3973_; lean_object* v_exprToNatStructId_3974_; lean_object* v___x_3975_; uint8_t v___x_3976_; 
v_structs_3967_ = lean_ctor_get(v_s_3966_, 0);
v_typeIdOf_3968_ = lean_ctor_get(v_s_3966_, 1);
v_exprToStructId_3969_ = lean_ctor_get(v_s_3966_, 2);
v_exprToStructIdEntries_3970_ = lean_ctor_get(v_s_3966_, 3);
v_forbiddenNatModules_3971_ = lean_ctor_get(v_s_3966_, 4);
v_natStructs_3972_ = lean_ctor_get(v_s_3966_, 5);
v_natTypeIdOf_3973_ = lean_ctor_get(v_s_3966_, 6);
v_exprToNatStructId_3974_ = lean_ctor_get(v_s_3966_, 7);
v___x_3975_ = lean_array_get_size(v_structs_3967_);
v___x_3976_ = lean_nat_dec_lt(v_a_3964_, v___x_3975_);
if (v___x_3976_ == 0)
{
return v_s_3966_;
}
else
{
lean_object* v___x_3978_; uint8_t v_isShared_3979_; uint8_t v_isSharedCheck_4039_; 
lean_inc_ref(v_exprToNatStructId_3974_);
lean_inc_ref(v_natTypeIdOf_3973_);
lean_inc_ref(v_natStructs_3972_);
lean_inc_ref(v_forbiddenNatModules_3971_);
lean_inc_ref(v_exprToStructIdEntries_3970_);
lean_inc_ref(v_exprToStructId_3969_);
lean_inc_ref(v_typeIdOf_3968_);
lean_inc_ref(v_structs_3967_);
v_isSharedCheck_4039_ = !lean_is_exclusive(v_s_3966_);
if (v_isSharedCheck_4039_ == 0)
{
lean_object* v_unused_4040_; lean_object* v_unused_4041_; lean_object* v_unused_4042_; lean_object* v_unused_4043_; lean_object* v_unused_4044_; lean_object* v_unused_4045_; lean_object* v_unused_4046_; lean_object* v_unused_4047_; 
v_unused_4040_ = lean_ctor_get(v_s_3966_, 7);
lean_dec(v_unused_4040_);
v_unused_4041_ = lean_ctor_get(v_s_3966_, 6);
lean_dec(v_unused_4041_);
v_unused_4042_ = lean_ctor_get(v_s_3966_, 5);
lean_dec(v_unused_4042_);
v_unused_4043_ = lean_ctor_get(v_s_3966_, 4);
lean_dec(v_unused_4043_);
v_unused_4044_ = lean_ctor_get(v_s_3966_, 3);
lean_dec(v_unused_4044_);
v_unused_4045_ = lean_ctor_get(v_s_3966_, 2);
lean_dec(v_unused_4045_);
v_unused_4046_ = lean_ctor_get(v_s_3966_, 1);
lean_dec(v_unused_4046_);
v_unused_4047_ = lean_ctor_get(v_s_3966_, 0);
lean_dec(v_unused_4047_);
v___x_3978_ = v_s_3966_;
v_isShared_3979_ = v_isSharedCheck_4039_;
goto v_resetjp_3977_;
}
else
{
lean_dec(v_s_3966_);
v___x_3978_ = lean_box(0);
v_isShared_3979_ = v_isSharedCheck_4039_;
goto v_resetjp_3977_;
}
v_resetjp_3977_:
{
lean_object* v_v_3980_; lean_object* v_id_3981_; lean_object* v_ringId_x3f_3982_; lean_object* v_type_3983_; lean_object* v_u_3984_; lean_object* v_intModuleInst_3985_; lean_object* v_leInst_x3f_3986_; lean_object* v_ltInst_x3f_3987_; lean_object* v_lawfulOrderLTInst_x3f_3988_; lean_object* v_isPreorderInst_x3f_3989_; lean_object* v_orderedAddInst_x3f_3990_; lean_object* v_isLinearInst_x3f_3991_; lean_object* v_noNatDivInst_x3f_3992_; lean_object* v_ringInst_x3f_3993_; lean_object* v_commRingInst_x3f_3994_; lean_object* v_orderedRingInst_x3f_3995_; lean_object* v_fieldInst_x3f_3996_; lean_object* v_charInst_x3f_3997_; lean_object* v_zero_3998_; lean_object* v_ofNatZero_3999_; lean_object* v_one_x3f_4000_; lean_object* v_leFn_x3f_4001_; lean_object* v_ltFn_x3f_4002_; lean_object* v_addFn_4003_; lean_object* v_zsmulFn_4004_; lean_object* v_nsmulFn_4005_; lean_object* v_zsmulFn_x3f_4006_; lean_object* v_nsmulFn_x3f_4007_; lean_object* v_homomulFn_x3f_4008_; lean_object* v_subFn_4009_; lean_object* v_negFn_4010_; lean_object* v_vars_4011_; lean_object* v_varMap_4012_; lean_object* v_lowers_4013_; lean_object* v_uppers_4014_; lean_object* v_diseqs_4015_; lean_object* v_assignment_4016_; uint8_t v_caseSplits_4017_; lean_object* v_conflict_x3f_4018_; lean_object* v_diseqSplits_4019_; lean_object* v_elimEqs_4020_; lean_object* v_elimStack_4021_; lean_object* v_occurs_4022_; lean_object* v_ignored_4023_; lean_object* v___x_4025_; uint8_t v_isShared_4026_; uint8_t v_isSharedCheck_4038_; 
v_v_3980_ = lean_array_fget(v_structs_3967_, v_a_3964_);
v_id_3981_ = lean_ctor_get(v_v_3980_, 0);
v_ringId_x3f_3982_ = lean_ctor_get(v_v_3980_, 1);
v_type_3983_ = lean_ctor_get(v_v_3980_, 2);
v_u_3984_ = lean_ctor_get(v_v_3980_, 3);
v_intModuleInst_3985_ = lean_ctor_get(v_v_3980_, 4);
v_leInst_x3f_3986_ = lean_ctor_get(v_v_3980_, 5);
v_ltInst_x3f_3987_ = lean_ctor_get(v_v_3980_, 6);
v_lawfulOrderLTInst_x3f_3988_ = lean_ctor_get(v_v_3980_, 7);
v_isPreorderInst_x3f_3989_ = lean_ctor_get(v_v_3980_, 8);
v_orderedAddInst_x3f_3990_ = lean_ctor_get(v_v_3980_, 9);
v_isLinearInst_x3f_3991_ = lean_ctor_get(v_v_3980_, 10);
v_noNatDivInst_x3f_3992_ = lean_ctor_get(v_v_3980_, 11);
v_ringInst_x3f_3993_ = lean_ctor_get(v_v_3980_, 12);
v_commRingInst_x3f_3994_ = lean_ctor_get(v_v_3980_, 13);
v_orderedRingInst_x3f_3995_ = lean_ctor_get(v_v_3980_, 14);
v_fieldInst_x3f_3996_ = lean_ctor_get(v_v_3980_, 15);
v_charInst_x3f_3997_ = lean_ctor_get(v_v_3980_, 16);
v_zero_3998_ = lean_ctor_get(v_v_3980_, 17);
v_ofNatZero_3999_ = lean_ctor_get(v_v_3980_, 18);
v_one_x3f_4000_ = lean_ctor_get(v_v_3980_, 19);
v_leFn_x3f_4001_ = lean_ctor_get(v_v_3980_, 20);
v_ltFn_x3f_4002_ = lean_ctor_get(v_v_3980_, 21);
v_addFn_4003_ = lean_ctor_get(v_v_3980_, 22);
v_zsmulFn_4004_ = lean_ctor_get(v_v_3980_, 23);
v_nsmulFn_4005_ = lean_ctor_get(v_v_3980_, 24);
v_zsmulFn_x3f_4006_ = lean_ctor_get(v_v_3980_, 25);
v_nsmulFn_x3f_4007_ = lean_ctor_get(v_v_3980_, 26);
v_homomulFn_x3f_4008_ = lean_ctor_get(v_v_3980_, 27);
v_subFn_4009_ = lean_ctor_get(v_v_3980_, 28);
v_negFn_4010_ = lean_ctor_get(v_v_3980_, 29);
v_vars_4011_ = lean_ctor_get(v_v_3980_, 30);
v_varMap_4012_ = lean_ctor_get(v_v_3980_, 31);
v_lowers_4013_ = lean_ctor_get(v_v_3980_, 32);
v_uppers_4014_ = lean_ctor_get(v_v_3980_, 33);
v_diseqs_4015_ = lean_ctor_get(v_v_3980_, 34);
v_assignment_4016_ = lean_ctor_get(v_v_3980_, 35);
v_caseSplits_4017_ = lean_ctor_get_uint8(v_v_3980_, sizeof(void*)*42);
v_conflict_x3f_4018_ = lean_ctor_get(v_v_3980_, 36);
v_diseqSplits_4019_ = lean_ctor_get(v_v_3980_, 37);
v_elimEqs_4020_ = lean_ctor_get(v_v_3980_, 38);
v_elimStack_4021_ = lean_ctor_get(v_v_3980_, 39);
v_occurs_4022_ = lean_ctor_get(v_v_3980_, 40);
v_ignored_4023_ = lean_ctor_get(v_v_3980_, 41);
v_isSharedCheck_4038_ = !lean_is_exclusive(v_v_3980_);
if (v_isSharedCheck_4038_ == 0)
{
v___x_4025_ = v_v_3980_;
v_isShared_4026_ = v_isSharedCheck_4038_;
goto v_resetjp_4024_;
}
else
{
lean_inc(v_ignored_4023_);
lean_inc(v_occurs_4022_);
lean_inc(v_elimStack_4021_);
lean_inc(v_elimEqs_4020_);
lean_inc(v_diseqSplits_4019_);
lean_inc(v_conflict_x3f_4018_);
lean_inc(v_assignment_4016_);
lean_inc(v_diseqs_4015_);
lean_inc(v_uppers_4014_);
lean_inc(v_lowers_4013_);
lean_inc(v_varMap_4012_);
lean_inc(v_vars_4011_);
lean_inc(v_negFn_4010_);
lean_inc(v_subFn_4009_);
lean_inc(v_homomulFn_x3f_4008_);
lean_inc(v_nsmulFn_x3f_4007_);
lean_inc(v_zsmulFn_x3f_4006_);
lean_inc(v_nsmulFn_4005_);
lean_inc(v_zsmulFn_4004_);
lean_inc(v_addFn_4003_);
lean_inc(v_ltFn_x3f_4002_);
lean_inc(v_leFn_x3f_4001_);
lean_inc(v_one_x3f_4000_);
lean_inc(v_ofNatZero_3999_);
lean_inc(v_zero_3998_);
lean_inc(v_charInst_x3f_3997_);
lean_inc(v_fieldInst_x3f_3996_);
lean_inc(v_orderedRingInst_x3f_3995_);
lean_inc(v_commRingInst_x3f_3994_);
lean_inc(v_ringInst_x3f_3993_);
lean_inc(v_noNatDivInst_x3f_3992_);
lean_inc(v_isLinearInst_x3f_3991_);
lean_inc(v_orderedAddInst_x3f_3990_);
lean_inc(v_isPreorderInst_x3f_3989_);
lean_inc(v_lawfulOrderLTInst_x3f_3988_);
lean_inc(v_ltInst_x3f_3987_);
lean_inc(v_leInst_x3f_3986_);
lean_inc(v_intModuleInst_3985_);
lean_inc(v_u_3984_);
lean_inc(v_type_3983_);
lean_inc(v_ringId_x3f_3982_);
lean_inc(v_id_3981_);
lean_dec(v_v_3980_);
v___x_4025_ = lean_box(0);
v_isShared_4026_ = v_isSharedCheck_4038_;
goto v_resetjp_4024_;
}
v_resetjp_4024_:
{
lean_object* v___x_4027_; lean_object* v_xs_x27_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4032_; 
v___x_4027_ = lean_box(0);
v_xs_x27_4028_ = lean_array_fset(v_structs_3967_, v_a_3964_, v___x_4027_);
v___x_4029_ = lean_box(1);
v___x_4030_ = l_Lean_PersistentArray_set___redArg(v_occurs_4022_, v_x_3965_, v___x_4029_);
if (v_isShared_4026_ == 0)
{
lean_ctor_set(v___x_4025_, 40, v___x_4030_);
v___x_4032_ = v___x_4025_;
goto v_reusejp_4031_;
}
else
{
lean_object* v_reuseFailAlloc_4037_; 
v_reuseFailAlloc_4037_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_4037_, 0, v_id_3981_);
lean_ctor_set(v_reuseFailAlloc_4037_, 1, v_ringId_x3f_3982_);
lean_ctor_set(v_reuseFailAlloc_4037_, 2, v_type_3983_);
lean_ctor_set(v_reuseFailAlloc_4037_, 3, v_u_3984_);
lean_ctor_set(v_reuseFailAlloc_4037_, 4, v_intModuleInst_3985_);
lean_ctor_set(v_reuseFailAlloc_4037_, 5, v_leInst_x3f_3986_);
lean_ctor_set(v_reuseFailAlloc_4037_, 6, v_ltInst_x3f_3987_);
lean_ctor_set(v_reuseFailAlloc_4037_, 7, v_lawfulOrderLTInst_x3f_3988_);
lean_ctor_set(v_reuseFailAlloc_4037_, 8, v_isPreorderInst_x3f_3989_);
lean_ctor_set(v_reuseFailAlloc_4037_, 9, v_orderedAddInst_x3f_3990_);
lean_ctor_set(v_reuseFailAlloc_4037_, 10, v_isLinearInst_x3f_3991_);
lean_ctor_set(v_reuseFailAlloc_4037_, 11, v_noNatDivInst_x3f_3992_);
lean_ctor_set(v_reuseFailAlloc_4037_, 12, v_ringInst_x3f_3993_);
lean_ctor_set(v_reuseFailAlloc_4037_, 13, v_commRingInst_x3f_3994_);
lean_ctor_set(v_reuseFailAlloc_4037_, 14, v_orderedRingInst_x3f_3995_);
lean_ctor_set(v_reuseFailAlloc_4037_, 15, v_fieldInst_x3f_3996_);
lean_ctor_set(v_reuseFailAlloc_4037_, 16, v_charInst_x3f_3997_);
lean_ctor_set(v_reuseFailAlloc_4037_, 17, v_zero_3998_);
lean_ctor_set(v_reuseFailAlloc_4037_, 18, v_ofNatZero_3999_);
lean_ctor_set(v_reuseFailAlloc_4037_, 19, v_one_x3f_4000_);
lean_ctor_set(v_reuseFailAlloc_4037_, 20, v_leFn_x3f_4001_);
lean_ctor_set(v_reuseFailAlloc_4037_, 21, v_ltFn_x3f_4002_);
lean_ctor_set(v_reuseFailAlloc_4037_, 22, v_addFn_4003_);
lean_ctor_set(v_reuseFailAlloc_4037_, 23, v_zsmulFn_4004_);
lean_ctor_set(v_reuseFailAlloc_4037_, 24, v_nsmulFn_4005_);
lean_ctor_set(v_reuseFailAlloc_4037_, 25, v_zsmulFn_x3f_4006_);
lean_ctor_set(v_reuseFailAlloc_4037_, 26, v_nsmulFn_x3f_4007_);
lean_ctor_set(v_reuseFailAlloc_4037_, 27, v_homomulFn_x3f_4008_);
lean_ctor_set(v_reuseFailAlloc_4037_, 28, v_subFn_4009_);
lean_ctor_set(v_reuseFailAlloc_4037_, 29, v_negFn_4010_);
lean_ctor_set(v_reuseFailAlloc_4037_, 30, v_vars_4011_);
lean_ctor_set(v_reuseFailAlloc_4037_, 31, v_varMap_4012_);
lean_ctor_set(v_reuseFailAlloc_4037_, 32, v_lowers_4013_);
lean_ctor_set(v_reuseFailAlloc_4037_, 33, v_uppers_4014_);
lean_ctor_set(v_reuseFailAlloc_4037_, 34, v_diseqs_4015_);
lean_ctor_set(v_reuseFailAlloc_4037_, 35, v_assignment_4016_);
lean_ctor_set(v_reuseFailAlloc_4037_, 36, v_conflict_x3f_4018_);
lean_ctor_set(v_reuseFailAlloc_4037_, 37, v_diseqSplits_4019_);
lean_ctor_set(v_reuseFailAlloc_4037_, 38, v_elimEqs_4020_);
lean_ctor_set(v_reuseFailAlloc_4037_, 39, v_elimStack_4021_);
lean_ctor_set(v_reuseFailAlloc_4037_, 40, v___x_4030_);
lean_ctor_set(v_reuseFailAlloc_4037_, 41, v_ignored_4023_);
lean_ctor_set_uint8(v_reuseFailAlloc_4037_, sizeof(void*)*42, v_caseSplits_4017_);
v___x_4032_ = v_reuseFailAlloc_4037_;
goto v_reusejp_4031_;
}
v_reusejp_4031_:
{
lean_object* v___x_4033_; lean_object* v___x_4035_; 
v___x_4033_ = lean_array_fset(v_xs_x27_4028_, v_a_3964_, v___x_4032_);
if (v_isShared_3979_ == 0)
{
lean_ctor_set(v___x_3978_, 0, v___x_4033_);
v___x_4035_ = v___x_3978_;
goto v_reusejp_4034_;
}
else
{
lean_object* v_reuseFailAlloc_4036_; 
v_reuseFailAlloc_4036_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_4036_, 0, v___x_4033_);
lean_ctor_set(v_reuseFailAlloc_4036_, 1, v_typeIdOf_3968_);
lean_ctor_set(v_reuseFailAlloc_4036_, 2, v_exprToStructId_3969_);
lean_ctor_set(v_reuseFailAlloc_4036_, 3, v_exprToStructIdEntries_3970_);
lean_ctor_set(v_reuseFailAlloc_4036_, 4, v_forbiddenNatModules_3971_);
lean_ctor_set(v_reuseFailAlloc_4036_, 5, v_natStructs_3972_);
lean_ctor_set(v_reuseFailAlloc_4036_, 6, v_natTypeIdOf_3973_);
lean_ctor_set(v_reuseFailAlloc_4036_, 7, v_exprToNatStructId_3974_);
v___x_4035_ = v_reuseFailAlloc_4036_;
goto v_reusejp_4034_;
}
v_reusejp_4034_:
{
return v___x_4035_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed(lean_object* v_a_4048_, lean_object* v_x_4049_, lean_object* v_s_4050_){
_start:
{
lean_object* v_res_4051_; 
v_res_4051_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(v_a_4048_, v_x_4049_, v_s_4050_);
lean_dec(v_x_4049_);
lean_dec(v_a_4048_);
return v_res_4051_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(lean_object* v_a_4052_, lean_object* v_x_4053_, lean_object* v_c_4054_, lean_object* v_init_4055_, lean_object* v_x_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_){
_start:
{
if (!lean_is_scalar(v_x_4056_))
{
lean_object* v_k_4069_; lean_object* v_l_4070_; lean_object* v_r_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
v_k_4069_ = lean_ctor_get(v_x_4056_, 1);
lean_inc(v_k_4069_);
v_l_4070_ = lean_ctor_get(v_x_4056_, 3);
lean_inc(v_l_4070_);
v_r_4071_ = lean_ctor_get(v_x_4056_, 4);
lean_inc(v_r_4071_);
lean_dec_ref_known(v_x_4056_, 5);
v___x_4072_ = lean_box(0);
lean_inc_ref(v_c_4054_);
lean_inc(v_x_4053_);
lean_inc(v_a_4052_);
v___x_4073_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_4052_, v_x_4053_, v_c_4054_, v_init_4055_, v_l_4070_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_, v___y_4061_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_);
if (lean_ptr_tag(v___x_4073_) == 0)
{
lean_object* v___x_4074_; 
lean_dec_ref_known(v___x_4073_, 1);
lean_inc_ref(v_c_4054_);
lean_inc(v_x_4053_);
lean_inc(v_a_4052_);
v___x_4074_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_4052_, v_x_4053_, v_c_4054_, v_k_4069_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_, v___y_4061_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_);
if (lean_ptr_tag(v___x_4074_) == 0)
{
lean_dec_ref_known(v___x_4074_, 1);
v_init_4055_ = v___x_4072_;
v_x_4056_ = v_r_4071_;
goto _start;
}
else
{
lean_object* v_a_4076_; lean_object* v___x_4078_; uint8_t v_isShared_4079_; uint8_t v_isSharedCheck_4083_; 
lean_dec(v_r_4071_);
lean_dec_ref(v_c_4054_);
lean_dec(v_x_4053_);
lean_dec(v_a_4052_);
v_a_4076_ = lean_ctor_get(v___x_4074_, 0);
v_isSharedCheck_4083_ = !lean_is_exclusive(v___x_4074_);
if (v_isSharedCheck_4083_ == 0)
{
v___x_4078_ = v___x_4074_;
v_isShared_4079_ = v_isSharedCheck_4083_;
goto v_resetjp_4077_;
}
else
{
lean_inc(v_a_4076_);
lean_dec(v___x_4074_);
v___x_4078_ = lean_box(0);
v_isShared_4079_ = v_isSharedCheck_4083_;
goto v_resetjp_4077_;
}
v_resetjp_4077_:
{
lean_object* v___x_4081_; 
if (v_isShared_4079_ == 0)
{
v___x_4081_ = v___x_4078_;
goto v_reusejp_4080_;
}
else
{
lean_object* v_reuseFailAlloc_4082_; 
v_reuseFailAlloc_4082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4082_, 0, v_a_4076_);
v___x_4081_ = v_reuseFailAlloc_4082_;
goto v_reusejp_4080_;
}
v_reusejp_4080_:
{
return v___x_4081_;
}
}
}
}
else
{
lean_dec(v_r_4071_);
lean_dec(v_k_4069_);
lean_dec_ref(v_c_4054_);
lean_dec(v_x_4053_);
lean_dec(v_a_4052_);
return v___x_4073_;
}
}
else
{
lean_object* v___x_4084_; lean_object* v___x_4085_; 
lean_dec_ref(v_c_4054_);
lean_dec(v_x_4053_);
lean_dec(v_a_4052_);
v___x_4084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4084_, 0, v_init_4055_);
v___x_4085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4085_, 0, v___x_4084_);
return v___x_4085_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0___boxed(lean_object** _args){
lean_object* v_a_4086_ = _args[0];
lean_object* v_x_4087_ = _args[1];
lean_object* v_c_4088_ = _args[2];
lean_object* v_init_4089_ = _args[3];
lean_object* v_x_4090_ = _args[4];
lean_object* v___y_4091_ = _args[5];
lean_object* v___y_4092_ = _args[6];
lean_object* v___y_4093_ = _args[7];
lean_object* v___y_4094_ = _args[8];
lean_object* v___y_4095_ = _args[9];
lean_object* v___y_4096_ = _args[10];
lean_object* v___y_4097_ = _args[11];
lean_object* v___y_4098_ = _args[12];
lean_object* v___y_4099_ = _args[13];
lean_object* v___y_4100_ = _args[14];
lean_object* v___y_4101_ = _args[15];
lean_object* v___y_4102_ = _args[16];
_start:
{
lean_object* v_res_4103_; 
v_res_4103_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_4086_, v_x_4087_, v_c_4088_, v_init_4089_, v_x_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_);
lean_dec(v___y_4101_);
lean_dec_ref(v___y_4100_);
lean_dec(v___y_4099_);
lean_dec_ref(v___y_4098_);
lean_dec(v___y_4097_);
lean_dec_ref(v___y_4096_);
lean_dec(v___y_4095_);
lean_dec_ref(v___y_4094_);
lean_dec(v___y_4093_);
lean_dec(v___y_4092_);
lean_dec(v___y_4091_);
return v_res_4103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(lean_object* v_a_4104_, lean_object* v_x_4105_, lean_object* v_c_4106_, lean_object* v_a_4107_, lean_object* v_a_4108_, lean_object* v_a_4109_, lean_object* v_a_4110_, lean_object* v_a_4111_, lean_object* v_a_4112_, lean_object* v_a_4113_, lean_object* v_a_4114_, lean_object* v_a_4115_, lean_object* v_a_4116_, lean_object* v_a_4117_){
_start:
{
lean_object* v___f_4119_; lean_object* v___x_4120_; 
lean_inc(v_x_4105_);
lean_inc(v_a_4107_);
v___f_4119_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4119_, 0, v_a_4107_);
lean_closure_set(v___f_4119_, 1, v_x_4105_);
v___x_4120_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_4107_, v_a_4108_, v_a_4109_, v_a_4110_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_, v_a_4115_, v_a_4116_, v_a_4117_);
if (lean_ptr_tag(v___x_4120_) == 0)
{
lean_object* v_a_4121_; lean_object* v___y_4123_; lean_object* v_occurs_4145_; lean_object* v_size_4146_; lean_object* v___x_4147_; uint8_t v___x_4148_; 
v_a_4121_ = lean_ctor_get(v___x_4120_, 0);
lean_inc(v_a_4121_);
lean_dec_ref_known(v___x_4120_, 1);
v_occurs_4145_ = lean_ctor_get(v_a_4121_, 40);
lean_inc_ref(v_occurs_4145_);
lean_dec(v_a_4121_);
v_size_4146_ = lean_ctor_get(v_occurs_4145_, 2);
v___x_4147_ = lean_box(1);
v___x_4148_ = lean_nat_dec_lt(v_x_4105_, v_size_4146_);
if (v___x_4148_ == 0)
{
lean_object* v___x_4149_; 
lean_dec_ref(v_occurs_4145_);
v___x_4149_ = l_outOfBounds___redArg(v___x_4147_);
v___y_4123_ = v___x_4149_;
goto v___jp_4122_;
}
else
{
lean_object* v___x_4150_; 
v___x_4150_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4147_, v_occurs_4145_, v_x_4105_);
lean_dec_ref(v_occurs_4145_);
v___y_4123_ = v___x_4150_;
goto v___jp_4122_;
}
v___jp_4122_:
{
lean_object* v___x_4124_; lean_object* v___x_4125_; 
v___x_4124_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_4125_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_4124_, v___f_4119_, v_a_4108_);
if (lean_ptr_tag(v___x_4125_) == 0)
{
lean_object* v___x_4126_; 
lean_dec_ref_known(v___x_4125_, 1);
lean_inc_ref(v_c_4106_);
lean_inc_n(v_x_4105_, 2);
lean_inc(v_a_4104_);
v___x_4126_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_4104_, v_x_4105_, v_c_4106_, v_x_4105_, v_a_4107_, v_a_4108_, v_a_4109_, v_a_4110_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_, v_a_4115_, v_a_4116_, v_a_4117_);
if (lean_ptr_tag(v___x_4126_) == 0)
{
lean_object* v___x_4127_; lean_object* v___x_4128_; 
lean_dec_ref_known(v___x_4126_, 1);
v___x_4127_ = lean_box(0);
v___x_4128_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_4104_, v_x_4105_, v_c_4106_, v___x_4127_, v___y_4123_, v_a_4107_, v_a_4108_, v_a_4109_, v_a_4110_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_, v_a_4115_, v_a_4116_, v_a_4117_);
if (lean_ptr_tag(v___x_4128_) == 0)
{
lean_object* v___x_4130_; uint8_t v_isShared_4131_; uint8_t v_isSharedCheck_4135_; 
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4128_);
if (v_isSharedCheck_4135_ == 0)
{
lean_object* v_unused_4136_; 
v_unused_4136_ = lean_ctor_get(v___x_4128_, 0);
lean_dec(v_unused_4136_);
v___x_4130_ = v___x_4128_;
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
else
{
lean_dec(v___x_4128_);
v___x_4130_ = lean_box(0);
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
v_resetjp_4129_:
{
lean_object* v___x_4133_; 
if (v_isShared_4131_ == 0)
{
lean_ctor_set(v___x_4130_, 0, v___x_4127_);
v___x_4133_ = v___x_4130_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v___x_4127_);
v___x_4133_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
return v___x_4133_;
}
}
}
else
{
lean_object* v_a_4137_; lean_object* v___x_4139_; uint8_t v_isShared_4140_; uint8_t v_isSharedCheck_4144_; 
v_a_4137_ = lean_ctor_get(v___x_4128_, 0);
v_isSharedCheck_4144_ = !lean_is_exclusive(v___x_4128_);
if (v_isSharedCheck_4144_ == 0)
{
v___x_4139_ = v___x_4128_;
v_isShared_4140_ = v_isSharedCheck_4144_;
goto v_resetjp_4138_;
}
else
{
lean_inc(v_a_4137_);
lean_dec(v___x_4128_);
v___x_4139_ = lean_box(0);
v_isShared_4140_ = v_isSharedCheck_4144_;
goto v_resetjp_4138_;
}
v_resetjp_4138_:
{
lean_object* v___x_4142_; 
if (v_isShared_4140_ == 0)
{
v___x_4142_ = v___x_4139_;
goto v_reusejp_4141_;
}
else
{
lean_object* v_reuseFailAlloc_4143_; 
v_reuseFailAlloc_4143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4143_, 0, v_a_4137_);
v___x_4142_ = v_reuseFailAlloc_4143_;
goto v_reusejp_4141_;
}
v_reusejp_4141_:
{
return v___x_4142_;
}
}
}
}
else
{
lean_dec(v___y_4123_);
lean_dec_ref(v_c_4106_);
lean_dec(v_x_4105_);
lean_dec(v_a_4104_);
return v___x_4126_;
}
}
else
{
lean_dec(v___y_4123_);
lean_dec_ref(v_c_4106_);
lean_dec(v_x_4105_);
lean_dec(v_a_4104_);
return v___x_4125_;
}
}
}
else
{
lean_object* v_a_4151_; lean_object* v___x_4153_; uint8_t v_isShared_4154_; uint8_t v_isSharedCheck_4158_; 
lean_dec_ref(v___f_4119_);
lean_dec_ref(v_c_4106_);
lean_dec(v_x_4105_);
lean_dec(v_a_4104_);
v_a_4151_ = lean_ctor_get(v___x_4120_, 0);
v_isSharedCheck_4158_ = !lean_is_exclusive(v___x_4120_);
if (v_isSharedCheck_4158_ == 0)
{
v___x_4153_ = v___x_4120_;
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
else
{
lean_inc(v_a_4151_);
lean_dec(v___x_4120_);
v___x_4153_ = lean_box(0);
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
v_resetjp_4152_:
{
lean_object* v___x_4156_; 
if (v_isShared_4154_ == 0)
{
v___x_4156_ = v___x_4153_;
goto v_reusejp_4155_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v_a_4151_);
v___x_4156_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4155_;
}
v_reusejp_4155_:
{
return v___x_4156_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___boxed(lean_object* v_a_4159_, lean_object* v_x_4160_, lean_object* v_c_4161_, lean_object* v_a_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_, lean_object* v_a_4166_, lean_object* v_a_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_){
_start:
{
lean_object* v_res_4174_; 
v_res_4174_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(v_a_4159_, v_x_4160_, v_c_4161_, v_a_4162_, v_a_4163_, v_a_4164_, v_a_4165_, v_a_4166_, v_a_4167_, v_a_4168_, v_a_4169_, v_a_4170_, v_a_4171_, v_a_4172_);
lean_dec(v_a_4172_);
lean_dec_ref(v_a_4171_);
lean_dec(v_a_4170_);
lean_dec_ref(v_a_4169_);
lean_dec(v_a_4168_);
lean_dec_ref(v_a_4167_);
lean_dec(v_a_4166_);
lean_dec_ref(v_a_4165_);
lean_dec(v_a_4164_);
lean_dec(v_a_4163_);
lean_dec(v_a_4162_);
return v_res_4174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(lean_object* v_c_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_, lean_object* v_a_4178_, lean_object* v_a_4179_, lean_object* v_a_4180_, lean_object* v_a_4181_, lean_object* v_a_4182_, lean_object* v_a_4183_, lean_object* v_a_4184_, lean_object* v_a_4185_, lean_object* v_a_4186_){
_start:
{
lean_object* v_p_4192_; 
v_p_4192_ = lean_ctor_get(v_c_4175_, 0);
if (lean_obj_tag(v_p_4192_) == 1)
{
lean_object* v_k_4193_; lean_object* v_v_4194_; lean_object* v_p_4195_; lean_object* v_y_4197_; lean_object* v___y_4198_; lean_object* v___y_4199_; lean_object* v___y_4200_; lean_object* v___y_4201_; lean_object* v___y_4202_; lean_object* v___y_4203_; lean_object* v___y_4204_; lean_object* v___y_4205_; lean_object* v___y_4206_; lean_object* v___y_4207_; lean_object* v___y_4208_; lean_object* v___x_4246_; lean_object* v___x_4247_; uint8_t v___x_4248_; 
v_k_4193_ = lean_ctor_get(v_p_4192_, 0);
v_v_4194_ = lean_ctor_get(v_p_4192_, 1);
v_p_4195_ = lean_ctor_get(v_p_4192_, 2);
v___x_4246_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_4247_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_4248_ = lean_int_dec_eq(v_k_4193_, v___x_4247_);
if (v___x_4248_ == 0)
{
uint8_t v___x_4249_; 
v___x_4249_ = lean_int_dec_eq(v_k_4193_, v___x_4246_);
if (v___x_4249_ == 0)
{
goto v___jp_4188_;
}
else
{
if (lean_obj_tag(v_p_4195_) == 1)
{
lean_object* v_k_4250_; lean_object* v_v_4251_; lean_object* v_p_4252_; uint8_t v___x_4253_; 
v_k_4250_ = lean_ctor_get(v_p_4195_, 0);
v_v_4251_ = lean_ctor_get(v_p_4195_, 1);
v_p_4252_ = lean_ctor_get(v_p_4195_, 2);
v___x_4253_ = lean_int_dec_eq(v_k_4250_, v___x_4247_);
if (v___x_4253_ == 0)
{
goto v___jp_4188_;
}
else
{
if (lean_obj_tag(v_p_4252_) == 0)
{
v_y_4197_ = v_v_4251_;
v___y_4198_ = v_a_4176_;
v___y_4199_ = v_a_4177_;
v___y_4200_ = v_a_4178_;
v___y_4201_ = v_a_4179_;
v___y_4202_ = v_a_4180_;
v___y_4203_ = v_a_4181_;
v___y_4204_ = v_a_4182_;
v___y_4205_ = v_a_4183_;
v___y_4206_ = v_a_4184_;
v___y_4207_ = v_a_4185_;
v___y_4208_ = v_a_4186_;
goto v___jp_4196_;
}
else
{
goto v___jp_4188_;
}
}
}
else
{
goto v___jp_4188_;
}
}
}
else
{
if (lean_obj_tag(v_p_4195_) == 1)
{
lean_object* v_k_4254_; lean_object* v_v_4255_; lean_object* v_p_4256_; uint8_t v___x_4257_; 
v_k_4254_ = lean_ctor_get(v_p_4195_, 0);
v_v_4255_ = lean_ctor_get(v_p_4195_, 1);
v_p_4256_ = lean_ctor_get(v_p_4195_, 2);
v___x_4257_ = lean_int_dec_eq(v_k_4254_, v___x_4246_);
if (v___x_4257_ == 0)
{
goto v___jp_4188_;
}
else
{
if (lean_obj_tag(v_p_4256_) == 0)
{
v_y_4197_ = v_v_4255_;
v___y_4198_ = v_a_4176_;
v___y_4199_ = v_a_4177_;
v___y_4200_ = v_a_4178_;
v___y_4201_ = v_a_4179_;
v___y_4202_ = v_a_4180_;
v___y_4203_ = v_a_4181_;
v___y_4204_ = v_a_4182_;
v___y_4205_ = v_a_4183_;
v___y_4206_ = v_a_4184_;
v___y_4207_ = v_a_4185_;
v___y_4208_ = v_a_4186_;
goto v___jp_4196_;
}
else
{
goto v___jp_4188_;
}
}
}
else
{
goto v___jp_4188_;
}
}
v___jp_4196_:
{
lean_object* v___x_4209_; 
v___x_4209_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_v_4194_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_);
if (lean_ptr_tag(v___x_4209_) == 0)
{
lean_object* v_a_4210_; lean_object* v___x_4211_; 
v_a_4210_ = lean_ctor_get(v___x_4209_, 0);
lean_inc(v_a_4210_);
lean_dec_ref_known(v___x_4209_, 1);
v___x_4211_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_y_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_);
if (lean_ptr_tag(v___x_4211_) == 0)
{
lean_object* v_a_4212_; lean_object* v___x_4213_; 
v_a_4212_ = lean_ctor_get(v___x_4211_, 0);
lean_inc(v_a_4212_);
lean_dec_ref_known(v___x_4211_, 1);
v___x_4213_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_4210_, v_a_4212_, v___y_4199_);
lean_dec(v_a_4212_);
lean_dec(v_a_4210_);
if (lean_ptr_tag(v___x_4213_) == 0)
{
lean_object* v_a_4214_; lean_object* v___x_4216_; uint8_t v_isShared_4217_; uint8_t v_isSharedCheck_4229_; 
v_a_4214_ = lean_ctor_get(v___x_4213_, 0);
v_isSharedCheck_4229_ = !lean_is_exclusive(v___x_4213_);
if (v_isSharedCheck_4229_ == 0)
{
v___x_4216_ = v___x_4213_;
v_isShared_4217_ = v_isSharedCheck_4229_;
goto v_resetjp_4215_;
}
else
{
lean_inc(v_a_4214_);
lean_dec(v___x_4213_);
v___x_4216_ = lean_box(0);
v_isShared_4217_ = v_isSharedCheck_4229_;
goto v_resetjp_4215_;
}
v_resetjp_4215_:
{
uint8_t v___x_4218_; 
v___x_4218_ = lean_unbox(v_a_4214_);
lean_dec(v_a_4214_);
if (v___x_4218_ == 0)
{
uint8_t v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4222_; 
v___x_4219_ = 1;
v___x_4220_ = lean_box(v___x_4219_);
if (v_isShared_4217_ == 0)
{
lean_ctor_set(v___x_4216_, 0, v___x_4220_);
v___x_4222_ = v___x_4216_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v___x_4220_);
v___x_4222_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
return v___x_4222_;
}
}
else
{
uint8_t v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4227_; 
v___x_4224_ = 0;
v___x_4225_ = lean_box(v___x_4224_);
if (v_isShared_4217_ == 0)
{
lean_ctor_set(v___x_4216_, 0, v___x_4225_);
v___x_4227_ = v___x_4216_;
goto v_reusejp_4226_;
}
else
{
lean_object* v_reuseFailAlloc_4228_; 
v_reuseFailAlloc_4228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4228_, 0, v___x_4225_);
v___x_4227_ = v_reuseFailAlloc_4228_;
goto v_reusejp_4226_;
}
v_reusejp_4226_:
{
return v___x_4227_;
}
}
}
}
else
{
return v___x_4213_;
}
}
else
{
lean_object* v_a_4230_; lean_object* v___x_4232_; uint8_t v_isShared_4233_; uint8_t v_isSharedCheck_4237_; 
lean_dec(v_a_4210_);
v_a_4230_ = lean_ctor_get(v___x_4211_, 0);
v_isSharedCheck_4237_ = !lean_is_exclusive(v___x_4211_);
if (v_isSharedCheck_4237_ == 0)
{
v___x_4232_ = v___x_4211_;
v_isShared_4233_ = v_isSharedCheck_4237_;
goto v_resetjp_4231_;
}
else
{
lean_inc(v_a_4230_);
lean_dec(v___x_4211_);
v___x_4232_ = lean_box(0);
v_isShared_4233_ = v_isSharedCheck_4237_;
goto v_resetjp_4231_;
}
v_resetjp_4231_:
{
lean_object* v___x_4235_; 
if (v_isShared_4233_ == 0)
{
v___x_4235_ = v___x_4232_;
goto v_reusejp_4234_;
}
else
{
lean_object* v_reuseFailAlloc_4236_; 
v_reuseFailAlloc_4236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4236_, 0, v_a_4230_);
v___x_4235_ = v_reuseFailAlloc_4236_;
goto v_reusejp_4234_;
}
v_reusejp_4234_:
{
return v___x_4235_;
}
}
}
}
else
{
lean_object* v_a_4238_; lean_object* v___x_4240_; uint8_t v_isShared_4241_; uint8_t v_isSharedCheck_4245_; 
v_a_4238_ = lean_ctor_get(v___x_4209_, 0);
v_isSharedCheck_4245_ = !lean_is_exclusive(v___x_4209_);
if (v_isSharedCheck_4245_ == 0)
{
v___x_4240_ = v___x_4209_;
v_isShared_4241_ = v_isSharedCheck_4245_;
goto v_resetjp_4239_;
}
else
{
lean_inc(v_a_4238_);
lean_dec(v___x_4209_);
v___x_4240_ = lean_box(0);
v_isShared_4241_ = v_isSharedCheck_4245_;
goto v_resetjp_4239_;
}
v_resetjp_4239_:
{
lean_object* v___x_4243_; 
if (v_isShared_4241_ == 0)
{
v___x_4243_ = v___x_4240_;
goto v_reusejp_4242_;
}
else
{
lean_object* v_reuseFailAlloc_4244_; 
v_reuseFailAlloc_4244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4244_, 0, v_a_4238_);
v___x_4243_ = v_reuseFailAlloc_4244_;
goto v_reusejp_4242_;
}
v_reusejp_4242_:
{
return v___x_4243_;
}
}
}
}
}
else
{
goto v___jp_4188_;
}
v___jp_4188_:
{
uint8_t v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; 
v___x_4189_ = 0;
v___x_4190_ = lean_box(v___x_4189_);
v___x_4191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4190_);
return v___x_4191_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq___boxed(lean_object* v_c_4258_, lean_object* v_a_4259_, lean_object* v_a_4260_, lean_object* v_a_4261_, lean_object* v_a_4262_, lean_object* v_a_4263_, lean_object* v_a_4264_, lean_object* v_a_4265_, lean_object* v_a_4266_, lean_object* v_a_4267_, lean_object* v_a_4268_, lean_object* v_a_4269_, lean_object* v_a_4270_){
_start:
{
lean_object* v_res_4271_; 
v_res_4271_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(v_c_4258_, v_a_4259_, v_a_4260_, v_a_4261_, v_a_4262_, v_a_4263_, v_a_4264_, v_a_4265_, v_a_4266_, v_a_4267_, v_a_4268_, v_a_4269_);
lean_dec(v_a_4269_);
lean_dec_ref(v_a_4268_);
lean_dec(v_a_4267_);
lean_dec_ref(v_a_4266_);
lean_dec(v_a_4265_);
lean_dec_ref(v_a_4264_);
lean_dec(v_a_4263_);
lean_dec_ref(v_a_4262_);
lean_dec(v_a_4261_);
lean_dec(v_a_4260_);
lean_dec(v_a_4259_);
lean_dec_ref(v_c_4258_);
return v_res_4271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(lean_object* v_c_4272_){
_start:
{
lean_object* v_p_4274_; 
v_p_4274_ = lean_ctor_get(v_c_4272_, 0);
if (lean_obj_tag(v_p_4274_) == 1)
{
lean_object* v_k_4275_; lean_object* v___x_4276_; uint8_t v___x_4277_; 
v_k_4275_ = lean_ctor_get(v_p_4274_, 0);
v___x_4276_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_4277_ = lean_int_dec_lt(v_k_4275_, v___x_4276_);
if (v___x_4277_ == 0)
{
lean_object* v___x_4278_; 
v___x_4278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4278_, 0, v_c_4272_);
return v___x_4278_;
}
else
{
lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; 
v___x_4279_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
lean_inc_ref(v_p_4274_);
v___x_4280_ = l_Lean_Grind_Linarith_Poly_mul(v_p_4274_, v___x_4279_);
v___x_4281_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4281_, 0, v_c_4272_);
v___x_4282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4282_, 0, v___x_4280_);
lean_ctor_set(v___x_4282_, 1, v___x_4281_);
v___x_4283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4283_, 0, v___x_4282_);
return v___x_4283_;
}
}
else
{
lean_object* v___x_4284_; 
v___x_4284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4284_, 0, v_c_4272_);
return v___x_4284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg___boxed(lean_object* v_c_4285_, lean_object* v_a_4286_){
_start:
{
lean_object* v_res_4287_; 
v_res_4287_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v_c_4285_);
return v_res_4287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(lean_object* v_c_4288_, lean_object* v_a_4289_, lean_object* v_a_4290_, lean_object* v_a_4291_, lean_object* v_a_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_, lean_object* v_a_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_){
_start:
{
lean_object* v___x_4301_; 
v___x_4301_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v_c_4288_);
return v___x_4301_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___boxed(lean_object* v_c_4302_, lean_object* v_a_4303_, lean_object* v_a_4304_, lean_object* v_a_4305_, lean_object* v_a_4306_, lean_object* v_a_4307_, lean_object* v_a_4308_, lean_object* v_a_4309_, lean_object* v_a_4310_, lean_object* v_a_4311_, lean_object* v_a_4312_, lean_object* v_a_4313_, lean_object* v_a_4314_){
_start:
{
lean_object* v_res_4315_; 
v_res_4315_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(v_c_4302_, v_a_4303_, v_a_4304_, v_a_4305_, v_a_4306_, v_a_4307_, v_a_4308_, v_a_4309_, v_a_4310_, v_a_4311_, v_a_4312_, v_a_4313_);
lean_dec(v_a_4313_);
lean_dec_ref(v_a_4312_);
lean_dec(v_a_4311_);
lean_dec_ref(v_a_4310_);
lean_dec(v_a_4309_);
lean_dec_ref(v_a_4308_);
lean_dec(v_a_4307_);
lean_dec_ref(v_a_4306_);
lean_dec(v_a_4305_);
lean_dec(v_a_4304_);
lean_dec(v_a_4303_);
return v_res_4315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0(lean_object* v___y_4316_, lean_object* v_snd_4317_, lean_object* v_fst_4318_, lean_object* v_s_4319_){
_start:
{
lean_object* v_structs_4320_; lean_object* v_typeIdOf_4321_; lean_object* v_exprToStructId_4322_; lean_object* v_exprToStructIdEntries_4323_; lean_object* v_forbiddenNatModules_4324_; lean_object* v_natStructs_4325_; lean_object* v_natTypeIdOf_4326_; lean_object* v_exprToNatStructId_4327_; lean_object* v___x_4328_; uint8_t v___x_4329_; 
v_structs_4320_ = lean_ctor_get(v_s_4319_, 0);
v_typeIdOf_4321_ = lean_ctor_get(v_s_4319_, 1);
v_exprToStructId_4322_ = lean_ctor_get(v_s_4319_, 2);
v_exprToStructIdEntries_4323_ = lean_ctor_get(v_s_4319_, 3);
v_forbiddenNatModules_4324_ = lean_ctor_get(v_s_4319_, 4);
v_natStructs_4325_ = lean_ctor_get(v_s_4319_, 5);
v_natTypeIdOf_4326_ = lean_ctor_get(v_s_4319_, 6);
v_exprToNatStructId_4327_ = lean_ctor_get(v_s_4319_, 7);
v___x_4328_ = lean_array_get_size(v_structs_4320_);
v___x_4329_ = lean_nat_dec_lt(v___y_4316_, v___x_4328_);
if (v___x_4329_ == 0)
{
lean_dec(v_fst_4318_);
lean_dec_ref(v_snd_4317_);
return v_s_4319_;
}
else
{
lean_object* v___x_4331_; uint8_t v_isShared_4332_; uint8_t v_isSharedCheck_4393_; 
lean_inc_ref(v_exprToNatStructId_4327_);
lean_inc_ref(v_natTypeIdOf_4326_);
lean_inc_ref(v_natStructs_4325_);
lean_inc_ref(v_forbiddenNatModules_4324_);
lean_inc_ref(v_exprToStructIdEntries_4323_);
lean_inc_ref(v_exprToStructId_4322_);
lean_inc_ref(v_typeIdOf_4321_);
lean_inc_ref(v_structs_4320_);
v_isSharedCheck_4393_ = !lean_is_exclusive(v_s_4319_);
if (v_isSharedCheck_4393_ == 0)
{
lean_object* v_unused_4394_; lean_object* v_unused_4395_; lean_object* v_unused_4396_; lean_object* v_unused_4397_; lean_object* v_unused_4398_; lean_object* v_unused_4399_; lean_object* v_unused_4400_; lean_object* v_unused_4401_; 
v_unused_4394_ = lean_ctor_get(v_s_4319_, 7);
lean_dec(v_unused_4394_);
v_unused_4395_ = lean_ctor_get(v_s_4319_, 6);
lean_dec(v_unused_4395_);
v_unused_4396_ = lean_ctor_get(v_s_4319_, 5);
lean_dec(v_unused_4396_);
v_unused_4397_ = lean_ctor_get(v_s_4319_, 4);
lean_dec(v_unused_4397_);
v_unused_4398_ = lean_ctor_get(v_s_4319_, 3);
lean_dec(v_unused_4398_);
v_unused_4399_ = lean_ctor_get(v_s_4319_, 2);
lean_dec(v_unused_4399_);
v_unused_4400_ = lean_ctor_get(v_s_4319_, 1);
lean_dec(v_unused_4400_);
v_unused_4401_ = lean_ctor_get(v_s_4319_, 0);
lean_dec(v_unused_4401_);
v___x_4331_ = v_s_4319_;
v_isShared_4332_ = v_isSharedCheck_4393_;
goto v_resetjp_4330_;
}
else
{
lean_dec(v_s_4319_);
v___x_4331_ = lean_box(0);
v_isShared_4332_ = v_isSharedCheck_4393_;
goto v_resetjp_4330_;
}
v_resetjp_4330_:
{
lean_object* v_v_4333_; lean_object* v_id_4334_; lean_object* v_ringId_x3f_4335_; lean_object* v_type_4336_; lean_object* v_u_4337_; lean_object* v_intModuleInst_4338_; lean_object* v_leInst_x3f_4339_; lean_object* v_ltInst_x3f_4340_; lean_object* v_lawfulOrderLTInst_x3f_4341_; lean_object* v_isPreorderInst_x3f_4342_; lean_object* v_orderedAddInst_x3f_4343_; lean_object* v_isLinearInst_x3f_4344_; lean_object* v_noNatDivInst_x3f_4345_; lean_object* v_ringInst_x3f_4346_; lean_object* v_commRingInst_x3f_4347_; lean_object* v_orderedRingInst_x3f_4348_; lean_object* v_fieldInst_x3f_4349_; lean_object* v_charInst_x3f_4350_; lean_object* v_zero_4351_; lean_object* v_ofNatZero_4352_; lean_object* v_one_x3f_4353_; lean_object* v_leFn_x3f_4354_; lean_object* v_ltFn_x3f_4355_; lean_object* v_addFn_4356_; lean_object* v_zsmulFn_4357_; lean_object* v_nsmulFn_4358_; lean_object* v_zsmulFn_x3f_4359_; lean_object* v_nsmulFn_x3f_4360_; lean_object* v_homomulFn_x3f_4361_; lean_object* v_subFn_4362_; lean_object* v_negFn_4363_; lean_object* v_vars_4364_; lean_object* v_varMap_4365_; lean_object* v_lowers_4366_; lean_object* v_uppers_4367_; lean_object* v_diseqs_4368_; lean_object* v_assignment_4369_; uint8_t v_caseSplits_4370_; lean_object* v_conflict_x3f_4371_; lean_object* v_diseqSplits_4372_; lean_object* v_elimEqs_4373_; lean_object* v_elimStack_4374_; lean_object* v_occurs_4375_; lean_object* v_ignored_4376_; lean_object* v___x_4378_; uint8_t v_isShared_4379_; uint8_t v_isSharedCheck_4392_; 
v_v_4333_ = lean_array_fget(v_structs_4320_, v___y_4316_);
v_id_4334_ = lean_ctor_get(v_v_4333_, 0);
v_ringId_x3f_4335_ = lean_ctor_get(v_v_4333_, 1);
v_type_4336_ = lean_ctor_get(v_v_4333_, 2);
v_u_4337_ = lean_ctor_get(v_v_4333_, 3);
v_intModuleInst_4338_ = lean_ctor_get(v_v_4333_, 4);
v_leInst_x3f_4339_ = lean_ctor_get(v_v_4333_, 5);
v_ltInst_x3f_4340_ = lean_ctor_get(v_v_4333_, 6);
v_lawfulOrderLTInst_x3f_4341_ = lean_ctor_get(v_v_4333_, 7);
v_isPreorderInst_x3f_4342_ = lean_ctor_get(v_v_4333_, 8);
v_orderedAddInst_x3f_4343_ = lean_ctor_get(v_v_4333_, 9);
v_isLinearInst_x3f_4344_ = lean_ctor_get(v_v_4333_, 10);
v_noNatDivInst_x3f_4345_ = lean_ctor_get(v_v_4333_, 11);
v_ringInst_x3f_4346_ = lean_ctor_get(v_v_4333_, 12);
v_commRingInst_x3f_4347_ = lean_ctor_get(v_v_4333_, 13);
v_orderedRingInst_x3f_4348_ = lean_ctor_get(v_v_4333_, 14);
v_fieldInst_x3f_4349_ = lean_ctor_get(v_v_4333_, 15);
v_charInst_x3f_4350_ = lean_ctor_get(v_v_4333_, 16);
v_zero_4351_ = lean_ctor_get(v_v_4333_, 17);
v_ofNatZero_4352_ = lean_ctor_get(v_v_4333_, 18);
v_one_x3f_4353_ = lean_ctor_get(v_v_4333_, 19);
v_leFn_x3f_4354_ = lean_ctor_get(v_v_4333_, 20);
v_ltFn_x3f_4355_ = lean_ctor_get(v_v_4333_, 21);
v_addFn_4356_ = lean_ctor_get(v_v_4333_, 22);
v_zsmulFn_4357_ = lean_ctor_get(v_v_4333_, 23);
v_nsmulFn_4358_ = lean_ctor_get(v_v_4333_, 24);
v_zsmulFn_x3f_4359_ = lean_ctor_get(v_v_4333_, 25);
v_nsmulFn_x3f_4360_ = lean_ctor_get(v_v_4333_, 26);
v_homomulFn_x3f_4361_ = lean_ctor_get(v_v_4333_, 27);
v_subFn_4362_ = lean_ctor_get(v_v_4333_, 28);
v_negFn_4363_ = lean_ctor_get(v_v_4333_, 29);
v_vars_4364_ = lean_ctor_get(v_v_4333_, 30);
v_varMap_4365_ = lean_ctor_get(v_v_4333_, 31);
v_lowers_4366_ = lean_ctor_get(v_v_4333_, 32);
v_uppers_4367_ = lean_ctor_get(v_v_4333_, 33);
v_diseqs_4368_ = lean_ctor_get(v_v_4333_, 34);
v_assignment_4369_ = lean_ctor_get(v_v_4333_, 35);
v_caseSplits_4370_ = lean_ctor_get_uint8(v_v_4333_, sizeof(void*)*42);
v_conflict_x3f_4371_ = lean_ctor_get(v_v_4333_, 36);
v_diseqSplits_4372_ = lean_ctor_get(v_v_4333_, 37);
v_elimEqs_4373_ = lean_ctor_get(v_v_4333_, 38);
v_elimStack_4374_ = lean_ctor_get(v_v_4333_, 39);
v_occurs_4375_ = lean_ctor_get(v_v_4333_, 40);
v_ignored_4376_ = lean_ctor_get(v_v_4333_, 41);
v_isSharedCheck_4392_ = !lean_is_exclusive(v_v_4333_);
if (v_isSharedCheck_4392_ == 0)
{
v___x_4378_ = v_v_4333_;
v_isShared_4379_ = v_isSharedCheck_4392_;
goto v_resetjp_4377_;
}
else
{
lean_inc(v_ignored_4376_);
lean_inc(v_occurs_4375_);
lean_inc(v_elimStack_4374_);
lean_inc(v_elimEqs_4373_);
lean_inc(v_diseqSplits_4372_);
lean_inc(v_conflict_x3f_4371_);
lean_inc(v_assignment_4369_);
lean_inc(v_diseqs_4368_);
lean_inc(v_uppers_4367_);
lean_inc(v_lowers_4366_);
lean_inc(v_varMap_4365_);
lean_inc(v_vars_4364_);
lean_inc(v_negFn_4363_);
lean_inc(v_subFn_4362_);
lean_inc(v_homomulFn_x3f_4361_);
lean_inc(v_nsmulFn_x3f_4360_);
lean_inc(v_zsmulFn_x3f_4359_);
lean_inc(v_nsmulFn_4358_);
lean_inc(v_zsmulFn_4357_);
lean_inc(v_addFn_4356_);
lean_inc(v_ltFn_x3f_4355_);
lean_inc(v_leFn_x3f_4354_);
lean_inc(v_one_x3f_4353_);
lean_inc(v_ofNatZero_4352_);
lean_inc(v_zero_4351_);
lean_inc(v_charInst_x3f_4350_);
lean_inc(v_fieldInst_x3f_4349_);
lean_inc(v_orderedRingInst_x3f_4348_);
lean_inc(v_commRingInst_x3f_4347_);
lean_inc(v_ringInst_x3f_4346_);
lean_inc(v_noNatDivInst_x3f_4345_);
lean_inc(v_isLinearInst_x3f_4344_);
lean_inc(v_orderedAddInst_x3f_4343_);
lean_inc(v_isPreorderInst_x3f_4342_);
lean_inc(v_lawfulOrderLTInst_x3f_4341_);
lean_inc(v_ltInst_x3f_4340_);
lean_inc(v_leInst_x3f_4339_);
lean_inc(v_intModuleInst_4338_);
lean_inc(v_u_4337_);
lean_inc(v_type_4336_);
lean_inc(v_ringId_x3f_4335_);
lean_inc(v_id_4334_);
lean_dec(v_v_4333_);
v___x_4378_ = lean_box(0);
v_isShared_4379_ = v_isSharedCheck_4392_;
goto v_resetjp_4377_;
}
v_resetjp_4377_:
{
lean_object* v___x_4380_; lean_object* v_xs_x27_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4386_; 
v___x_4380_ = lean_box(0);
v_xs_x27_4381_ = lean_array_fset(v_structs_4320_, v___y_4316_, v___x_4380_);
v___x_4382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4382_, 0, v_snd_4317_);
v___x_4383_ = l_Lean_PersistentArray_set___redArg(v_elimEqs_4373_, v_fst_4318_, v___x_4382_);
v___x_4384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4384_, 0, v_fst_4318_);
lean_ctor_set(v___x_4384_, 1, v_elimStack_4374_);
if (v_isShared_4379_ == 0)
{
lean_ctor_set(v___x_4378_, 39, v___x_4384_);
lean_ctor_set(v___x_4378_, 38, v___x_4383_);
v___x_4386_ = v___x_4378_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4391_; 
v_reuseFailAlloc_4391_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_4391_, 0, v_id_4334_);
lean_ctor_set(v_reuseFailAlloc_4391_, 1, v_ringId_x3f_4335_);
lean_ctor_set(v_reuseFailAlloc_4391_, 2, v_type_4336_);
lean_ctor_set(v_reuseFailAlloc_4391_, 3, v_u_4337_);
lean_ctor_set(v_reuseFailAlloc_4391_, 4, v_intModuleInst_4338_);
lean_ctor_set(v_reuseFailAlloc_4391_, 5, v_leInst_x3f_4339_);
lean_ctor_set(v_reuseFailAlloc_4391_, 6, v_ltInst_x3f_4340_);
lean_ctor_set(v_reuseFailAlloc_4391_, 7, v_lawfulOrderLTInst_x3f_4341_);
lean_ctor_set(v_reuseFailAlloc_4391_, 8, v_isPreorderInst_x3f_4342_);
lean_ctor_set(v_reuseFailAlloc_4391_, 9, v_orderedAddInst_x3f_4343_);
lean_ctor_set(v_reuseFailAlloc_4391_, 10, v_isLinearInst_x3f_4344_);
lean_ctor_set(v_reuseFailAlloc_4391_, 11, v_noNatDivInst_x3f_4345_);
lean_ctor_set(v_reuseFailAlloc_4391_, 12, v_ringInst_x3f_4346_);
lean_ctor_set(v_reuseFailAlloc_4391_, 13, v_commRingInst_x3f_4347_);
lean_ctor_set(v_reuseFailAlloc_4391_, 14, v_orderedRingInst_x3f_4348_);
lean_ctor_set(v_reuseFailAlloc_4391_, 15, v_fieldInst_x3f_4349_);
lean_ctor_set(v_reuseFailAlloc_4391_, 16, v_charInst_x3f_4350_);
lean_ctor_set(v_reuseFailAlloc_4391_, 17, v_zero_4351_);
lean_ctor_set(v_reuseFailAlloc_4391_, 18, v_ofNatZero_4352_);
lean_ctor_set(v_reuseFailAlloc_4391_, 19, v_one_x3f_4353_);
lean_ctor_set(v_reuseFailAlloc_4391_, 20, v_leFn_x3f_4354_);
lean_ctor_set(v_reuseFailAlloc_4391_, 21, v_ltFn_x3f_4355_);
lean_ctor_set(v_reuseFailAlloc_4391_, 22, v_addFn_4356_);
lean_ctor_set(v_reuseFailAlloc_4391_, 23, v_zsmulFn_4357_);
lean_ctor_set(v_reuseFailAlloc_4391_, 24, v_nsmulFn_4358_);
lean_ctor_set(v_reuseFailAlloc_4391_, 25, v_zsmulFn_x3f_4359_);
lean_ctor_set(v_reuseFailAlloc_4391_, 26, v_nsmulFn_x3f_4360_);
lean_ctor_set(v_reuseFailAlloc_4391_, 27, v_homomulFn_x3f_4361_);
lean_ctor_set(v_reuseFailAlloc_4391_, 28, v_subFn_4362_);
lean_ctor_set(v_reuseFailAlloc_4391_, 29, v_negFn_4363_);
lean_ctor_set(v_reuseFailAlloc_4391_, 30, v_vars_4364_);
lean_ctor_set(v_reuseFailAlloc_4391_, 31, v_varMap_4365_);
lean_ctor_set(v_reuseFailAlloc_4391_, 32, v_lowers_4366_);
lean_ctor_set(v_reuseFailAlloc_4391_, 33, v_uppers_4367_);
lean_ctor_set(v_reuseFailAlloc_4391_, 34, v_diseqs_4368_);
lean_ctor_set(v_reuseFailAlloc_4391_, 35, v_assignment_4369_);
lean_ctor_set(v_reuseFailAlloc_4391_, 36, v_conflict_x3f_4371_);
lean_ctor_set(v_reuseFailAlloc_4391_, 37, v_diseqSplits_4372_);
lean_ctor_set(v_reuseFailAlloc_4391_, 38, v___x_4383_);
lean_ctor_set(v_reuseFailAlloc_4391_, 39, v___x_4384_);
lean_ctor_set(v_reuseFailAlloc_4391_, 40, v_occurs_4375_);
lean_ctor_set(v_reuseFailAlloc_4391_, 41, v_ignored_4376_);
lean_ctor_set_uint8(v_reuseFailAlloc_4391_, sizeof(void*)*42, v_caseSplits_4370_);
v___x_4386_ = v_reuseFailAlloc_4391_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
lean_object* v___x_4387_; lean_object* v___x_4389_; 
v___x_4387_ = lean_array_fset(v_xs_x27_4381_, v___y_4316_, v___x_4386_);
if (v_isShared_4332_ == 0)
{
lean_ctor_set(v___x_4331_, 0, v___x_4387_);
v___x_4389_ = v___x_4331_;
goto v_reusejp_4388_;
}
else
{
lean_object* v_reuseFailAlloc_4390_; 
v_reuseFailAlloc_4390_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_4390_, 0, v___x_4387_);
lean_ctor_set(v_reuseFailAlloc_4390_, 1, v_typeIdOf_4321_);
lean_ctor_set(v_reuseFailAlloc_4390_, 2, v_exprToStructId_4322_);
lean_ctor_set(v_reuseFailAlloc_4390_, 3, v_exprToStructIdEntries_4323_);
lean_ctor_set(v_reuseFailAlloc_4390_, 4, v_forbiddenNatModules_4324_);
lean_ctor_set(v_reuseFailAlloc_4390_, 5, v_natStructs_4325_);
lean_ctor_set(v_reuseFailAlloc_4390_, 6, v_natTypeIdOf_4326_);
lean_ctor_set(v_reuseFailAlloc_4390_, 7, v_exprToNatStructId_4327_);
v___x_4389_ = v_reuseFailAlloc_4390_;
goto v_reusejp_4388_;
}
v_reusejp_4388_:
{
return v___x_4389_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0___boxed(lean_object* v___y_4402_, lean_object* v_snd_4403_, lean_object* v_fst_4404_, lean_object* v_s_4405_){
_start:
{
lean_object* v_res_4406_; 
v_res_4406_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0(v___y_4402_, v_snd_4403_, v_fst_4404_, v_s_4405_);
lean_dec(v___y_4402_);
return v_res_4406_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1(void){
_start:
{
lean_object* v___x_4408_; lean_object* v___x_4409_; 
v___x_4408_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__0));
v___x_4409_ = l_Lean_stringToMessageData(v___x_4408_);
return v___x_4409_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4(void){
_start:
{
lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
v___x_4415_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3));
v___x_4416_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_4417_ = l_Lean_Name_append(v___x_4416_, v___x_4415_);
return v___x_4417_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(lean_object* v_c_4418_, lean_object* v_a_4419_, lean_object* v_a_4420_, lean_object* v_a_4421_, lean_object* v_a_4422_, lean_object* v_a_4423_, lean_object* v_a_4424_, lean_object* v_a_4425_, lean_object* v_a_4426_, lean_object* v_a_4427_, lean_object* v_a_4428_, lean_object* v_a_4429_){
_start:
{
lean_object* v___y_4435_; lean_object* v___y_4436_; lean_object* v___y_4437_; lean_object* v___y_4438_; lean_object* v___y_4439_; lean_object* v___y_4440_; lean_object* v___y_4441_; lean_object* v___y_4442_; lean_object* v___y_4443_; lean_object* v___y_4444_; lean_object* v___y_4445_; lean_object* v___y_4446_; lean_object* v___y_4447_; lean_object* v___y_4448_; lean_object* v___y_4449_; lean_object* v___y_4450_; lean_object* v___y_4456_; lean_object* v___y_4457_; lean_object* v___y_4458_; lean_object* v___y_4459_; lean_object* v___y_4460_; lean_object* v___y_4461_; lean_object* v___y_4462_; lean_object* v___y_4463_; lean_object* v___y_4464_; lean_object* v___y_4465_; lean_object* v___y_4466_; lean_object* v___y_4467_; lean_object* v___y_4468_; lean_object* v___y_4469_; lean_object* v___y_4470_; lean_object* v___y_4471_; lean_object* v_toCold_4497_; lean_object* v_options_4498_; lean_object* v_inheritedTraceOptions_4499_; uint8_t v_hasTrace_4500_; lean_object* v___y_4502_; lean_object* v___y_4503_; lean_object* v___y_4504_; lean_object* v___y_4505_; lean_object* v___y_4506_; lean_object* v___y_4507_; lean_object* v___y_4508_; lean_object* v___y_4509_; lean_object* v___y_4510_; lean_object* v___y_4511_; lean_object* v___y_4512_; lean_object* v___y_4513_; lean_object* v___y_4514_; lean_object* v___y_4515_; lean_object* v___y_4516_; lean_object* v_options_4517_; lean_object* v_inheritedTraceOptions_4518_; lean_object* v___y_4519_; lean_object* v___y_4536_; lean_object* v___y_4537_; lean_object* v___y_4538_; lean_object* v___y_4539_; lean_object* v___y_4540_; lean_object* v___y_4541_; lean_object* v___y_4542_; lean_object* v___y_4543_; lean_object* v___y_4544_; lean_object* v___y_4545_; lean_object* v___y_4546_; 
v_toCold_4497_ = lean_ctor_get(v_a_4428_, 0);
v_options_4498_ = lean_ctor_get(v_toCold_4497_, 2);
v_inheritedTraceOptions_4499_ = lean_ctor_get(v_toCold_4497_, 11);
v_hasTrace_4500_ = lean_ctor_get_uint8(v_options_4498_, sizeof(void*)*1);
if (v_hasTrace_4500_ == 0)
{
v___y_4536_ = v_a_4419_;
v___y_4537_ = v_a_4420_;
v___y_4538_ = v_a_4421_;
v___y_4539_ = v_a_4422_;
v___y_4540_ = v_a_4423_;
v___y_4541_ = v_a_4424_;
v___y_4542_ = v_a_4425_;
v___y_4543_ = v_a_4426_;
v___y_4544_ = v_a_4427_;
v___y_4545_ = v_a_4428_;
v___y_4546_ = v_a_4429_;
goto v___jp_4535_;
}
else
{
lean_object* v_cls_4644_; lean_object* v___x_4645_; uint8_t v___x_4646_; 
v_cls_4644_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_4645_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7);
v___x_4646_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4499_, v_options_4498_, v___x_4645_);
if (v___x_4646_ == 0)
{
v___y_4536_ = v_a_4419_;
v___y_4537_ = v_a_4420_;
v___y_4538_ = v_a_4421_;
v___y_4539_ = v_a_4422_;
v___y_4540_ = v_a_4423_;
v___y_4541_ = v_a_4424_;
v___y_4542_ = v_a_4425_;
v___y_4543_ = v_a_4426_;
v___y_4544_ = v_a_4427_;
v___y_4545_ = v_a_4428_;
v___y_4546_ = v_a_4429_;
goto v___jp_4535_;
}
else
{
lean_object* v___x_4647_; 
v___x_4647_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_4418_, v_a_4419_, v_a_4420_, v_a_4421_, v_a_4422_, v_a_4423_, v_a_4424_, v_a_4425_, v_a_4426_, v_a_4427_, v_a_4428_, v_a_4429_);
if (lean_ptr_tag(v___x_4647_) == 0)
{
lean_object* v_a_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; 
v_a_4648_ = lean_ctor_get(v___x_4647_, 0);
lean_inc(v_a_4648_);
lean_dec_ref_known(v___x_4647_, 1);
v___x_4649_ = l_Lean_MessageData_ofExpr(v_a_4648_);
v___x_4650_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_4644_, v___x_4649_, v_a_4426_, v_a_4427_, v_a_4428_, v_a_4429_);
if (lean_ptr_tag(v___x_4650_) == 0)
{
lean_dec_ref_known(v___x_4650_, 1);
v___y_4536_ = v_a_4419_;
v___y_4537_ = v_a_4420_;
v___y_4538_ = v_a_4421_;
v___y_4539_ = v_a_4422_;
v___y_4540_ = v_a_4423_;
v___y_4541_ = v_a_4424_;
v___y_4542_ = v_a_4425_;
v___y_4543_ = v_a_4426_;
v___y_4544_ = v_a_4427_;
v___y_4545_ = v_a_4428_;
v___y_4546_ = v_a_4429_;
goto v___jp_4535_;
}
else
{
lean_dec_ref(v_c_4418_);
return v___x_4650_;
}
}
else
{
lean_object* v_a_4651_; lean_object* v___x_4653_; uint8_t v_isShared_4654_; uint8_t v_isSharedCheck_4658_; 
lean_dec_ref(v_c_4418_);
v_a_4651_ = lean_ctor_get(v___x_4647_, 0);
v_isSharedCheck_4658_ = !lean_is_exclusive(v___x_4647_);
if (v_isSharedCheck_4658_ == 0)
{
v___x_4653_ = v___x_4647_;
v_isShared_4654_ = v_isSharedCheck_4658_;
goto v_resetjp_4652_;
}
else
{
lean_inc(v_a_4651_);
lean_dec(v___x_4647_);
v___x_4653_ = lean_box(0);
v_isShared_4654_ = v_isSharedCheck_4658_;
goto v_resetjp_4652_;
}
v_resetjp_4652_:
{
lean_object* v___x_4656_; 
if (v_isShared_4654_ == 0)
{
v___x_4656_ = v___x_4653_;
goto v_reusejp_4655_;
}
else
{
lean_object* v_reuseFailAlloc_4657_; 
v_reuseFailAlloc_4657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4657_, 0, v_a_4651_);
v___x_4656_ = v_reuseFailAlloc_4657_;
goto v_reusejp_4655_;
}
v_reusejp_4655_:
{
return v___x_4656_;
}
}
}
}
}
v___jp_4431_:
{
lean_object* v___x_4432_; lean_object* v___x_4433_; 
v___x_4432_ = lean_box(0);
v___x_4433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4433_, 0, v___x_4432_);
return v___x_4433_;
}
v___jp_4434_:
{
lean_object* v___f_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; 
lean_inc(v___y_4440_);
v___f_4451_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_4451_, 0, v___y_4440_);
lean_closure_set(v___f_4451_, 1, v___y_4436_);
lean_closure_set(v___f_4451_, 2, v___y_4435_);
v___x_4452_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_4453_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_4452_, v___f_4451_, v___y_4441_);
if (lean_ptr_tag(v___x_4453_) == 0)
{
lean_object* v___x_4454_; 
lean_dec_ref_known(v___x_4453_, 1);
v___x_4454_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(v___y_4437_, v___y_4439_, v___y_4438_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_, v___y_4450_);
return v___x_4454_;
}
else
{
lean_dec(v___y_4439_);
lean_dec_ref(v___y_4438_);
lean_dec(v___y_4437_);
return v___x_4453_;
}
}
v___jp_4455_:
{
lean_object* v___x_4472_; 
v___x_4472_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_);
if (lean_ptr_tag(v___x_4472_) == 0)
{
lean_object* v_a_4473_; uint8_t v_caseSplits_4474_; 
v_a_4473_ = lean_ctor_get(v___x_4472_, 0);
lean_inc(v_a_4473_);
lean_dec_ref_known(v___x_4472_, 1);
v_caseSplits_4474_ = lean_ctor_get_uint8(v_a_4473_, sizeof(void*)*42);
lean_dec(v_a_4473_);
if (v_caseSplits_4474_ == 0)
{
lean_object* v___x_4475_; 
v___x_4475_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_);
if (lean_ptr_tag(v___x_4475_) == 0)
{
lean_object* v_a_4476_; uint8_t v___x_4477_; 
v_a_4476_ = lean_ctor_get(v___x_4475_, 0);
lean_inc(v_a_4476_);
lean_dec_ref_known(v___x_4475_, 1);
v___x_4477_ = lean_unbox(v_a_4476_);
lean_dec(v_a_4476_);
if (v___x_4477_ == 0)
{
v___y_4435_ = v___y_4457_;
v___y_4436_ = v___y_4456_;
v___y_4437_ = v___y_4458_;
v___y_4438_ = v___y_4460_;
v___y_4439_ = v___y_4459_;
v___y_4440_ = v___y_4461_;
v___y_4441_ = v___y_4462_;
v___y_4442_ = v___y_4463_;
v___y_4443_ = v___y_4464_;
v___y_4444_ = v___y_4465_;
v___y_4445_ = v___y_4466_;
v___y_4446_ = v___y_4467_;
v___y_4447_ = v___y_4468_;
v___y_4448_ = v___y_4469_;
v___y_4449_ = v___y_4470_;
v___y_4450_ = v___y_4471_;
goto v___jp_4434_;
}
else
{
lean_object* v___x_4478_; lean_object* v_a_4479_; lean_object* v___x_4480_; 
lean_inc_ref(v___y_4460_);
v___x_4478_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v___y_4460_);
v_a_4479_ = lean_ctor_get(v___x_4478_, 0);
lean_inc(v_a_4479_);
lean_dec_ref(v___x_4478_);
v___x_4480_ = l_Lean_Meta_Grind_Arith_Linear_propagateImpEq(v_a_4479_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_);
if (lean_ptr_tag(v___x_4480_) == 0)
{
lean_dec_ref_known(v___x_4480_, 1);
v___y_4435_ = v___y_4457_;
v___y_4436_ = v___y_4456_;
v___y_4437_ = v___y_4458_;
v___y_4438_ = v___y_4460_;
v___y_4439_ = v___y_4459_;
v___y_4440_ = v___y_4461_;
v___y_4441_ = v___y_4462_;
v___y_4442_ = v___y_4463_;
v___y_4443_ = v___y_4464_;
v___y_4444_ = v___y_4465_;
v___y_4445_ = v___y_4466_;
v___y_4446_ = v___y_4467_;
v___y_4447_ = v___y_4468_;
v___y_4448_ = v___y_4469_;
v___y_4449_ = v___y_4470_;
v___y_4450_ = v___y_4471_;
goto v___jp_4434_;
}
else
{
lean_dec_ref(v___y_4460_);
lean_dec(v___y_4459_);
lean_dec(v___y_4458_);
lean_dec(v___y_4457_);
lean_dec_ref(v___y_4456_);
return v___x_4480_;
}
}
}
else
{
lean_object* v_a_4481_; lean_object* v___x_4483_; uint8_t v_isShared_4484_; uint8_t v_isSharedCheck_4488_; 
lean_dec_ref(v___y_4460_);
lean_dec(v___y_4459_);
lean_dec(v___y_4458_);
lean_dec(v___y_4457_);
lean_dec_ref(v___y_4456_);
v_a_4481_ = lean_ctor_get(v___x_4475_, 0);
v_isSharedCheck_4488_ = !lean_is_exclusive(v___x_4475_);
if (v_isSharedCheck_4488_ == 0)
{
v___x_4483_ = v___x_4475_;
v_isShared_4484_ = v_isSharedCheck_4488_;
goto v_resetjp_4482_;
}
else
{
lean_inc(v_a_4481_);
lean_dec(v___x_4475_);
v___x_4483_ = lean_box(0);
v_isShared_4484_ = v_isSharedCheck_4488_;
goto v_resetjp_4482_;
}
v_resetjp_4482_:
{
lean_object* v___x_4486_; 
if (v_isShared_4484_ == 0)
{
v___x_4486_ = v___x_4483_;
goto v_reusejp_4485_;
}
else
{
lean_object* v_reuseFailAlloc_4487_; 
v_reuseFailAlloc_4487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4487_, 0, v_a_4481_);
v___x_4486_ = v_reuseFailAlloc_4487_;
goto v_reusejp_4485_;
}
v_reusejp_4485_:
{
return v___x_4486_;
}
}
}
}
else
{
v___y_4435_ = v___y_4457_;
v___y_4436_ = v___y_4456_;
v___y_4437_ = v___y_4458_;
v___y_4438_ = v___y_4460_;
v___y_4439_ = v___y_4459_;
v___y_4440_ = v___y_4461_;
v___y_4441_ = v___y_4462_;
v___y_4442_ = v___y_4463_;
v___y_4443_ = v___y_4464_;
v___y_4444_ = v___y_4465_;
v___y_4445_ = v___y_4466_;
v___y_4446_ = v___y_4467_;
v___y_4447_ = v___y_4468_;
v___y_4448_ = v___y_4469_;
v___y_4449_ = v___y_4470_;
v___y_4450_ = v___y_4471_;
goto v___jp_4434_;
}
}
else
{
lean_object* v_a_4489_; lean_object* v___x_4491_; uint8_t v_isShared_4492_; uint8_t v_isSharedCheck_4496_; 
lean_dec_ref(v___y_4460_);
lean_dec(v___y_4459_);
lean_dec(v___y_4458_);
lean_dec(v___y_4457_);
lean_dec_ref(v___y_4456_);
v_a_4489_ = lean_ctor_get(v___x_4472_, 0);
v_isSharedCheck_4496_ = !lean_is_exclusive(v___x_4472_);
if (v_isSharedCheck_4496_ == 0)
{
v___x_4491_ = v___x_4472_;
v_isShared_4492_ = v_isSharedCheck_4496_;
goto v_resetjp_4490_;
}
else
{
lean_inc(v_a_4489_);
lean_dec(v___x_4472_);
v___x_4491_ = lean_box(0);
v_isShared_4492_ = v_isSharedCheck_4496_;
goto v_resetjp_4490_;
}
v_resetjp_4490_:
{
lean_object* v___x_4494_; 
if (v_isShared_4492_ == 0)
{
v___x_4494_ = v___x_4491_;
goto v_reusejp_4493_;
}
else
{
lean_object* v_reuseFailAlloc_4495_; 
v_reuseFailAlloc_4495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4495_, 0, v_a_4489_);
v___x_4494_ = v_reuseFailAlloc_4495_;
goto v_reusejp_4493_;
}
v_reusejp_4493_:
{
return v___x_4494_;
}
}
}
}
v___jp_4501_:
{
lean_object* v___x_4520_; lean_object* v___x_4521_; uint8_t v___x_4522_; 
v___x_4520_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_4521_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5);
v___x_4522_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4518_, v_options_4517_, v___x_4521_);
if (v___x_4522_ == 0)
{
v___y_4456_ = v___y_4503_;
v___y_4457_ = v___y_4502_;
v___y_4458_ = v___y_4504_;
v___y_4459_ = v___y_4506_;
v___y_4460_ = v___y_4505_;
v___y_4461_ = v___y_4507_;
v___y_4462_ = v___y_4508_;
v___y_4463_ = v___y_4509_;
v___y_4464_ = v___y_4510_;
v___y_4465_ = v___y_4511_;
v___y_4466_ = v___y_4512_;
v___y_4467_ = v___y_4513_;
v___y_4468_ = v___y_4514_;
v___y_4469_ = v___y_4515_;
v___y_4470_ = v___y_4516_;
v___y_4471_ = v___y_4519_;
goto v___jp_4455_;
}
else
{
lean_object* v___x_4523_; 
v___x_4523_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v___y_4505_, v___y_4507_, v___y_4508_, v___y_4509_, v___y_4510_, v___y_4511_, v___y_4512_, v___y_4513_, v___y_4514_, v___y_4515_, v___y_4516_, v___y_4519_);
if (lean_ptr_tag(v___x_4523_) == 0)
{
lean_object* v_a_4524_; lean_object* v___x_4525_; lean_object* v___x_4526_; 
v_a_4524_ = lean_ctor_get(v___x_4523_, 0);
lean_inc(v_a_4524_);
lean_dec_ref_known(v___x_4523_, 1);
v___x_4525_ = l_Lean_MessageData_ofExpr(v_a_4524_);
v___x_4526_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_4520_, v___x_4525_, v___y_4514_, v___y_4515_, v___y_4516_, v___y_4519_);
if (lean_ptr_tag(v___x_4526_) == 0)
{
lean_dec_ref_known(v___x_4526_, 1);
v___y_4456_ = v___y_4503_;
v___y_4457_ = v___y_4502_;
v___y_4458_ = v___y_4504_;
v___y_4459_ = v___y_4506_;
v___y_4460_ = v___y_4505_;
v___y_4461_ = v___y_4507_;
v___y_4462_ = v___y_4508_;
v___y_4463_ = v___y_4509_;
v___y_4464_ = v___y_4510_;
v___y_4465_ = v___y_4511_;
v___y_4466_ = v___y_4512_;
v___y_4467_ = v___y_4513_;
v___y_4468_ = v___y_4514_;
v___y_4469_ = v___y_4515_;
v___y_4470_ = v___y_4516_;
v___y_4471_ = v___y_4519_;
goto v___jp_4455_;
}
else
{
lean_dec(v___y_4506_);
lean_dec_ref(v___y_4505_);
lean_dec(v___y_4504_);
lean_dec_ref(v___y_4503_);
lean_dec(v___y_4502_);
return v___x_4526_;
}
}
else
{
lean_object* v_a_4527_; lean_object* v___x_4529_; uint8_t v_isShared_4530_; uint8_t v_isSharedCheck_4534_; 
lean_dec(v___y_4506_);
lean_dec_ref(v___y_4505_);
lean_dec(v___y_4504_);
lean_dec_ref(v___y_4503_);
lean_dec(v___y_4502_);
v_a_4527_ = lean_ctor_get(v___x_4523_, 0);
v_isSharedCheck_4534_ = !lean_is_exclusive(v___x_4523_);
if (v_isSharedCheck_4534_ == 0)
{
v___x_4529_ = v___x_4523_;
v_isShared_4530_ = v_isSharedCheck_4534_;
goto v_resetjp_4528_;
}
else
{
lean_inc(v_a_4527_);
lean_dec(v___x_4523_);
v___x_4529_ = lean_box(0);
v_isShared_4530_ = v_isSharedCheck_4534_;
goto v_resetjp_4528_;
}
v_resetjp_4528_:
{
lean_object* v___x_4532_; 
if (v_isShared_4530_ == 0)
{
v___x_4532_ = v___x_4529_;
goto v_reusejp_4531_;
}
else
{
lean_object* v_reuseFailAlloc_4533_; 
v_reuseFailAlloc_4533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4533_, 0, v_a_4527_);
v___x_4532_ = v_reuseFailAlloc_4533_;
goto v_reusejp_4531_;
}
v_reusejp_4531_:
{
return v___x_4532_;
}
}
}
}
}
v___jp_4535_:
{
lean_object* v___x_4547_; 
lean_inc_ref(v___y_4545_);
v___x_4547_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(v_c_4418_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
if (lean_ptr_tag(v___x_4547_) == 0)
{
lean_object* v_a_4548_; lean_object* v_p_4549_; lean_object* v___x_4550_; uint8_t v___x_4551_; 
v_a_4548_ = lean_ctor_get(v___x_4547_, 0);
lean_inc(v_a_4548_);
lean_dec_ref_known(v___x_4547_, 1);
v_p_4549_ = lean_ctor_get(v_a_4548_, 0);
v___x_4550_ = lean_box(0);
v___x_4551_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_p_4549_, v___x_4550_);
if (v___x_4551_ == 0)
{
lean_object* v___x_4552_; 
v___x_4552_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(v_a_4548_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
if (lean_ptr_tag(v___x_4552_) == 0)
{
lean_object* v_a_4553_; lean_object* v_snd_4554_; lean_object* v_toCold_4555_; lean_object* v_options_4556_; uint8_t v_hasTrace_4557_; 
v_a_4553_ = lean_ctor_get(v___x_4552_, 0);
lean_inc(v_a_4553_);
lean_dec_ref_known(v___x_4552_, 1);
v_snd_4554_ = lean_ctor_get(v_a_4553_, 1);
lean_inc(v_snd_4554_);
v_toCold_4555_ = lean_ctor_get(v___y_4545_, 0);
v_options_4556_ = lean_ctor_get(v_toCold_4555_, 2);
v_hasTrace_4557_ = lean_ctor_get_uint8(v_options_4556_, sizeof(void*)*1);
if (v_hasTrace_4557_ == 0)
{
lean_object* v_fst_4558_; lean_object* v_fst_4559_; lean_object* v_snd_4560_; 
v_fst_4558_ = lean_ctor_get(v_a_4553_, 0);
lean_inc(v_fst_4558_);
lean_dec(v_a_4553_);
v_fst_4559_ = lean_ctor_get(v_snd_4554_, 0);
lean_inc_n(v_fst_4559_, 2);
v_snd_4560_ = lean_ctor_get(v_snd_4554_, 1);
lean_inc_n(v_snd_4560_, 2);
lean_dec(v_snd_4554_);
v___y_4456_ = v_snd_4560_;
v___y_4457_ = v_fst_4559_;
v___y_4458_ = v_fst_4558_;
v___y_4459_ = v_fst_4559_;
v___y_4460_ = v_snd_4560_;
v___y_4461_ = v___y_4536_;
v___y_4462_ = v___y_4537_;
v___y_4463_ = v___y_4538_;
v___y_4464_ = v___y_4539_;
v___y_4465_ = v___y_4540_;
v___y_4466_ = v___y_4541_;
v___y_4467_ = v___y_4542_;
v___y_4468_ = v___y_4543_;
v___y_4469_ = v___y_4544_;
v___y_4470_ = v___y_4545_;
v___y_4471_ = v___y_4546_;
goto v___jp_4455_;
}
else
{
lean_object* v_fst_4561_; lean_object* v___x_4563_; uint8_t v_isShared_4564_; uint8_t v_isSharedCheck_4607_; 
v_fst_4561_ = lean_ctor_get(v_a_4553_, 0);
v_isSharedCheck_4607_ = !lean_is_exclusive(v_a_4553_);
if (v_isSharedCheck_4607_ == 0)
{
lean_object* v_unused_4608_; 
v_unused_4608_ = lean_ctor_get(v_a_4553_, 1);
lean_dec(v_unused_4608_);
v___x_4563_ = v_a_4553_;
v_isShared_4564_ = v_isSharedCheck_4607_;
goto v_resetjp_4562_;
}
else
{
lean_inc(v_fst_4561_);
lean_dec(v_a_4553_);
v___x_4563_ = lean_box(0);
v_isShared_4564_ = v_isSharedCheck_4607_;
goto v_resetjp_4562_;
}
v_resetjp_4562_:
{
lean_object* v_fst_4565_; lean_object* v_snd_4566_; lean_object* v___x_4568_; uint8_t v_isShared_4569_; uint8_t v_isSharedCheck_4606_; 
v_fst_4565_ = lean_ctor_get(v_snd_4554_, 0);
v_snd_4566_ = lean_ctor_get(v_snd_4554_, 1);
v_isSharedCheck_4606_ = !lean_is_exclusive(v_snd_4554_);
if (v_isSharedCheck_4606_ == 0)
{
v___x_4568_ = v_snd_4554_;
v_isShared_4569_ = v_isSharedCheck_4606_;
goto v_resetjp_4567_;
}
else
{
lean_inc(v_snd_4566_);
lean_inc(v_fst_4565_);
lean_dec(v_snd_4554_);
v___x_4568_ = lean_box(0);
v_isShared_4569_ = v_isSharedCheck_4606_;
goto v_resetjp_4567_;
}
v_resetjp_4567_:
{
lean_object* v_inheritedTraceOptions_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; uint8_t v___x_4573_; 
v_inheritedTraceOptions_4570_ = lean_ctor_get(v_toCold_4555_, 11);
v___x_4571_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_4572_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_4573_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4570_, v_options_4556_, v___x_4572_);
if (v___x_4573_ == 0)
{
lean_del_object(v___x_4568_);
lean_del_object(v___x_4563_);
lean_inc(v_snd_4566_);
lean_inc(v_fst_4565_);
v___y_4502_ = v_fst_4565_;
v___y_4503_ = v_snd_4566_;
v___y_4504_ = v_fst_4561_;
v___y_4505_ = v_snd_4566_;
v___y_4506_ = v_fst_4565_;
v___y_4507_ = v___y_4536_;
v___y_4508_ = v___y_4537_;
v___y_4509_ = v___y_4538_;
v___y_4510_ = v___y_4539_;
v___y_4511_ = v___y_4540_;
v___y_4512_ = v___y_4541_;
v___y_4513_ = v___y_4542_;
v___y_4514_ = v___y_4543_;
v___y_4515_ = v___y_4544_;
v___y_4516_ = v___y_4545_;
v_options_4517_ = v_options_4556_;
v_inheritedTraceOptions_4518_ = v_inheritedTraceOptions_4570_;
v___y_4519_ = v___y_4546_;
goto v___jp_4501_;
}
else
{
lean_object* v___x_4574_; 
v___x_4574_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_4565_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
if (lean_ptr_tag(v___x_4574_) == 0)
{
lean_object* v_a_4575_; lean_object* v___x_4576_; 
v_a_4575_ = lean_ctor_get(v___x_4574_, 0);
lean_inc(v_a_4575_);
lean_dec_ref_known(v___x_4574_, 1);
v___x_4576_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_snd_4566_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
if (lean_ptr_tag(v___x_4576_) == 0)
{
lean_object* v_a_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4581_; 
v_a_4577_ = lean_ctor_get(v___x_4576_, 0);
lean_inc(v_a_4577_);
lean_dec_ref_known(v___x_4576_, 1);
v___x_4578_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1);
v___x_4579_ = l_Lean_MessageData_ofExpr(v_a_4575_);
if (v_isShared_4569_ == 0)
{
lean_ctor_set_tag(v___x_4568_, 8);
lean_ctor_set(v___x_4568_, 1, v___x_4579_);
lean_ctor_set(v___x_4568_, 0, v___x_4578_);
v___x_4581_ = v___x_4568_;
goto v_reusejp_4580_;
}
else
{
lean_object* v_reuseFailAlloc_4589_; 
v_reuseFailAlloc_4589_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4589_, 0, v___x_4578_);
lean_ctor_set(v_reuseFailAlloc_4589_, 1, v___x_4579_);
v___x_4581_ = v_reuseFailAlloc_4589_;
goto v_reusejp_4580_;
}
v_reusejp_4580_:
{
lean_object* v___x_4582_; lean_object* v___x_4584_; 
v___x_4582_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
if (v_isShared_4564_ == 0)
{
lean_ctor_set_tag(v___x_4563_, 8);
lean_ctor_set(v___x_4563_, 1, v___x_4582_);
lean_ctor_set(v___x_4563_, 0, v___x_4581_);
v___x_4584_ = v___x_4563_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4588_; 
v_reuseFailAlloc_4588_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4588_, 0, v___x_4581_);
lean_ctor_set(v_reuseFailAlloc_4588_, 1, v___x_4582_);
v___x_4584_ = v_reuseFailAlloc_4588_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; 
v___x_4585_ = l_Lean_MessageData_ofExpr(v_a_4577_);
v___x_4586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4586_, 0, v___x_4584_);
lean_ctor_set(v___x_4586_, 1, v___x_4585_);
v___x_4587_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_4571_, v___x_4586_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
if (lean_ptr_tag(v___x_4587_) == 0)
{
lean_dec_ref_known(v___x_4587_, 1);
lean_inc(v_snd_4566_);
lean_inc(v_fst_4565_);
v___y_4502_ = v_fst_4565_;
v___y_4503_ = v_snd_4566_;
v___y_4504_ = v_fst_4561_;
v___y_4505_ = v_snd_4566_;
v___y_4506_ = v_fst_4565_;
v___y_4507_ = v___y_4536_;
v___y_4508_ = v___y_4537_;
v___y_4509_ = v___y_4538_;
v___y_4510_ = v___y_4539_;
v___y_4511_ = v___y_4540_;
v___y_4512_ = v___y_4541_;
v___y_4513_ = v___y_4542_;
v___y_4514_ = v___y_4543_;
v___y_4515_ = v___y_4544_;
v___y_4516_ = v___y_4545_;
v_options_4517_ = v_options_4556_;
v_inheritedTraceOptions_4518_ = v_inheritedTraceOptions_4570_;
v___y_4519_ = v___y_4546_;
goto v___jp_4501_;
}
else
{
lean_dec(v_snd_4566_);
lean_dec(v_fst_4565_);
lean_dec(v_fst_4561_);
return v___x_4587_;
}
}
}
}
else
{
lean_object* v_a_4590_; lean_object* v___x_4592_; uint8_t v_isShared_4593_; uint8_t v_isSharedCheck_4597_; 
lean_dec(v_a_4575_);
lean_del_object(v___x_4568_);
lean_dec(v_snd_4566_);
lean_dec(v_fst_4565_);
lean_del_object(v___x_4563_);
lean_dec(v_fst_4561_);
v_a_4590_ = lean_ctor_get(v___x_4576_, 0);
v_isSharedCheck_4597_ = !lean_is_exclusive(v___x_4576_);
if (v_isSharedCheck_4597_ == 0)
{
v___x_4592_ = v___x_4576_;
v_isShared_4593_ = v_isSharedCheck_4597_;
goto v_resetjp_4591_;
}
else
{
lean_inc(v_a_4590_);
lean_dec(v___x_4576_);
v___x_4592_ = lean_box(0);
v_isShared_4593_ = v_isSharedCheck_4597_;
goto v_resetjp_4591_;
}
v_resetjp_4591_:
{
lean_object* v___x_4595_; 
if (v_isShared_4593_ == 0)
{
v___x_4595_ = v___x_4592_;
goto v_reusejp_4594_;
}
else
{
lean_object* v_reuseFailAlloc_4596_; 
v_reuseFailAlloc_4596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4596_, 0, v_a_4590_);
v___x_4595_ = v_reuseFailAlloc_4596_;
goto v_reusejp_4594_;
}
v_reusejp_4594_:
{
return v___x_4595_;
}
}
}
}
else
{
lean_object* v_a_4598_; lean_object* v___x_4600_; uint8_t v_isShared_4601_; uint8_t v_isSharedCheck_4605_; 
lean_del_object(v___x_4568_);
lean_dec(v_snd_4566_);
lean_dec(v_fst_4565_);
lean_del_object(v___x_4563_);
lean_dec(v_fst_4561_);
v_a_4598_ = lean_ctor_get(v___x_4574_, 0);
v_isSharedCheck_4605_ = !lean_is_exclusive(v___x_4574_);
if (v_isSharedCheck_4605_ == 0)
{
v___x_4600_ = v___x_4574_;
v_isShared_4601_ = v_isSharedCheck_4605_;
goto v_resetjp_4599_;
}
else
{
lean_inc(v_a_4598_);
lean_dec(v___x_4574_);
v___x_4600_ = lean_box(0);
v_isShared_4601_ = v_isSharedCheck_4605_;
goto v_resetjp_4599_;
}
v_resetjp_4599_:
{
lean_object* v___x_4603_; 
if (v_isShared_4601_ == 0)
{
v___x_4603_ = v___x_4600_;
goto v_reusejp_4602_;
}
else
{
lean_object* v_reuseFailAlloc_4604_; 
v_reuseFailAlloc_4604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4604_, 0, v_a_4598_);
v___x_4603_ = v_reuseFailAlloc_4604_;
goto v_reusejp_4602_;
}
v_reusejp_4602_:
{
return v___x_4603_;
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
lean_object* v_a_4609_; lean_object* v___x_4611_; uint8_t v_isShared_4612_; uint8_t v_isSharedCheck_4616_; 
v_a_4609_ = lean_ctor_get(v___x_4552_, 0);
v_isSharedCheck_4616_ = !lean_is_exclusive(v___x_4552_);
if (v_isSharedCheck_4616_ == 0)
{
v___x_4611_ = v___x_4552_;
v_isShared_4612_ = v_isSharedCheck_4616_;
goto v_resetjp_4610_;
}
else
{
lean_inc(v_a_4609_);
lean_dec(v___x_4552_);
v___x_4611_ = lean_box(0);
v_isShared_4612_ = v_isSharedCheck_4616_;
goto v_resetjp_4610_;
}
v_resetjp_4610_:
{
lean_object* v___x_4614_; 
if (v_isShared_4612_ == 0)
{
v___x_4614_ = v___x_4611_;
goto v_reusejp_4613_;
}
else
{
lean_object* v_reuseFailAlloc_4615_; 
v_reuseFailAlloc_4615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4615_, 0, v_a_4609_);
v___x_4614_ = v_reuseFailAlloc_4615_;
goto v_reusejp_4613_;
}
v_reusejp_4613_:
{
return v___x_4614_;
}
}
}
}
else
{
lean_object* v_toCold_4617_; lean_object* v_options_4618_; uint8_t v_hasTrace_4619_; 
v_toCold_4617_ = lean_ctor_get(v___y_4545_, 0);
v_options_4618_ = lean_ctor_get(v_toCold_4617_, 2);
v_hasTrace_4619_ = lean_ctor_get_uint8(v_options_4618_, sizeof(void*)*1);
if (v_hasTrace_4619_ == 0)
{
lean_dec(v_a_4548_);
goto v___jp_4431_;
}
else
{
lean_object* v_inheritedTraceOptions_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; uint8_t v___x_4623_; 
v_inheritedTraceOptions_4620_ = lean_ctor_get(v_toCold_4617_, 11);
v___x_4621_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3));
v___x_4622_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4);
v___x_4623_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4620_, v_options_4618_, v___x_4622_);
if (v___x_4623_ == 0)
{
lean_dec(v_a_4548_);
goto v___jp_4431_;
}
else
{
lean_object* v___x_4624_; 
v___x_4624_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_a_4548_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
lean_dec(v_a_4548_);
if (lean_ptr_tag(v___x_4624_) == 0)
{
lean_object* v_a_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; 
v_a_4625_ = lean_ctor_get(v___x_4624_, 0);
lean_inc(v_a_4625_);
lean_dec_ref_known(v___x_4624_, 1);
v___x_4626_ = l_Lean_MessageData_ofExpr(v_a_4625_);
v___x_4627_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_4621_, v___x_4626_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_);
if (lean_ptr_tag(v___x_4627_) == 0)
{
lean_dec_ref_known(v___x_4627_, 1);
goto v___jp_4431_;
}
else
{
return v___x_4627_;
}
}
else
{
lean_object* v_a_4628_; lean_object* v___x_4630_; uint8_t v_isShared_4631_; uint8_t v_isSharedCheck_4635_; 
v_a_4628_ = lean_ctor_get(v___x_4624_, 0);
v_isSharedCheck_4635_ = !lean_is_exclusive(v___x_4624_);
if (v_isSharedCheck_4635_ == 0)
{
v___x_4630_ = v___x_4624_;
v_isShared_4631_ = v_isSharedCheck_4635_;
goto v_resetjp_4629_;
}
else
{
lean_inc(v_a_4628_);
lean_dec(v___x_4624_);
v___x_4630_ = lean_box(0);
v_isShared_4631_ = v_isSharedCheck_4635_;
goto v_resetjp_4629_;
}
v_resetjp_4629_:
{
lean_object* v___x_4633_; 
if (v_isShared_4631_ == 0)
{
v___x_4633_ = v___x_4630_;
goto v_reusejp_4632_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v_a_4628_);
v___x_4633_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4632_;
}
v_reusejp_4632_:
{
return v___x_4633_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4636_; lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4643_; 
v_a_4636_ = lean_ctor_get(v___x_4547_, 0);
v_isSharedCheck_4643_ = !lean_is_exclusive(v___x_4547_);
if (v_isSharedCheck_4643_ == 0)
{
v___x_4638_ = v___x_4547_;
v_isShared_4639_ = v_isSharedCheck_4643_;
goto v_resetjp_4637_;
}
else
{
lean_inc(v_a_4636_);
lean_dec(v___x_4547_);
v___x_4638_ = lean_box(0);
v_isShared_4639_ = v_isSharedCheck_4643_;
goto v_resetjp_4637_;
}
v_resetjp_4637_:
{
lean_object* v___x_4641_; 
if (v_isShared_4639_ == 0)
{
v___x_4641_ = v___x_4638_;
goto v_reusejp_4640_;
}
else
{
lean_object* v_reuseFailAlloc_4642_; 
v_reuseFailAlloc_4642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4642_, 0, v_a_4636_);
v___x_4641_ = v_reuseFailAlloc_4642_;
goto v_reusejp_4640_;
}
v_reusejp_4640_:
{
return v___x_4641_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___boxed(lean_object* v_c_4659_, lean_object* v_a_4660_, lean_object* v_a_4661_, lean_object* v_a_4662_, lean_object* v_a_4663_, lean_object* v_a_4664_, lean_object* v_a_4665_, lean_object* v_a_4666_, lean_object* v_a_4667_, lean_object* v_a_4668_, lean_object* v_a_4669_, lean_object* v_a_4670_, lean_object* v_a_4671_){
_start:
{
lean_object* v_res_4672_; 
v_res_4672_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v_c_4659_, v_a_4660_, v_a_4661_, v_a_4662_, v_a_4663_, v_a_4664_, v_a_4665_, v_a_4666_, v_a_4667_, v_a_4668_, v_a_4669_, v_a_4670_);
lean_dec(v_a_4670_);
lean_dec_ref(v_a_4669_);
lean_dec(v_a_4668_);
lean_dec_ref(v_a_4667_);
lean_dec(v_a_4666_);
lean_dec_ref(v_a_4665_);
lean_dec(v_a_4664_);
lean_dec_ref(v_a_4663_);
lean_dec(v_a_4662_);
lean_dec(v_a_4661_);
lean_dec(v_a_4660_);
return v_res_4672_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2(void){
_start:
{
lean_object* v_cls_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; 
v_cls_4677_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1));
v___x_4678_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_4679_ = l_Lean_Name_append(v___x_4678_, v_cls_4677_);
return v___x_4679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(lean_object* v_a_4680_, lean_object* v_b_4681_, lean_object* v_a_4682_, lean_object* v_a_4683_, lean_object* v_a_4684_, lean_object* v_a_4685_){
_start:
{
lean_object* v_toCold_4690_; lean_object* v_options_4691_; uint8_t v_hasTrace_4692_; 
v_toCold_4690_ = lean_ctor_get(v_a_4684_, 0);
v_options_4691_ = lean_ctor_get(v_toCold_4690_, 2);
v_hasTrace_4692_ = lean_ctor_get_uint8(v_options_4691_, sizeof(void*)*1);
if (v_hasTrace_4692_ == 0)
{
lean_dec_ref(v_b_4681_);
lean_dec_ref(v_a_4680_);
goto v___jp_4687_;
}
else
{
lean_object* v_inheritedTraceOptions_4693_; lean_object* v_cls_4694_; lean_object* v___x_4695_; uint8_t v___x_4696_; 
v_inheritedTraceOptions_4693_ = lean_ctor_get(v_toCold_4690_, 11);
v_cls_4694_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1));
v___x_4695_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2);
v___x_4696_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4693_, v_options_4691_, v___x_4695_);
if (v___x_4696_ == 0)
{
lean_dec_ref(v_b_4681_);
lean_dec_ref(v_a_4680_);
goto v___jp_4687_;
}
else
{
lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; 
v___x_4697_ = l_Lean_MessageData_ofExpr(v_a_4680_);
v___x_4698_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_4699_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4699_, 0, v___x_4697_);
lean_ctor_set(v___x_4699_, 1, v___x_4698_);
v___x_4700_ = l_Lean_MessageData_ofExpr(v_b_4681_);
v___x_4701_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4701_, 0, v___x_4699_);
lean_ctor_set(v___x_4701_, 1, v___x_4700_);
v___x_4702_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_4694_, v___x_4701_, v_a_4682_, v_a_4683_, v_a_4684_, v_a_4685_);
return v___x_4702_;
}
}
v___jp_4687_:
{
lean_object* v___x_4688_; lean_object* v___x_4689_; 
v___x_4688_ = lean_box(0);
v___x_4689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4689_, 0, v___x_4688_);
return v___x_4689_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___boxed(lean_object* v_a_4703_, lean_object* v_b_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_, lean_object* v_a_4709_){
_start:
{
lean_object* v_res_4710_; 
v_res_4710_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_4703_, v_b_4704_, v_a_4705_, v_a_4706_, v_a_4707_, v_a_4708_);
lean_dec(v_a_4708_);
lean_dec_ref(v_a_4707_);
lean_dec(v_a_4706_);
lean_dec_ref(v_a_4705_);
return v_res_4710_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(lean_object* v_a_4711_, lean_object* v_b_4712_, lean_object* v_a_4713_, lean_object* v_a_4714_, lean_object* v_a_4715_, lean_object* v_a_4716_, lean_object* v_a_4717_, lean_object* v_a_4718_, lean_object* v_a_4719_, lean_object* v_a_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_){
_start:
{
lean_object* v___x_4725_; 
v___x_4725_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_4711_, v_b_4712_, v_a_4720_, v_a_4721_, v_a_4722_, v_a_4723_);
return v___x_4725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___boxed(lean_object* v_a_4726_, lean_object* v_b_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_, lean_object* v_a_4732_, lean_object* v_a_4733_, lean_object* v_a_4734_, lean_object* v_a_4735_, lean_object* v_a_4736_, lean_object* v_a_4737_, lean_object* v_a_4738_, lean_object* v_a_4739_){
_start:
{
lean_object* v_res_4740_; 
v_res_4740_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(v_a_4726_, v_b_4727_, v_a_4728_, v_a_4729_, v_a_4730_, v_a_4731_, v_a_4732_, v_a_4733_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_);
lean_dec(v_a_4738_);
lean_dec_ref(v_a_4737_);
lean_dec(v_a_4736_);
lean_dec_ref(v_a_4735_);
lean_dec(v_a_4734_);
lean_dec_ref(v_a_4733_);
lean_dec(v_a_4732_);
lean_dec_ref(v_a_4731_);
lean_dec(v_a_4730_);
lean_dec(v_a_4729_);
lean_dec(v_a_4728_);
return v_res_4740_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(lean_object* v_a_4741_, lean_object* v_b_4742_, lean_object* v_a_4743_, lean_object* v_a_4744_, lean_object* v_a_4745_, lean_object* v_a_4746_, lean_object* v_a_4747_, lean_object* v_a_4748_, lean_object* v_a_4749_, lean_object* v_a_4750_, lean_object* v_a_4751_, lean_object* v_a_4752_, lean_object* v_a_4753_){
_start:
{
uint8_t v___x_4755_; lean_object* v___x_4756_; 
v___x_4755_ = 0;
lean_inc_ref(v_a_4741_);
v___x_4756_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_4741_, v___x_4755_, v_a_4743_, v_a_4744_, v_a_4745_, v_a_4746_, v_a_4747_, v_a_4748_, v_a_4749_, v_a_4750_, v_a_4751_, v_a_4752_, v_a_4753_);
if (lean_ptr_tag(v___x_4756_) == 0)
{
lean_object* v_a_4757_; lean_object* v___x_4759_; uint8_t v_isShared_4760_; uint8_t v_isSharedCheck_4796_; 
v_a_4757_ = lean_ctor_get(v___x_4756_, 0);
v_isSharedCheck_4796_ = !lean_is_exclusive(v___x_4756_);
if (v_isSharedCheck_4796_ == 0)
{
v___x_4759_ = v___x_4756_;
v_isShared_4760_ = v_isSharedCheck_4796_;
goto v_resetjp_4758_;
}
else
{
lean_inc(v_a_4757_);
lean_dec(v___x_4756_);
v___x_4759_ = lean_box(0);
v_isShared_4760_ = v_isSharedCheck_4796_;
goto v_resetjp_4758_;
}
v_resetjp_4758_:
{
if (lean_obj_tag(v_a_4757_) == 1)
{
lean_object* v_val_4761_; lean_object* v___x_4762_; 
lean_del_object(v___x_4759_);
v_val_4761_ = lean_ctor_get(v_a_4757_, 0);
lean_inc(v_val_4761_);
lean_dec_ref_known(v_a_4757_, 1);
lean_inc_ref(v_b_4742_);
v___x_4762_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_4742_, v___x_4755_, v_a_4743_, v_a_4744_, v_a_4745_, v_a_4746_, v_a_4747_, v_a_4748_, v_a_4749_, v_a_4750_, v_a_4751_, v_a_4752_, v_a_4753_);
if (lean_ptr_tag(v___x_4762_) == 0)
{
lean_object* v_a_4763_; lean_object* v___x_4765_; uint8_t v_isShared_4766_; uint8_t v_isSharedCheck_4783_; 
v_a_4763_ = lean_ctor_get(v___x_4762_, 0);
v_isSharedCheck_4783_ = !lean_is_exclusive(v___x_4762_);
if (v_isSharedCheck_4783_ == 0)
{
v___x_4765_ = v___x_4762_;
v_isShared_4766_ = v_isSharedCheck_4783_;
goto v_resetjp_4764_;
}
else
{
lean_inc(v_a_4763_);
lean_dec(v___x_4762_);
v___x_4765_ = lean_box(0);
v_isShared_4766_ = v_isSharedCheck_4783_;
goto v_resetjp_4764_;
}
v_resetjp_4764_:
{
if (lean_obj_tag(v_a_4763_) == 1)
{
lean_object* v_val_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; uint8_t v___x_4771_; 
v_val_4767_ = lean_ctor_get(v_a_4763_, 0);
lean_inc_n(v_val_4767_, 2);
lean_dec_ref_known(v_a_4763_, 1);
lean_inc(v_val_4761_);
v___x_4768_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_4768_, 0, v_val_4761_);
lean_ctor_set(v___x_4768_, 1, v_val_4767_);
v___x_4769_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4768_);
v___x_4770_ = lean_box(0);
v___x_4771_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4769_, v___x_4770_);
if (v___x_4771_ == 0)
{
lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; 
lean_del_object(v___x_4765_);
v___x_4772_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4772_, 0, v_a_4741_);
lean_ctor_set(v___x_4772_, 1, v_b_4742_);
lean_ctor_set(v___x_4772_, 2, v_val_4761_);
lean_ctor_set(v___x_4772_, 3, v_val_4767_);
v___x_4773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4773_, 0, v___x_4769_);
lean_ctor_set(v___x_4773_, 1, v___x_4772_);
v___x_4774_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v___x_4773_, v_a_4743_, v_a_4744_, v_a_4745_, v_a_4746_, v_a_4747_, v_a_4748_, v_a_4749_, v_a_4750_, v_a_4751_, v_a_4752_, v_a_4753_);
return v___x_4774_;
}
else
{
lean_object* v___x_4775_; lean_object* v___x_4777_; 
lean_dec(v___x_4769_);
lean_dec(v_val_4767_);
lean_dec(v_val_4761_);
lean_dec_ref(v_b_4742_);
lean_dec_ref(v_a_4741_);
v___x_4775_ = lean_box(0);
if (v_isShared_4766_ == 0)
{
lean_ctor_set(v___x_4765_, 0, v___x_4775_);
v___x_4777_ = v___x_4765_;
goto v_reusejp_4776_;
}
else
{
lean_object* v_reuseFailAlloc_4778_; 
v_reuseFailAlloc_4778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4778_, 0, v___x_4775_);
v___x_4777_ = v_reuseFailAlloc_4778_;
goto v_reusejp_4776_;
}
v_reusejp_4776_:
{
return v___x_4777_;
}
}
}
else
{
lean_object* v___x_4779_; lean_object* v___x_4781_; 
lean_dec(v_a_4763_);
lean_dec(v_val_4761_);
lean_dec_ref(v_b_4742_);
lean_dec_ref(v_a_4741_);
v___x_4779_ = lean_box(0);
if (v_isShared_4766_ == 0)
{
lean_ctor_set(v___x_4765_, 0, v___x_4779_);
v___x_4781_ = v___x_4765_;
goto v_reusejp_4780_;
}
else
{
lean_object* v_reuseFailAlloc_4782_; 
v_reuseFailAlloc_4782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4782_, 0, v___x_4779_);
v___x_4781_ = v_reuseFailAlloc_4782_;
goto v_reusejp_4780_;
}
v_reusejp_4780_:
{
return v___x_4781_;
}
}
}
}
else
{
lean_object* v_a_4784_; lean_object* v___x_4786_; uint8_t v_isShared_4787_; uint8_t v_isSharedCheck_4791_; 
lean_dec(v_val_4761_);
lean_dec_ref(v_b_4742_);
lean_dec_ref(v_a_4741_);
v_a_4784_ = lean_ctor_get(v___x_4762_, 0);
v_isSharedCheck_4791_ = !lean_is_exclusive(v___x_4762_);
if (v_isSharedCheck_4791_ == 0)
{
v___x_4786_ = v___x_4762_;
v_isShared_4787_ = v_isSharedCheck_4791_;
goto v_resetjp_4785_;
}
else
{
lean_inc(v_a_4784_);
lean_dec(v___x_4762_);
v___x_4786_ = lean_box(0);
v_isShared_4787_ = v_isSharedCheck_4791_;
goto v_resetjp_4785_;
}
v_resetjp_4785_:
{
lean_object* v___x_4789_; 
if (v_isShared_4787_ == 0)
{
v___x_4789_ = v___x_4786_;
goto v_reusejp_4788_;
}
else
{
lean_object* v_reuseFailAlloc_4790_; 
v_reuseFailAlloc_4790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4790_, 0, v_a_4784_);
v___x_4789_ = v_reuseFailAlloc_4790_;
goto v_reusejp_4788_;
}
v_reusejp_4788_:
{
return v___x_4789_;
}
}
}
}
else
{
lean_object* v___x_4792_; lean_object* v___x_4794_; 
lean_dec(v_a_4757_);
lean_dec_ref(v_b_4742_);
lean_dec_ref(v_a_4741_);
v___x_4792_ = lean_box(0);
if (v_isShared_4760_ == 0)
{
lean_ctor_set(v___x_4759_, 0, v___x_4792_);
v___x_4794_ = v___x_4759_;
goto v_reusejp_4793_;
}
else
{
lean_object* v_reuseFailAlloc_4795_; 
v_reuseFailAlloc_4795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4795_, 0, v___x_4792_);
v___x_4794_ = v_reuseFailAlloc_4795_;
goto v_reusejp_4793_;
}
v_reusejp_4793_:
{
return v___x_4794_;
}
}
}
}
else
{
lean_object* v_a_4797_; lean_object* v___x_4799_; uint8_t v_isShared_4800_; uint8_t v_isSharedCheck_4804_; 
lean_dec_ref(v_b_4742_);
lean_dec_ref(v_a_4741_);
v_a_4797_ = lean_ctor_get(v___x_4756_, 0);
v_isSharedCheck_4804_ = !lean_is_exclusive(v___x_4756_);
if (v_isSharedCheck_4804_ == 0)
{
v___x_4799_ = v___x_4756_;
v_isShared_4800_ = v_isSharedCheck_4804_;
goto v_resetjp_4798_;
}
else
{
lean_inc(v_a_4797_);
lean_dec(v___x_4756_);
v___x_4799_ = lean_box(0);
v_isShared_4800_ = v_isSharedCheck_4804_;
goto v_resetjp_4798_;
}
v_resetjp_4798_:
{
lean_object* v___x_4802_; 
if (v_isShared_4800_ == 0)
{
v___x_4802_ = v___x_4799_;
goto v_reusejp_4801_;
}
else
{
lean_object* v_reuseFailAlloc_4803_; 
v_reuseFailAlloc_4803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4803_, 0, v_a_4797_);
v___x_4802_ = v_reuseFailAlloc_4803_;
goto v_reusejp_4801_;
}
v_reusejp_4801_:
{
return v___x_4802_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq___boxed(lean_object* v_a_4805_, lean_object* v_b_4806_, lean_object* v_a_4807_, lean_object* v_a_4808_, lean_object* v_a_4809_, lean_object* v_a_4810_, lean_object* v_a_4811_, lean_object* v_a_4812_, lean_object* v_a_4813_, lean_object* v_a_4814_, lean_object* v_a_4815_, lean_object* v_a_4816_, lean_object* v_a_4817_, lean_object* v_a_4818_){
_start:
{
lean_object* v_res_4819_; 
v_res_4819_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(v_a_4805_, v_b_4806_, v_a_4807_, v_a_4808_, v_a_4809_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_);
lean_dec(v_a_4817_);
lean_dec_ref(v_a_4816_);
lean_dec(v_a_4815_);
lean_dec_ref(v_a_4814_);
lean_dec(v_a_4813_);
lean_dec_ref(v_a_4812_);
lean_dec(v_a_4811_);
lean_dec_ref(v_a_4810_);
lean_dec(v_a_4809_);
lean_dec(v_a_4808_);
lean_dec(v_a_4807_);
return v_res_4819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(lean_object* v_a_4820_, lean_object* v_b_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_, lean_object* v_a_4827_, lean_object* v_a_4828_, lean_object* v_a_4829_, lean_object* v_a_4830_, lean_object* v_a_4831_, lean_object* v_a_4832_){
_start:
{
lean_object* v___x_4834_; 
v___x_4834_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_, v_a_4832_);
if (lean_ptr_tag(v___x_4834_) == 0)
{
lean_object* v_a_4835_; lean_object* v___x_4836_; 
v_a_4835_ = lean_ctor_get(v___x_4834_, 0);
lean_inc(v_a_4835_);
lean_dec_ref_known(v___x_4834_, 1);
lean_inc_ref(v_a_4820_);
v___x_4836_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_4820_, v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_, v_a_4832_);
if (lean_ptr_tag(v___x_4836_) == 0)
{
lean_object* v_a_4837_; lean_object* v_fst_4838_; lean_object* v___x_4839_; 
v_a_4837_ = lean_ctor_get(v___x_4836_, 0);
lean_inc(v_a_4837_);
lean_dec_ref_known(v___x_4836_, 1);
v_fst_4838_ = lean_ctor_get(v_a_4837_, 0);
lean_inc(v_fst_4838_);
lean_dec(v_a_4837_);
lean_inc_ref(v_b_4821_);
v___x_4839_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_4821_, v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_, v_a_4832_);
if (lean_ptr_tag(v___x_4839_) == 0)
{
lean_object* v_a_4840_; lean_object* v_fst_4841_; lean_object* v___x_4843_; uint8_t v_isShared_4844_; uint8_t v_isSharedCheck_4904_; 
v_a_4840_ = lean_ctor_get(v___x_4839_, 0);
lean_inc(v_a_4840_);
lean_dec_ref_known(v___x_4839_, 1);
v_fst_4841_ = lean_ctor_get(v_a_4840_, 0);
v_isSharedCheck_4904_ = !lean_is_exclusive(v_a_4840_);
if (v_isSharedCheck_4904_ == 0)
{
lean_object* v_unused_4905_; 
v_unused_4905_ = lean_ctor_get(v_a_4840_, 1);
lean_dec(v_unused_4905_);
v___x_4843_ = v_a_4840_;
v_isShared_4844_ = v_isSharedCheck_4904_;
goto v_resetjp_4842_;
}
else
{
lean_inc(v_fst_4841_);
lean_dec(v_a_4840_);
v___x_4843_ = lean_box(0);
v_isShared_4844_ = v_isSharedCheck_4904_;
goto v_resetjp_4842_;
}
v_resetjp_4842_:
{
lean_object* v_id_4845_; lean_object* v_structId_4846_; uint8_t v___x_4847_; lean_object* v___x_4848_; 
v_id_4845_ = lean_ctor_get(v_a_4835_, 0);
lean_inc(v_id_4845_);
v_structId_4846_ = lean_ctor_get(v_a_4835_, 1);
lean_inc(v_structId_4846_);
lean_dec(v_a_4835_);
v___x_4847_ = 0;
v___x_4848_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4838_, v___x_4847_, v_structId_4846_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_, v_a_4832_);
if (lean_ptr_tag(v___x_4848_) == 0)
{
lean_object* v_a_4849_; lean_object* v___x_4851_; uint8_t v_isShared_4852_; uint8_t v_isSharedCheck_4895_; 
v_a_4849_ = lean_ctor_get(v___x_4848_, 0);
v_isSharedCheck_4895_ = !lean_is_exclusive(v___x_4848_);
if (v_isSharedCheck_4895_ == 0)
{
v___x_4851_ = v___x_4848_;
v_isShared_4852_ = v_isSharedCheck_4895_;
goto v_resetjp_4850_;
}
else
{
lean_inc(v_a_4849_);
lean_dec(v___x_4848_);
v___x_4851_ = lean_box(0);
v_isShared_4852_ = v_isSharedCheck_4895_;
goto v_resetjp_4850_;
}
v_resetjp_4850_:
{
if (lean_obj_tag(v_a_4849_) == 1)
{
lean_object* v_val_4853_; lean_object* v___x_4854_; 
lean_del_object(v___x_4851_);
v_val_4853_ = lean_ctor_get(v_a_4849_, 0);
lean_inc(v_val_4853_);
lean_dec_ref_known(v_a_4849_, 1);
v___x_4854_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4841_, v___x_4847_, v_structId_4846_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_, v_a_4832_);
if (lean_ptr_tag(v___x_4854_) == 0)
{
lean_object* v_a_4855_; lean_object* v___x_4857_; uint8_t v_isShared_4858_; uint8_t v_isSharedCheck_4882_; 
v_a_4855_ = lean_ctor_get(v___x_4854_, 0);
v_isSharedCheck_4882_ = !lean_is_exclusive(v___x_4854_);
if (v_isSharedCheck_4882_ == 0)
{
v___x_4857_ = v___x_4854_;
v_isShared_4858_ = v_isSharedCheck_4882_;
goto v_resetjp_4856_;
}
else
{
lean_inc(v_a_4855_);
lean_dec(v___x_4854_);
v___x_4857_ = lean_box(0);
v_isShared_4858_ = v_isSharedCheck_4882_;
goto v_resetjp_4856_;
}
v_resetjp_4856_:
{
if (lean_obj_tag(v_a_4855_) == 1)
{
lean_object* v_val_4859_; lean_object* v___x_4861_; 
v_val_4859_ = lean_ctor_get(v_a_4855_, 0);
lean_inc_n(v_val_4859_, 2);
lean_dec_ref_known(v_a_4855_, 1);
lean_inc(v_val_4853_);
if (v_isShared_4844_ == 0)
{
lean_ctor_set_tag(v___x_4843_, 3);
lean_ctor_set(v___x_4843_, 1, v_val_4859_);
lean_ctor_set(v___x_4843_, 0, v_val_4853_);
v___x_4861_ = v___x_4843_;
goto v_reusejp_4860_;
}
else
{
lean_object* v_reuseFailAlloc_4877_; 
v_reuseFailAlloc_4877_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4877_, 0, v_val_4853_);
lean_ctor_set(v_reuseFailAlloc_4877_, 1, v_val_4859_);
v___x_4861_ = v_reuseFailAlloc_4877_;
goto v_reusejp_4860_;
}
v_reusejp_4860_:
{
lean_object* v___x_4862_; lean_object* v___x_4863_; uint8_t v___x_4864_; 
v___x_4862_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4861_);
v___x_4863_ = lean_box(0);
v___x_4864_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4862_, v___x_4863_);
if (v___x_4864_ == 0)
{
lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; 
lean_del_object(v___x_4857_);
lean_inc(v_val_4859_);
lean_inc(v_val_4853_);
lean_inc(v_id_4845_);
lean_inc_ref(v_b_4821_);
lean_inc_ref(v_a_4820_);
v___x_4865_ = lean_alloc_ctor(11, 5, 0);
lean_ctor_set(v___x_4865_, 0, v_a_4820_);
lean_ctor_set(v___x_4865_, 1, v_b_4821_);
lean_ctor_set(v___x_4865_, 2, v_id_4845_);
lean_ctor_set(v___x_4865_, 3, v_val_4853_);
lean_ctor_set(v___x_4865_, 4, v_val_4859_);
lean_inc(v___x_4862_);
v___x_4866_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4866_, 0, v___x_4862_);
lean_ctor_set(v___x_4866_, 1, v___x_4865_);
lean_ctor_set_uint8(v___x_4866_, sizeof(void*)*2, v___x_4847_);
v___x_4867_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_4866_, v_structId_4846_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_, v_a_4832_);
if (lean_ptr_tag(v___x_4867_) == 0)
{
lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; 
lean_dec_ref_known(v___x_4867_, 1);
v___x_4868_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_4869_ = l_Lean_Grind_Linarith_Poly_mul(v___x_4862_, v___x_4868_);
v___x_4870_ = lean_alloc_ctor(11, 5, 0);
lean_ctor_set(v___x_4870_, 0, v_b_4821_);
lean_ctor_set(v___x_4870_, 1, v_a_4820_);
lean_ctor_set(v___x_4870_, 2, v_id_4845_);
lean_ctor_set(v___x_4870_, 3, v_val_4859_);
lean_ctor_set(v___x_4870_, 4, v_val_4853_);
v___x_4871_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4871_, 0, v___x_4869_);
lean_ctor_set(v___x_4871_, 1, v___x_4870_);
lean_ctor_set_uint8(v___x_4871_, sizeof(void*)*2, v___x_4847_);
v___x_4872_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_4871_, v_structId_4846_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_, v_a_4832_);
lean_dec(v_structId_4846_);
return v___x_4872_;
}
else
{
lean_dec(v___x_4862_);
lean_dec(v_val_4859_);
lean_dec(v_val_4853_);
lean_dec(v_structId_4846_);
lean_dec(v_id_4845_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
return v___x_4867_;
}
}
else
{
lean_object* v___x_4873_; lean_object* v___x_4875_; 
lean_dec(v___x_4862_);
lean_dec(v_val_4859_);
lean_dec(v_val_4853_);
lean_dec(v_structId_4846_);
lean_dec(v_id_4845_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v___x_4873_ = lean_box(0);
if (v_isShared_4858_ == 0)
{
lean_ctor_set(v___x_4857_, 0, v___x_4873_);
v___x_4875_ = v___x_4857_;
goto v_reusejp_4874_;
}
else
{
lean_object* v_reuseFailAlloc_4876_; 
v_reuseFailAlloc_4876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4876_, 0, v___x_4873_);
v___x_4875_ = v_reuseFailAlloc_4876_;
goto v_reusejp_4874_;
}
v_reusejp_4874_:
{
return v___x_4875_;
}
}
}
}
else
{
lean_object* v___x_4878_; lean_object* v___x_4880_; 
lean_dec(v_a_4855_);
lean_dec(v_val_4853_);
lean_dec(v_structId_4846_);
lean_dec(v_id_4845_);
lean_del_object(v___x_4843_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v___x_4878_ = lean_box(0);
if (v_isShared_4858_ == 0)
{
lean_ctor_set(v___x_4857_, 0, v___x_4878_);
v___x_4880_ = v___x_4857_;
goto v_reusejp_4879_;
}
else
{
lean_object* v_reuseFailAlloc_4881_; 
v_reuseFailAlloc_4881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4881_, 0, v___x_4878_);
v___x_4880_ = v_reuseFailAlloc_4881_;
goto v_reusejp_4879_;
}
v_reusejp_4879_:
{
return v___x_4880_;
}
}
}
}
else
{
lean_object* v_a_4883_; lean_object* v___x_4885_; uint8_t v_isShared_4886_; uint8_t v_isSharedCheck_4890_; 
lean_dec(v_val_4853_);
lean_dec(v_structId_4846_);
lean_dec(v_id_4845_);
lean_del_object(v___x_4843_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v_a_4883_ = lean_ctor_get(v___x_4854_, 0);
v_isSharedCheck_4890_ = !lean_is_exclusive(v___x_4854_);
if (v_isSharedCheck_4890_ == 0)
{
v___x_4885_ = v___x_4854_;
v_isShared_4886_ = v_isSharedCheck_4890_;
goto v_resetjp_4884_;
}
else
{
lean_inc(v_a_4883_);
lean_dec(v___x_4854_);
v___x_4885_ = lean_box(0);
v_isShared_4886_ = v_isSharedCheck_4890_;
goto v_resetjp_4884_;
}
v_resetjp_4884_:
{
lean_object* v___x_4888_; 
if (v_isShared_4886_ == 0)
{
v___x_4888_ = v___x_4885_;
goto v_reusejp_4887_;
}
else
{
lean_object* v_reuseFailAlloc_4889_; 
v_reuseFailAlloc_4889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4889_, 0, v_a_4883_);
v___x_4888_ = v_reuseFailAlloc_4889_;
goto v_reusejp_4887_;
}
v_reusejp_4887_:
{
return v___x_4888_;
}
}
}
}
else
{
lean_object* v___x_4891_; lean_object* v___x_4893_; 
lean_dec(v_a_4849_);
lean_dec(v_structId_4846_);
lean_dec(v_id_4845_);
lean_del_object(v___x_4843_);
lean_dec(v_fst_4841_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v___x_4891_ = lean_box(0);
if (v_isShared_4852_ == 0)
{
lean_ctor_set(v___x_4851_, 0, v___x_4891_);
v___x_4893_ = v___x_4851_;
goto v_reusejp_4892_;
}
else
{
lean_object* v_reuseFailAlloc_4894_; 
v_reuseFailAlloc_4894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4894_, 0, v___x_4891_);
v___x_4893_ = v_reuseFailAlloc_4894_;
goto v_reusejp_4892_;
}
v_reusejp_4892_:
{
return v___x_4893_;
}
}
}
}
else
{
lean_object* v_a_4896_; lean_object* v___x_4898_; uint8_t v_isShared_4899_; uint8_t v_isSharedCheck_4903_; 
lean_dec(v_structId_4846_);
lean_dec(v_id_4845_);
lean_del_object(v___x_4843_);
lean_dec(v_fst_4841_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v_a_4896_ = lean_ctor_get(v___x_4848_, 0);
v_isSharedCheck_4903_ = !lean_is_exclusive(v___x_4848_);
if (v_isSharedCheck_4903_ == 0)
{
v___x_4898_ = v___x_4848_;
v_isShared_4899_ = v_isSharedCheck_4903_;
goto v_resetjp_4897_;
}
else
{
lean_inc(v_a_4896_);
lean_dec(v___x_4848_);
v___x_4898_ = lean_box(0);
v_isShared_4899_ = v_isSharedCheck_4903_;
goto v_resetjp_4897_;
}
v_resetjp_4897_:
{
lean_object* v___x_4901_; 
if (v_isShared_4899_ == 0)
{
v___x_4901_ = v___x_4898_;
goto v_reusejp_4900_;
}
else
{
lean_object* v_reuseFailAlloc_4902_; 
v_reuseFailAlloc_4902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4902_, 0, v_a_4896_);
v___x_4901_ = v_reuseFailAlloc_4902_;
goto v_reusejp_4900_;
}
v_reusejp_4900_:
{
return v___x_4901_;
}
}
}
}
}
else
{
lean_object* v_a_4906_; lean_object* v___x_4908_; uint8_t v_isShared_4909_; uint8_t v_isSharedCheck_4913_; 
lean_dec(v_fst_4838_);
lean_dec(v_a_4835_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v_a_4906_ = lean_ctor_get(v___x_4839_, 0);
v_isSharedCheck_4913_ = !lean_is_exclusive(v___x_4839_);
if (v_isSharedCheck_4913_ == 0)
{
v___x_4908_ = v___x_4839_;
v_isShared_4909_ = v_isSharedCheck_4913_;
goto v_resetjp_4907_;
}
else
{
lean_inc(v_a_4906_);
lean_dec(v___x_4839_);
v___x_4908_ = lean_box(0);
v_isShared_4909_ = v_isSharedCheck_4913_;
goto v_resetjp_4907_;
}
v_resetjp_4907_:
{
lean_object* v___x_4911_; 
if (v_isShared_4909_ == 0)
{
v___x_4911_ = v___x_4908_;
goto v_reusejp_4910_;
}
else
{
lean_object* v_reuseFailAlloc_4912_; 
v_reuseFailAlloc_4912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4912_, 0, v_a_4906_);
v___x_4911_ = v_reuseFailAlloc_4912_;
goto v_reusejp_4910_;
}
v_reusejp_4910_:
{
return v___x_4911_;
}
}
}
}
else
{
lean_object* v_a_4914_; lean_object* v___x_4916_; uint8_t v_isShared_4917_; uint8_t v_isSharedCheck_4921_; 
lean_dec(v_a_4835_);
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v_a_4914_ = lean_ctor_get(v___x_4836_, 0);
v_isSharedCheck_4921_ = !lean_is_exclusive(v___x_4836_);
if (v_isSharedCheck_4921_ == 0)
{
v___x_4916_ = v___x_4836_;
v_isShared_4917_ = v_isSharedCheck_4921_;
goto v_resetjp_4915_;
}
else
{
lean_inc(v_a_4914_);
lean_dec(v___x_4836_);
v___x_4916_ = lean_box(0);
v_isShared_4917_ = v_isSharedCheck_4921_;
goto v_resetjp_4915_;
}
v_resetjp_4915_:
{
lean_object* v___x_4919_; 
if (v_isShared_4917_ == 0)
{
v___x_4919_ = v___x_4916_;
goto v_reusejp_4918_;
}
else
{
lean_object* v_reuseFailAlloc_4920_; 
v_reuseFailAlloc_4920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4920_, 0, v_a_4914_);
v___x_4919_ = v_reuseFailAlloc_4920_;
goto v_reusejp_4918_;
}
v_reusejp_4918_:
{
return v___x_4919_;
}
}
}
}
else
{
lean_object* v_a_4922_; lean_object* v___x_4924_; uint8_t v_isShared_4925_; uint8_t v_isSharedCheck_4929_; 
lean_dec_ref(v_b_4821_);
lean_dec_ref(v_a_4820_);
v_a_4922_ = lean_ctor_get(v___x_4834_, 0);
v_isSharedCheck_4929_ = !lean_is_exclusive(v___x_4834_);
if (v_isSharedCheck_4929_ == 0)
{
v___x_4924_ = v___x_4834_;
v_isShared_4925_ = v_isSharedCheck_4929_;
goto v_resetjp_4923_;
}
else
{
lean_inc(v_a_4922_);
lean_dec(v___x_4834_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27___boxed(lean_object* v_a_4930_, lean_object* v_b_4931_, lean_object* v_a_4932_, lean_object* v_a_4933_, lean_object* v_a_4934_, lean_object* v_a_4935_, lean_object* v_a_4936_, lean_object* v_a_4937_, lean_object* v_a_4938_, lean_object* v_a_4939_, lean_object* v_a_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_){
_start:
{
lean_object* v_res_4944_; 
v_res_4944_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(v_a_4930_, v_b_4931_, v_a_4932_, v_a_4933_, v_a_4934_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_);
lean_dec(v_a_4942_);
lean_dec_ref(v_a_4941_);
lean_dec(v_a_4940_);
lean_dec_ref(v_a_4939_);
lean_dec(v_a_4938_);
lean_dec_ref(v_a_4937_);
lean_dec(v_a_4936_);
lean_dec_ref(v_a_4935_);
lean_dec(v_a_4934_);
lean_dec(v_a_4933_);
lean_dec(v_a_4932_);
return v_res_4944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(lean_object* v_a_4945_, lean_object* v_b_4946_, lean_object* v_a_4947_, lean_object* v_a_4948_, lean_object* v_a_4949_, lean_object* v_a_4950_, lean_object* v_a_4951_, lean_object* v_a_4952_, lean_object* v_a_4953_, lean_object* v_a_4954_, lean_object* v_a_4955_, lean_object* v_a_4956_, lean_object* v_a_4957_){
_start:
{
lean_object* v___x_4959_; 
v___x_4959_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_, v_a_4957_);
if (lean_ptr_tag(v___x_4959_) == 0)
{
lean_object* v_a_4960_; lean_object* v___x_4961_; 
v_a_4960_ = lean_ctor_get(v___x_4959_, 0);
lean_inc(v_a_4960_);
lean_dec_ref_known(v___x_4959_, 1);
lean_inc_ref(v_a_4945_);
v___x_4961_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_4945_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_, v_a_4957_);
if (lean_ptr_tag(v___x_4961_) == 0)
{
lean_object* v_a_4962_; lean_object* v_fst_4963_; lean_object* v___x_4965_; uint8_t v_isShared_4966_; uint8_t v_isSharedCheck_5039_; 
v_a_4962_ = lean_ctor_get(v___x_4961_, 0);
lean_inc(v_a_4962_);
lean_dec_ref_known(v___x_4961_, 1);
v_fst_4963_ = lean_ctor_get(v_a_4962_, 0);
v_isSharedCheck_5039_ = !lean_is_exclusive(v_a_4962_);
if (v_isSharedCheck_5039_ == 0)
{
lean_object* v_unused_5040_; 
v_unused_5040_ = lean_ctor_get(v_a_4962_, 1);
lean_dec(v_unused_5040_);
v___x_4965_ = v_a_4962_;
v_isShared_4966_ = v_isSharedCheck_5039_;
goto v_resetjp_4964_;
}
else
{
lean_inc(v_fst_4963_);
lean_dec(v_a_4962_);
v___x_4965_ = lean_box(0);
v_isShared_4966_ = v_isSharedCheck_5039_;
goto v_resetjp_4964_;
}
v_resetjp_4964_:
{
lean_object* v___x_4967_; 
lean_inc_ref(v_b_4946_);
v___x_4967_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_4946_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_, v_a_4957_);
if (lean_ptr_tag(v___x_4967_) == 0)
{
lean_object* v_a_4968_; lean_object* v_fst_4969_; lean_object* v___x_4971_; uint8_t v_isShared_4972_; uint8_t v_isSharedCheck_5029_; 
v_a_4968_ = lean_ctor_get(v___x_4967_, 0);
lean_inc(v_a_4968_);
lean_dec_ref_known(v___x_4967_, 1);
v_fst_4969_ = lean_ctor_get(v_a_4968_, 0);
v_isSharedCheck_5029_ = !lean_is_exclusive(v_a_4968_);
if (v_isSharedCheck_5029_ == 0)
{
lean_object* v_unused_5030_; 
v_unused_5030_ = lean_ctor_get(v_a_4968_, 1);
lean_dec(v_unused_5030_);
v___x_4971_ = v_a_4968_;
v_isShared_4972_ = v_isSharedCheck_5029_;
goto v_resetjp_4970_;
}
else
{
lean_inc(v_fst_4969_);
lean_dec(v_a_4968_);
v___x_4971_ = lean_box(0);
v_isShared_4972_ = v_isSharedCheck_5029_;
goto v_resetjp_4970_;
}
v_resetjp_4970_:
{
lean_object* v_id_4973_; lean_object* v_structId_4974_; uint8_t v___x_4975_; lean_object* v___x_4976_; 
v_id_4973_ = lean_ctor_get(v_a_4960_, 0);
lean_inc(v_id_4973_);
v_structId_4974_ = lean_ctor_get(v_a_4960_, 1);
lean_inc(v_structId_4974_);
lean_dec(v_a_4960_);
v___x_4975_ = 0;
v___x_4976_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4963_, v___x_4975_, v_structId_4974_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_, v_a_4957_);
if (lean_ptr_tag(v___x_4976_) == 0)
{
lean_object* v_a_4977_; lean_object* v___x_4979_; uint8_t v_isShared_4980_; uint8_t v_isSharedCheck_5020_; 
v_a_4977_ = lean_ctor_get(v___x_4976_, 0);
v_isSharedCheck_5020_ = !lean_is_exclusive(v___x_4976_);
if (v_isSharedCheck_5020_ == 0)
{
v___x_4979_ = v___x_4976_;
v_isShared_4980_ = v_isSharedCheck_5020_;
goto v_resetjp_4978_;
}
else
{
lean_inc(v_a_4977_);
lean_dec(v___x_4976_);
v___x_4979_ = lean_box(0);
v_isShared_4980_ = v_isSharedCheck_5020_;
goto v_resetjp_4978_;
}
v_resetjp_4978_:
{
if (lean_obj_tag(v_a_4977_) == 1)
{
lean_object* v_val_4981_; lean_object* v___x_4982_; 
lean_del_object(v___x_4979_);
v_val_4981_ = lean_ctor_get(v_a_4977_, 0);
lean_inc(v_val_4981_);
lean_dec_ref_known(v_a_4977_, 1);
v___x_4982_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4969_, v___x_4975_, v_structId_4974_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_, v_a_4957_);
if (lean_ptr_tag(v___x_4982_) == 0)
{
lean_object* v_a_4983_; lean_object* v___x_4985_; uint8_t v_isShared_4986_; uint8_t v_isSharedCheck_5007_; 
v_a_4983_ = lean_ctor_get(v___x_4982_, 0);
v_isSharedCheck_5007_ = !lean_is_exclusive(v___x_4982_);
if (v_isSharedCheck_5007_ == 0)
{
v___x_4985_ = v___x_4982_;
v_isShared_4986_ = v_isSharedCheck_5007_;
goto v_resetjp_4984_;
}
else
{
lean_inc(v_a_4983_);
lean_dec(v___x_4982_);
v___x_4985_ = lean_box(0);
v_isShared_4986_ = v_isSharedCheck_5007_;
goto v_resetjp_4984_;
}
v_resetjp_4984_:
{
if (lean_obj_tag(v_a_4983_) == 1)
{
lean_object* v_val_4987_; lean_object* v___x_4989_; 
v_val_4987_ = lean_ctor_get(v_a_4983_, 0);
lean_inc_n(v_val_4987_, 2);
lean_dec_ref_known(v_a_4983_, 1);
lean_inc(v_val_4981_);
if (v_isShared_4972_ == 0)
{
lean_ctor_set_tag(v___x_4971_, 3);
lean_ctor_set(v___x_4971_, 1, v_val_4987_);
lean_ctor_set(v___x_4971_, 0, v_val_4981_);
v___x_4989_ = v___x_4971_;
goto v_reusejp_4988_;
}
else
{
lean_object* v_reuseFailAlloc_5002_; 
v_reuseFailAlloc_5002_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5002_, 0, v_val_4981_);
lean_ctor_set(v_reuseFailAlloc_5002_, 1, v_val_4987_);
v___x_4989_ = v_reuseFailAlloc_5002_;
goto v_reusejp_4988_;
}
v_reusejp_4988_:
{
lean_object* v___x_4990_; lean_object* v___x_4991_; uint8_t v___x_4992_; 
v___x_4990_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4989_);
v___x_4991_ = lean_box(0);
v___x_4992_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4990_, v___x_4991_);
if (v___x_4992_ == 0)
{
lean_object* v___x_4993_; lean_object* v___x_4995_; 
lean_del_object(v___x_4985_);
v___x_4993_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_4993_, 0, v_a_4945_);
lean_ctor_set(v___x_4993_, 1, v_b_4946_);
lean_ctor_set(v___x_4993_, 2, v_id_4973_);
lean_ctor_set(v___x_4993_, 3, v_val_4981_);
lean_ctor_set(v___x_4993_, 4, v_val_4987_);
if (v_isShared_4966_ == 0)
{
lean_ctor_set(v___x_4965_, 1, v___x_4993_);
lean_ctor_set(v___x_4965_, 0, v___x_4990_);
v___x_4995_ = v___x_4965_;
goto v_reusejp_4994_;
}
else
{
lean_object* v_reuseFailAlloc_4997_; 
v_reuseFailAlloc_4997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4997_, 0, v___x_4990_);
lean_ctor_set(v_reuseFailAlloc_4997_, 1, v___x_4993_);
v___x_4995_ = v_reuseFailAlloc_4997_;
goto v_reusejp_4994_;
}
v_reusejp_4994_:
{
lean_object* v___x_4996_; 
v___x_4996_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v___x_4995_, v_structId_4974_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_, v_a_4957_);
lean_dec(v_structId_4974_);
return v___x_4996_;
}
}
else
{
lean_object* v___x_4998_; lean_object* v___x_5000_; 
lean_dec(v___x_4990_);
lean_dec(v_val_4987_);
lean_dec(v_val_4981_);
lean_dec(v_structId_4974_);
lean_dec(v_id_4973_);
lean_del_object(v___x_4965_);
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v___x_4998_ = lean_box(0);
if (v_isShared_4986_ == 0)
{
lean_ctor_set(v___x_4985_, 0, v___x_4998_);
v___x_5000_ = v___x_4985_;
goto v_reusejp_4999_;
}
else
{
lean_object* v_reuseFailAlloc_5001_; 
v_reuseFailAlloc_5001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5001_, 0, v___x_4998_);
v___x_5000_ = v_reuseFailAlloc_5001_;
goto v_reusejp_4999_;
}
v_reusejp_4999_:
{
return v___x_5000_;
}
}
}
}
else
{
lean_object* v___x_5003_; lean_object* v___x_5005_; 
lean_dec(v_a_4983_);
lean_dec(v_val_4981_);
lean_dec(v_structId_4974_);
lean_dec(v_id_4973_);
lean_del_object(v___x_4971_);
lean_del_object(v___x_4965_);
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v___x_5003_ = lean_box(0);
if (v_isShared_4986_ == 0)
{
lean_ctor_set(v___x_4985_, 0, v___x_5003_);
v___x_5005_ = v___x_4985_;
goto v_reusejp_5004_;
}
else
{
lean_object* v_reuseFailAlloc_5006_; 
v_reuseFailAlloc_5006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5006_, 0, v___x_5003_);
v___x_5005_ = v_reuseFailAlloc_5006_;
goto v_reusejp_5004_;
}
v_reusejp_5004_:
{
return v___x_5005_;
}
}
}
}
else
{
lean_object* v_a_5008_; lean_object* v___x_5010_; uint8_t v_isShared_5011_; uint8_t v_isSharedCheck_5015_; 
lean_dec(v_val_4981_);
lean_dec(v_structId_4974_);
lean_dec(v_id_4973_);
lean_del_object(v___x_4971_);
lean_del_object(v___x_4965_);
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v_a_5008_ = lean_ctor_get(v___x_4982_, 0);
v_isSharedCheck_5015_ = !lean_is_exclusive(v___x_4982_);
if (v_isSharedCheck_5015_ == 0)
{
v___x_5010_ = v___x_4982_;
v_isShared_5011_ = v_isSharedCheck_5015_;
goto v_resetjp_5009_;
}
else
{
lean_inc(v_a_5008_);
lean_dec(v___x_4982_);
v___x_5010_ = lean_box(0);
v_isShared_5011_ = v_isSharedCheck_5015_;
goto v_resetjp_5009_;
}
v_resetjp_5009_:
{
lean_object* v___x_5013_; 
if (v_isShared_5011_ == 0)
{
v___x_5013_ = v___x_5010_;
goto v_reusejp_5012_;
}
else
{
lean_object* v_reuseFailAlloc_5014_; 
v_reuseFailAlloc_5014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5014_, 0, v_a_5008_);
v___x_5013_ = v_reuseFailAlloc_5014_;
goto v_reusejp_5012_;
}
v_reusejp_5012_:
{
return v___x_5013_;
}
}
}
}
else
{
lean_object* v___x_5016_; lean_object* v___x_5018_; 
lean_dec(v_a_4977_);
lean_dec(v_structId_4974_);
lean_dec(v_id_4973_);
lean_del_object(v___x_4971_);
lean_dec(v_fst_4969_);
lean_del_object(v___x_4965_);
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v___x_5016_ = lean_box(0);
if (v_isShared_4980_ == 0)
{
lean_ctor_set(v___x_4979_, 0, v___x_5016_);
v___x_5018_ = v___x_4979_;
goto v_reusejp_5017_;
}
else
{
lean_object* v_reuseFailAlloc_5019_; 
v_reuseFailAlloc_5019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5019_, 0, v___x_5016_);
v___x_5018_ = v_reuseFailAlloc_5019_;
goto v_reusejp_5017_;
}
v_reusejp_5017_:
{
return v___x_5018_;
}
}
}
}
else
{
lean_object* v_a_5021_; lean_object* v___x_5023_; uint8_t v_isShared_5024_; uint8_t v_isSharedCheck_5028_; 
lean_dec(v_structId_4974_);
lean_dec(v_id_4973_);
lean_del_object(v___x_4971_);
lean_dec(v_fst_4969_);
lean_del_object(v___x_4965_);
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v_a_5021_ = lean_ctor_get(v___x_4976_, 0);
v_isSharedCheck_5028_ = !lean_is_exclusive(v___x_4976_);
if (v_isSharedCheck_5028_ == 0)
{
v___x_5023_ = v___x_4976_;
v_isShared_5024_ = v_isSharedCheck_5028_;
goto v_resetjp_5022_;
}
else
{
lean_inc(v_a_5021_);
lean_dec(v___x_4976_);
v___x_5023_ = lean_box(0);
v_isShared_5024_ = v_isSharedCheck_5028_;
goto v_resetjp_5022_;
}
v_resetjp_5022_:
{
lean_object* v___x_5026_; 
if (v_isShared_5024_ == 0)
{
v___x_5026_ = v___x_5023_;
goto v_reusejp_5025_;
}
else
{
lean_object* v_reuseFailAlloc_5027_; 
v_reuseFailAlloc_5027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5027_, 0, v_a_5021_);
v___x_5026_ = v_reuseFailAlloc_5027_;
goto v_reusejp_5025_;
}
v_reusejp_5025_:
{
return v___x_5026_;
}
}
}
}
}
else
{
lean_object* v_a_5031_; lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5038_; 
lean_del_object(v___x_4965_);
lean_dec(v_fst_4963_);
lean_dec(v_a_4960_);
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v_a_5031_ = lean_ctor_get(v___x_4967_, 0);
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_4967_);
if (v_isSharedCheck_5038_ == 0)
{
v___x_5033_ = v___x_4967_;
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
else
{
lean_inc(v_a_5031_);
lean_dec(v___x_4967_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
lean_object* v___x_5036_; 
if (v_isShared_5034_ == 0)
{
v___x_5036_ = v___x_5033_;
goto v_reusejp_5035_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_a_5031_);
v___x_5036_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5035_;
}
v_reusejp_5035_:
{
return v___x_5036_;
}
}
}
}
}
else
{
lean_object* v_a_5041_; lean_object* v___x_5043_; uint8_t v_isShared_5044_; uint8_t v_isSharedCheck_5048_; 
lean_dec(v_a_4960_);
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v_a_5041_ = lean_ctor_get(v___x_4961_, 0);
v_isSharedCheck_5048_ = !lean_is_exclusive(v___x_4961_);
if (v_isSharedCheck_5048_ == 0)
{
v___x_5043_ = v___x_4961_;
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
else
{
lean_inc(v_a_5041_);
lean_dec(v___x_4961_);
v___x_5043_ = lean_box(0);
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
v_resetjp_5042_:
{
lean_object* v___x_5046_; 
if (v_isShared_5044_ == 0)
{
v___x_5046_ = v___x_5043_;
goto v_reusejp_5045_;
}
else
{
lean_object* v_reuseFailAlloc_5047_; 
v_reuseFailAlloc_5047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5047_, 0, v_a_5041_);
v___x_5046_ = v_reuseFailAlloc_5047_;
goto v_reusejp_5045_;
}
v_reusejp_5045_:
{
return v___x_5046_;
}
}
}
}
else
{
lean_object* v_a_5049_; lean_object* v___x_5051_; uint8_t v_isShared_5052_; uint8_t v_isSharedCheck_5056_; 
lean_dec_ref(v_b_4946_);
lean_dec_ref(v_a_4945_);
v_a_5049_ = lean_ctor_get(v___x_4959_, 0);
v_isSharedCheck_5056_ = !lean_is_exclusive(v___x_4959_);
if (v_isSharedCheck_5056_ == 0)
{
v___x_5051_ = v___x_4959_;
v_isShared_5052_ = v_isSharedCheck_5056_;
goto v_resetjp_5050_;
}
else
{
lean_inc(v_a_5049_);
lean_dec(v___x_4959_);
v___x_5051_ = lean_box(0);
v_isShared_5052_ = v_isSharedCheck_5056_;
goto v_resetjp_5050_;
}
v_resetjp_5050_:
{
lean_object* v___x_5054_; 
if (v_isShared_5052_ == 0)
{
v___x_5054_ = v___x_5051_;
goto v_reusejp_5053_;
}
else
{
lean_object* v_reuseFailAlloc_5055_; 
v_reuseFailAlloc_5055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5055_, 0, v_a_5049_);
v___x_5054_ = v_reuseFailAlloc_5055_;
goto v_reusejp_5053_;
}
v_reusejp_5053_:
{
return v___x_5054_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq___boxed(lean_object* v_a_5057_, lean_object* v_b_5058_, lean_object* v_a_5059_, lean_object* v_a_5060_, lean_object* v_a_5061_, lean_object* v_a_5062_, lean_object* v_a_5063_, lean_object* v_a_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_){
_start:
{
lean_object* v_res_5071_; 
v_res_5071_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(v_a_5057_, v_b_5058_, v_a_5059_, v_a_5060_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_);
lean_dec(v_a_5069_);
lean_dec_ref(v_a_5068_);
lean_dec(v_a_5067_);
lean_dec_ref(v_a_5066_);
lean_dec(v_a_5065_);
lean_dec_ref(v_a_5064_);
lean_dec(v_a_5063_);
lean_dec_ref(v_a_5062_);
lean_dec(v_a_5061_);
lean_dec(v_a_5060_);
lean_dec(v_a_5059_);
return v_res_5071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq(lean_object* v_a_5072_, lean_object* v_b_5073_, lean_object* v_a_5074_, lean_object* v_a_5075_, lean_object* v_a_5076_, lean_object* v_a_5077_, lean_object* v_a_5078_, lean_object* v_a_5079_, lean_object* v_a_5080_, lean_object* v_a_5081_, lean_object* v_a_5082_, lean_object* v_a_5083_){
_start:
{
size_t v___x_5085_; size_t v___x_5086_; uint8_t v___x_5087_; 
v___x_5085_ = lean_ptr_addr(v_a_5072_);
v___x_5086_ = lean_ptr_addr(v_b_5073_);
v___x_5087_ = lean_usize_dec_eq(v___x_5085_, v___x_5086_);
if (v___x_5087_ == 0)
{
lean_object* v___x_5088_; 
v___x_5088_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_5072_, v_b_5073_, v_a_5074_, v_a_5082_);
if (lean_ptr_tag(v___x_5088_) == 0)
{
lean_object* v_a_5089_; 
v_a_5089_ = lean_ctor_get(v___x_5088_, 0);
lean_inc(v_a_5089_);
lean_dec_ref_known(v___x_5088_, 1);
if (lean_obj_tag(v_a_5089_) == 1)
{
lean_object* v_val_5090_; lean_object* v___x_5091_; 
v_val_5090_ = lean_ctor_get(v_a_5089_, 0);
lean_inc(v_val_5090_);
lean_dec_ref_known(v_a_5089_, 1);
v___x_5091_ = l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(v_val_5090_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
if (lean_ptr_tag(v___x_5091_) == 0)
{
lean_object* v_a_5092_; uint8_t v___x_5093_; 
v_a_5092_ = lean_ctor_get(v___x_5091_, 0);
lean_inc(v_a_5092_);
lean_dec_ref_known(v___x_5091_, 1);
v___x_5093_ = lean_unbox(v_a_5092_);
lean_dec(v_a_5092_);
if (v___x_5093_ == 0)
{
lean_object* v___x_5094_; 
v___x_5094_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_5090_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
if (lean_ptr_tag(v___x_5094_) == 0)
{
lean_object* v_a_5095_; uint8_t v___x_5096_; 
v_a_5095_ = lean_ctor_get(v___x_5094_, 0);
lean_inc(v_a_5095_);
lean_dec_ref_known(v___x_5094_, 1);
v___x_5096_ = lean_unbox(v_a_5095_);
lean_dec(v_a_5095_);
if (v___x_5096_ == 0)
{
lean_object* v___x_5097_; 
v___x_5097_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(v_a_5072_, v_b_5073_, v_val_5090_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
lean_dec(v_val_5090_);
return v___x_5097_;
}
else
{
lean_object* v___x_5098_; 
lean_dec(v_val_5090_);
v___x_5098_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_5072_, v_b_5073_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
return v___x_5098_;
}
}
else
{
lean_object* v_a_5099_; lean_object* v___x_5101_; uint8_t v_isShared_5102_; uint8_t v_isSharedCheck_5106_; 
lean_dec(v_val_5090_);
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v_a_5099_ = lean_ctor_get(v___x_5094_, 0);
v_isSharedCheck_5106_ = !lean_is_exclusive(v___x_5094_);
if (v_isSharedCheck_5106_ == 0)
{
v___x_5101_ = v___x_5094_;
v_isShared_5102_ = v_isSharedCheck_5106_;
goto v_resetjp_5100_;
}
else
{
lean_inc(v_a_5099_);
lean_dec(v___x_5094_);
v___x_5101_ = lean_box(0);
v_isShared_5102_ = v_isSharedCheck_5106_;
goto v_resetjp_5100_;
}
v_resetjp_5100_:
{
lean_object* v___x_5104_; 
if (v_isShared_5102_ == 0)
{
v___x_5104_ = v___x_5101_;
goto v_reusejp_5103_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v_a_5099_);
v___x_5104_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5103_;
}
v_reusejp_5103_:
{
return v___x_5104_;
}
}
}
}
else
{
lean_object* v___x_5107_; 
v___x_5107_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_5090_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
if (lean_ptr_tag(v___x_5107_) == 0)
{
lean_object* v_a_5108_; uint8_t v___x_5109_; 
v_a_5108_ = lean_ctor_get(v___x_5107_, 0);
lean_inc(v_a_5108_);
lean_dec_ref_known(v___x_5107_, 1);
v___x_5109_ = lean_unbox(v_a_5108_);
lean_dec(v_a_5108_);
if (v___x_5109_ == 0)
{
lean_object* v___x_5110_; 
v___x_5110_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(v_a_5072_, v_b_5073_, v_val_5090_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
lean_dec(v_val_5090_);
return v___x_5110_;
}
else
{
lean_object* v___x_5111_; 
v___x_5111_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(v_a_5072_, v_b_5073_, v_val_5090_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
lean_dec(v_val_5090_);
return v___x_5111_;
}
}
else
{
lean_object* v_a_5112_; lean_object* v___x_5114_; uint8_t v_isShared_5115_; uint8_t v_isSharedCheck_5119_; 
lean_dec(v_val_5090_);
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v_a_5112_ = lean_ctor_get(v___x_5107_, 0);
v_isSharedCheck_5119_ = !lean_is_exclusive(v___x_5107_);
if (v_isSharedCheck_5119_ == 0)
{
v___x_5114_ = v___x_5107_;
v_isShared_5115_ = v_isSharedCheck_5119_;
goto v_resetjp_5113_;
}
else
{
lean_inc(v_a_5112_);
lean_dec(v___x_5107_);
v___x_5114_ = lean_box(0);
v_isShared_5115_ = v_isSharedCheck_5119_;
goto v_resetjp_5113_;
}
v_resetjp_5113_:
{
lean_object* v___x_5117_; 
if (v_isShared_5115_ == 0)
{
v___x_5117_ = v___x_5114_;
goto v_reusejp_5116_;
}
else
{
lean_object* v_reuseFailAlloc_5118_; 
v_reuseFailAlloc_5118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5118_, 0, v_a_5112_);
v___x_5117_ = v_reuseFailAlloc_5118_;
goto v_reusejp_5116_;
}
v_reusejp_5116_:
{
return v___x_5117_;
}
}
}
}
}
else
{
lean_object* v_a_5120_; lean_object* v___x_5122_; uint8_t v_isShared_5123_; uint8_t v_isSharedCheck_5127_; 
lean_dec(v_val_5090_);
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v_a_5120_ = lean_ctor_get(v___x_5091_, 0);
v_isSharedCheck_5127_ = !lean_is_exclusive(v___x_5091_);
if (v_isSharedCheck_5127_ == 0)
{
v___x_5122_ = v___x_5091_;
v_isShared_5123_ = v_isSharedCheck_5127_;
goto v_resetjp_5121_;
}
else
{
lean_inc(v_a_5120_);
lean_dec(v___x_5091_);
v___x_5122_ = lean_box(0);
v_isShared_5123_ = v_isSharedCheck_5127_;
goto v_resetjp_5121_;
}
v_resetjp_5121_:
{
lean_object* v___x_5125_; 
if (v_isShared_5123_ == 0)
{
v___x_5125_ = v___x_5122_;
goto v_reusejp_5124_;
}
else
{
lean_object* v_reuseFailAlloc_5126_; 
v_reuseFailAlloc_5126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5126_, 0, v_a_5120_);
v___x_5125_ = v_reuseFailAlloc_5126_;
goto v_reusejp_5124_;
}
v_reusejp_5124_:
{
return v___x_5125_;
}
}
}
}
else
{
lean_object* v___x_5128_; 
lean_dec(v_a_5089_);
v___x_5128_ = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_5072_, v_b_5073_, v_a_5074_, v_a_5082_);
if (lean_ptr_tag(v___x_5128_) == 0)
{
lean_object* v_a_5129_; lean_object* v___x_5131_; uint8_t v_isShared_5132_; uint8_t v_isSharedCheck_5151_; 
v_a_5129_ = lean_ctor_get(v___x_5128_, 0);
v_isSharedCheck_5151_ = !lean_is_exclusive(v___x_5128_);
if (v_isSharedCheck_5151_ == 0)
{
v___x_5131_ = v___x_5128_;
v_isShared_5132_ = v_isSharedCheck_5151_;
goto v_resetjp_5130_;
}
else
{
lean_inc(v_a_5129_);
lean_dec(v___x_5128_);
v___x_5131_ = lean_box(0);
v_isShared_5132_ = v_isSharedCheck_5151_;
goto v_resetjp_5130_;
}
v_resetjp_5130_:
{
if (lean_obj_tag(v_a_5129_) == 1)
{
lean_object* v_val_5133_; lean_object* v___x_5134_; 
lean_del_object(v___x_5131_);
v_val_5133_ = lean_ctor_get(v_a_5129_, 0);
lean_inc(v_val_5133_);
lean_dec_ref_known(v_a_5129_, 1);
v___x_5134_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_val_5133_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
if (lean_ptr_tag(v___x_5134_) == 0)
{
lean_object* v_a_5135_; lean_object* v_orderedAddInst_x3f_5136_; 
v_a_5135_ = lean_ctor_get(v___x_5134_, 0);
lean_inc(v_a_5135_);
lean_dec_ref_known(v___x_5134_, 1);
v_orderedAddInst_x3f_5136_ = lean_ctor_get(v_a_5135_, 9);
lean_inc(v_orderedAddInst_x3f_5136_);
lean_dec(v_a_5135_);
if (!lean_is_scalar(v_orderedAddInst_x3f_5136_))
{
lean_object* v___x_5138_; 
lean_dec_ref_known(v_orderedAddInst_x3f_5136_, 1);
v___x_5138_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(v_a_5072_, v_b_5073_, v_val_5133_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
lean_dec(v_val_5133_);
return v___x_5138_;
}
else
{
lean_object* v___x_5137_; 
v___x_5137_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(v_a_5072_, v_b_5073_, v_val_5133_, v_a_5074_, v_a_5075_, v_a_5076_, v_a_5077_, v_a_5078_, v_a_5079_, v_a_5080_, v_a_5081_, v_a_5082_, v_a_5083_);
lean_dec(v_val_5133_);
return v___x_5137_;
}
}
else
{
lean_object* v_a_5139_; lean_object* v___x_5141_; uint8_t v_isShared_5142_; uint8_t v_isSharedCheck_5146_; 
lean_dec(v_val_5133_);
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v_a_5139_ = lean_ctor_get(v___x_5134_, 0);
v_isSharedCheck_5146_ = !lean_is_exclusive(v___x_5134_);
if (v_isSharedCheck_5146_ == 0)
{
v___x_5141_ = v___x_5134_;
v_isShared_5142_ = v_isSharedCheck_5146_;
goto v_resetjp_5140_;
}
else
{
lean_inc(v_a_5139_);
lean_dec(v___x_5134_);
v___x_5141_ = lean_box(0);
v_isShared_5142_ = v_isSharedCheck_5146_;
goto v_resetjp_5140_;
}
v_resetjp_5140_:
{
lean_object* v___x_5144_; 
if (v_isShared_5142_ == 0)
{
v___x_5144_ = v___x_5141_;
goto v_reusejp_5143_;
}
else
{
lean_object* v_reuseFailAlloc_5145_; 
v_reuseFailAlloc_5145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5145_, 0, v_a_5139_);
v___x_5144_ = v_reuseFailAlloc_5145_;
goto v_reusejp_5143_;
}
v_reusejp_5143_:
{
return v___x_5144_;
}
}
}
}
else
{
lean_object* v___x_5147_; lean_object* v___x_5149_; 
lean_dec(v_a_5129_);
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v___x_5147_ = lean_box(0);
if (v_isShared_5132_ == 0)
{
lean_ctor_set(v___x_5131_, 0, v___x_5147_);
v___x_5149_ = v___x_5131_;
goto v_reusejp_5148_;
}
else
{
lean_object* v_reuseFailAlloc_5150_; 
v_reuseFailAlloc_5150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5150_, 0, v___x_5147_);
v___x_5149_ = v_reuseFailAlloc_5150_;
goto v_reusejp_5148_;
}
v_reusejp_5148_:
{
return v___x_5149_;
}
}
}
}
else
{
lean_object* v_a_5152_; lean_object* v___x_5154_; uint8_t v_isShared_5155_; uint8_t v_isSharedCheck_5159_; 
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v_a_5152_ = lean_ctor_get(v___x_5128_, 0);
v_isSharedCheck_5159_ = !lean_is_exclusive(v___x_5128_);
if (v_isSharedCheck_5159_ == 0)
{
v___x_5154_ = v___x_5128_;
v_isShared_5155_ = v_isSharedCheck_5159_;
goto v_resetjp_5153_;
}
else
{
lean_inc(v_a_5152_);
lean_dec(v___x_5128_);
v___x_5154_ = lean_box(0);
v_isShared_5155_ = v_isSharedCheck_5159_;
goto v_resetjp_5153_;
}
v_resetjp_5153_:
{
lean_object* v___x_5157_; 
if (v_isShared_5155_ == 0)
{
v___x_5157_ = v___x_5154_;
goto v_reusejp_5156_;
}
else
{
lean_object* v_reuseFailAlloc_5158_; 
v_reuseFailAlloc_5158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5158_, 0, v_a_5152_);
v___x_5157_ = v_reuseFailAlloc_5158_;
goto v_reusejp_5156_;
}
v_reusejp_5156_:
{
return v___x_5157_;
}
}
}
}
}
else
{
lean_object* v_a_5160_; lean_object* v___x_5162_; uint8_t v_isShared_5163_; uint8_t v_isSharedCheck_5167_; 
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v_a_5160_ = lean_ctor_get(v___x_5088_, 0);
v_isSharedCheck_5167_ = !lean_is_exclusive(v___x_5088_);
if (v_isSharedCheck_5167_ == 0)
{
v___x_5162_ = v___x_5088_;
v_isShared_5163_ = v_isSharedCheck_5167_;
goto v_resetjp_5161_;
}
else
{
lean_inc(v_a_5160_);
lean_dec(v___x_5088_);
v___x_5162_ = lean_box(0);
v_isShared_5163_ = v_isSharedCheck_5167_;
goto v_resetjp_5161_;
}
v_resetjp_5161_:
{
lean_object* v___x_5165_; 
if (v_isShared_5163_ == 0)
{
v___x_5165_ = v___x_5162_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5166_; 
v_reuseFailAlloc_5166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5166_, 0, v_a_5160_);
v___x_5165_ = v_reuseFailAlloc_5166_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
return v___x_5165_;
}
}
}
}
else
{
lean_object* v___x_5168_; lean_object* v___x_5169_; 
lean_dec_ref(v_b_5073_);
lean_dec_ref(v_a_5072_);
v___x_5168_ = lean_box(0);
v___x_5169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5169_, 0, v___x_5168_);
return v___x_5169_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq___boxed(lean_object* v_a_5170_, lean_object* v_b_5171_, lean_object* v_a_5172_, lean_object* v_a_5173_, lean_object* v_a_5174_, lean_object* v_a_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_, lean_object* v_a_5178_, lean_object* v_a_5179_, lean_object* v_a_5180_, lean_object* v_a_5181_, lean_object* v_a_5182_){
_start:
{
lean_object* v_res_5183_; 
v_res_5183_ = l_Lean_Meta_Grind_Arith_Linear_processNewEq(v_a_5170_, v_b_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_);
lean_dec(v_a_5181_);
lean_dec_ref(v_a_5180_);
lean_dec(v_a_5179_);
lean_dec_ref(v_a_5178_);
lean_dec(v_a_5177_);
lean_dec_ref(v_a_5176_);
lean_dec(v_a_5175_);
lean_dec_ref(v_a_5174_);
lean_dec(v_a_5173_);
lean_dec(v_a_5172_);
return v_res_5183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(lean_object* v_a_5184_, lean_object* v_b_5185_, lean_object* v_a_5186_, lean_object* v_a_5187_, lean_object* v_a_5188_, lean_object* v_a_5189_, lean_object* v_a_5190_, lean_object* v_a_5191_, lean_object* v_a_5192_, lean_object* v_a_5193_, lean_object* v_a_5194_, lean_object* v_a_5195_, lean_object* v_a_5196_){
_start:
{
uint8_t v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5200_; lean_object* v___x_5201_; 
v___x_5198_ = 0;
v___x_5199_ = lean_box(v___x_5198_);
lean_inc_ref(v_a_5184_);
v___x_5200_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_5200_, 0, v_a_5184_);
lean_closure_set(v___x_5200_, 1, v___x_5199_);
v___x_5201_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_5200_, v_a_5186_, v_a_5187_, v_a_5188_, v_a_5189_, v_a_5190_, v_a_5191_, v_a_5192_, v_a_5193_, v_a_5194_, v_a_5195_, v_a_5196_);
if (lean_ptr_tag(v___x_5201_) == 0)
{
lean_object* v_a_5202_; lean_object* v___x_5204_; uint8_t v_isShared_5205_; uint8_t v_isSharedCheck_5303_; 
v_a_5202_ = lean_ctor_get(v___x_5201_, 0);
v_isSharedCheck_5303_ = !lean_is_exclusive(v___x_5201_);
if (v_isSharedCheck_5303_ == 0)
{
v___x_5204_ = v___x_5201_;
v_isShared_5205_ = v_isSharedCheck_5303_;
goto v_resetjp_5203_;
}
else
{
lean_inc(v_a_5202_);
lean_dec(v___x_5201_);
v___x_5204_ = lean_box(0);
v_isShared_5205_ = v_isSharedCheck_5303_;
goto v_resetjp_5203_;
}
v_resetjp_5203_:
{
if (lean_obj_tag(v_a_5202_) == 1)
{
lean_object* v_val_5206_; lean_object* v___x_5207_; lean_object* v___x_5208_; lean_object* v___x_5209_; 
lean_del_object(v___x_5204_);
v_val_5206_ = lean_ctor_get(v_a_5202_, 0);
lean_inc(v_val_5206_);
lean_dec_ref_known(v_a_5202_, 1);
v___x_5207_ = lean_box(v___x_5198_);
lean_inc_ref(v_b_5185_);
v___x_5208_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_5208_, 0, v_b_5185_);
lean_closure_set(v___x_5208_, 1, v___x_5207_);
v___x_5209_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_5208_, v_a_5186_, v_a_5187_, v_a_5188_, v_a_5189_, v_a_5190_, v_a_5191_, v_a_5192_, v_a_5193_, v_a_5194_, v_a_5195_, v_a_5196_);
if (lean_ptr_tag(v___x_5209_) == 0)
{
lean_object* v_a_5210_; lean_object* v___x_5212_; uint8_t v_isShared_5213_; uint8_t v_isSharedCheck_5290_; 
v_a_5210_ = lean_ctor_get(v___x_5209_, 0);
v_isSharedCheck_5290_ = !lean_is_exclusive(v___x_5209_);
if (v_isSharedCheck_5290_ == 0)
{
v___x_5212_ = v___x_5209_;
v_isShared_5213_ = v_isSharedCheck_5290_;
goto v_resetjp_5211_;
}
else
{
lean_inc(v_a_5210_);
lean_dec(v___x_5209_);
v___x_5212_ = lean_box(0);
v_isShared_5213_ = v_isSharedCheck_5290_;
goto v_resetjp_5211_;
}
v_resetjp_5211_:
{
if (lean_obj_tag(v_a_5210_) == 1)
{
lean_object* v_val_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; lean_object* v___x_5218_; lean_object* v___x_5219_; 
lean_del_object(v___x_5212_);
v_val_5214_ = lean_ctor_get(v_a_5210_, 0);
lean_inc_n(v_val_5214_, 2);
lean_dec_ref_known(v_a_5210_, 1);
lean_inc(v_val_5206_);
v___x_5215_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_5215_, 0, v_val_5206_);
lean_ctor_set(v___x_5215_, 1, v_val_5214_);
v___x_5216_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_5215_);
lean_inc_ref(v_b_5185_);
lean_inc_ref(v_a_5184_);
v___x_5217_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5217_, 0, v_a_5184_);
lean_ctor_set(v___x_5217_, 1, v_b_5185_);
lean_ctor_set(v___x_5217_, 2, v_val_5206_);
lean_ctor_set(v___x_5217_, 3, v_val_5214_);
v___x_5218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5218_, 0, v___x_5216_);
lean_ctor_set(v___x_5218_, 1, v___x_5217_);
v___x_5219_ = l_Lean_Meta_Grind_Arith_Linear_RingDiseqCnstr_cleanupDenominators(v___x_5218_, v_a_5186_, v_a_5187_, v_a_5188_, v_a_5189_, v_a_5190_, v_a_5191_, v_a_5192_, v_a_5193_, v_a_5194_, v_a_5195_, v_a_5196_);
if (lean_ptr_tag(v___x_5219_) == 0)
{
lean_object* v_a_5220_; lean_object* v_p_5221_; lean_object* v___x_5222_; 
v_a_5220_ = lean_ctor_get(v___x_5219_, 0);
lean_inc(v_a_5220_);
lean_dec_ref_known(v___x_5219_, 1);
v_p_5221_ = lean_ctor_get(v_a_5220_, 0);
v___x_5222_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_5184_, v_a_5187_);
lean_dec_ref(v_a_5184_);
if (lean_ptr_tag(v___x_5222_) == 0)
{
lean_object* v_a_5223_; lean_object* v___x_5224_; 
v_a_5223_ = lean_ctor_get(v___x_5222_, 0);
lean_inc(v_a_5223_);
lean_dec_ref_known(v___x_5222_, 1);
v___x_5224_ = l_Lean_Meta_Grind_getGeneration___redArg(v_b_5185_, v_a_5187_);
lean_dec_ref(v_b_5185_);
if (lean_ptr_tag(v___x_5224_) == 0)
{
lean_object* v_a_5225_; lean_object* v___y_5227_; uint8_t v___x_5261_; 
v_a_5225_ = lean_ctor_get(v___x_5224_, 0);
lean_inc(v_a_5225_);
lean_dec_ref_known(v___x_5224_, 1);
v___x_5261_ = lean_nat_dec_le(v_a_5223_, v_a_5225_);
if (v___x_5261_ == 0)
{
lean_dec(v_a_5225_);
v___y_5227_ = v_a_5223_;
goto v___jp_5226_;
}
else
{
lean_dec(v_a_5223_);
v___y_5227_ = v_a_5225_;
goto v___jp_5226_;
}
v___jp_5226_:
{
lean_object* v___x_5228_; 
lean_inc_ref(v_p_5221_);
v___x_5228_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_5221_, v___y_5227_, v_a_5186_, v_a_5187_, v_a_5188_, v_a_5189_, v_a_5190_, v_a_5191_, v_a_5192_, v_a_5193_, v_a_5194_, v_a_5195_, v_a_5196_);
if (lean_ptr_tag(v___x_5228_) == 0)
{
lean_object* v_a_5229_; lean_object* v___x_5230_; 
v_a_5229_ = lean_ctor_get(v___x_5228_, 0);
lean_inc(v_a_5229_);
lean_dec_ref_known(v___x_5228_, 1);
v___x_5230_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_5229_, v___x_5198_, v_a_5186_, v_a_5187_, v_a_5188_, v_a_5189_, v_a_5190_, v_a_5191_, v_a_5192_, v_a_5193_, v_a_5194_, v_a_5195_, v_a_5196_);
if (lean_ptr_tag(v___x_5230_) == 0)
{
lean_object* v_a_5231_; lean_object* v___x_5233_; uint8_t v_isShared_5234_; uint8_t v_isSharedCheck_5244_; 
v_a_5231_ = lean_ctor_get(v___x_5230_, 0);
v_isSharedCheck_5244_ = !lean_is_exclusive(v___x_5230_);
if (v_isSharedCheck_5244_ == 0)
{
v___x_5233_ = v___x_5230_;
v_isShared_5234_ = v_isSharedCheck_5244_;
goto v_resetjp_5232_;
}
else
{
lean_inc(v_a_5231_);
lean_dec(v___x_5230_);
v___x_5233_ = lean_box(0);
v_isShared_5234_ = v_isSharedCheck_5244_;
goto v_resetjp_5232_;
}
v_resetjp_5232_:
{
if (lean_obj_tag(v_a_5231_) == 1)
{
lean_object* v_val_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; 
lean_del_object(v___x_5233_);
v_val_5235_ = lean_ctor_get(v_a_5231_, 0);
lean_inc_n(v_val_5235_, 2);
lean_dec_ref_known(v_a_5231_, 1);
v___x_5236_ = l_Lean_Grind_Linarith_Expr_norm(v_val_5235_);
v___x_5237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5237_, 0, v_a_5220_);
lean_ctor_set(v___x_5237_, 1, v_val_5235_);
v___x_5238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5238_, 0, v___x_5236_);
lean_ctor_set(v___x_5238_, 1, v___x_5237_);
v___x_5239_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_5238_, v_a_5186_, v_a_5187_, v_a_5188_, v_a_5189_, v_a_5190_, v_a_5191_, v_a_5192_, v_a_5193_, v_a_5194_, v_a_5195_, v_a_5196_);
return v___x_5239_;
}
else
{
lean_object* v___x_5240_; lean_object* v___x_5242_; 
lean_dec(v_a_5231_);
lean_dec(v_a_5220_);
v___x_5240_ = lean_box(0);
if (v_isShared_5234_ == 0)
{
lean_ctor_set(v___x_5233_, 0, v___x_5240_);
v___x_5242_ = v___x_5233_;
goto v_reusejp_5241_;
}
else
{
lean_object* v_reuseFailAlloc_5243_; 
v_reuseFailAlloc_5243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5243_, 0, v___x_5240_);
v___x_5242_ = v_reuseFailAlloc_5243_;
goto v_reusejp_5241_;
}
v_reusejp_5241_:
{
return v___x_5242_;
}
}
}
}
else
{
lean_object* v_a_5245_; lean_object* v___x_5247_; uint8_t v_isShared_5248_; uint8_t v_isSharedCheck_5252_; 
lean_dec(v_a_5220_);
v_a_5245_ = lean_ctor_get(v___x_5230_, 0);
v_isSharedCheck_5252_ = !lean_is_exclusive(v___x_5230_);
if (v_isSharedCheck_5252_ == 0)
{
v___x_5247_ = v___x_5230_;
v_isShared_5248_ = v_isSharedCheck_5252_;
goto v_resetjp_5246_;
}
else
{
lean_inc(v_a_5245_);
lean_dec(v___x_5230_);
v___x_5247_ = lean_box(0);
v_isShared_5248_ = v_isSharedCheck_5252_;
goto v_resetjp_5246_;
}
v_resetjp_5246_:
{
lean_object* v___x_5250_; 
if (v_isShared_5248_ == 0)
{
v___x_5250_ = v___x_5247_;
goto v_reusejp_5249_;
}
else
{
lean_object* v_reuseFailAlloc_5251_; 
v_reuseFailAlloc_5251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5251_, 0, v_a_5245_);
v___x_5250_ = v_reuseFailAlloc_5251_;
goto v_reusejp_5249_;
}
v_reusejp_5249_:
{
return v___x_5250_;
}
}
}
}
else
{
lean_object* v_a_5253_; lean_object* v___x_5255_; uint8_t v_isShared_5256_; uint8_t v_isSharedCheck_5260_; 
lean_dec(v_a_5220_);
v_a_5253_ = lean_ctor_get(v___x_5228_, 0);
v_isSharedCheck_5260_ = !lean_is_exclusive(v___x_5228_);
if (v_isSharedCheck_5260_ == 0)
{
v___x_5255_ = v___x_5228_;
v_isShared_5256_ = v_isSharedCheck_5260_;
goto v_resetjp_5254_;
}
else
{
lean_inc(v_a_5253_);
lean_dec(v___x_5228_);
v___x_5255_ = lean_box(0);
v_isShared_5256_ = v_isSharedCheck_5260_;
goto v_resetjp_5254_;
}
v_resetjp_5254_:
{
lean_object* v___x_5258_; 
if (v_isShared_5256_ == 0)
{
v___x_5258_ = v___x_5255_;
goto v_reusejp_5257_;
}
else
{
lean_object* v_reuseFailAlloc_5259_; 
v_reuseFailAlloc_5259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5259_, 0, v_a_5253_);
v___x_5258_ = v_reuseFailAlloc_5259_;
goto v_reusejp_5257_;
}
v_reusejp_5257_:
{
return v___x_5258_;
}
}
}
}
}
else
{
lean_object* v_a_5262_; lean_object* v___x_5264_; uint8_t v_isShared_5265_; uint8_t v_isSharedCheck_5269_; 
lean_dec(v_a_5223_);
lean_dec(v_a_5220_);
v_a_5262_ = lean_ctor_get(v___x_5224_, 0);
v_isSharedCheck_5269_ = !lean_is_exclusive(v___x_5224_);
if (v_isSharedCheck_5269_ == 0)
{
v___x_5264_ = v___x_5224_;
v_isShared_5265_ = v_isSharedCheck_5269_;
goto v_resetjp_5263_;
}
else
{
lean_inc(v_a_5262_);
lean_dec(v___x_5224_);
v___x_5264_ = lean_box(0);
v_isShared_5265_ = v_isSharedCheck_5269_;
goto v_resetjp_5263_;
}
v_resetjp_5263_:
{
lean_object* v___x_5267_; 
if (v_isShared_5265_ == 0)
{
v___x_5267_ = v___x_5264_;
goto v_reusejp_5266_;
}
else
{
lean_object* v_reuseFailAlloc_5268_; 
v_reuseFailAlloc_5268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5268_, 0, v_a_5262_);
v___x_5267_ = v_reuseFailAlloc_5268_;
goto v_reusejp_5266_;
}
v_reusejp_5266_:
{
return v___x_5267_;
}
}
}
}
else
{
lean_object* v_a_5270_; lean_object* v___x_5272_; uint8_t v_isShared_5273_; uint8_t v_isSharedCheck_5277_; 
lean_dec(v_a_5220_);
lean_dec_ref(v_b_5185_);
v_a_5270_ = lean_ctor_get(v___x_5222_, 0);
v_isSharedCheck_5277_ = !lean_is_exclusive(v___x_5222_);
if (v_isSharedCheck_5277_ == 0)
{
v___x_5272_ = v___x_5222_;
v_isShared_5273_ = v_isSharedCheck_5277_;
goto v_resetjp_5271_;
}
else
{
lean_inc(v_a_5270_);
lean_dec(v___x_5222_);
v___x_5272_ = lean_box(0);
v_isShared_5273_ = v_isSharedCheck_5277_;
goto v_resetjp_5271_;
}
v_resetjp_5271_:
{
lean_object* v___x_5275_; 
if (v_isShared_5273_ == 0)
{
v___x_5275_ = v___x_5272_;
goto v_reusejp_5274_;
}
else
{
lean_object* v_reuseFailAlloc_5276_; 
v_reuseFailAlloc_5276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5276_, 0, v_a_5270_);
v___x_5275_ = v_reuseFailAlloc_5276_;
goto v_reusejp_5274_;
}
v_reusejp_5274_:
{
return v___x_5275_;
}
}
}
}
else
{
lean_object* v_a_5278_; lean_object* v___x_5280_; uint8_t v_isShared_5281_; uint8_t v_isSharedCheck_5285_; 
lean_dec_ref(v_b_5185_);
lean_dec_ref(v_a_5184_);
v_a_5278_ = lean_ctor_get(v___x_5219_, 0);
v_isSharedCheck_5285_ = !lean_is_exclusive(v___x_5219_);
if (v_isSharedCheck_5285_ == 0)
{
v___x_5280_ = v___x_5219_;
v_isShared_5281_ = v_isSharedCheck_5285_;
goto v_resetjp_5279_;
}
else
{
lean_inc(v_a_5278_);
lean_dec(v___x_5219_);
v___x_5280_ = lean_box(0);
v_isShared_5281_ = v_isSharedCheck_5285_;
goto v_resetjp_5279_;
}
v_resetjp_5279_:
{
lean_object* v___x_5283_; 
if (v_isShared_5281_ == 0)
{
v___x_5283_ = v___x_5280_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5284_; 
v_reuseFailAlloc_5284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5284_, 0, v_a_5278_);
v___x_5283_ = v_reuseFailAlloc_5284_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
return v___x_5283_;
}
}
}
}
else
{
lean_object* v___x_5286_; lean_object* v___x_5288_; 
lean_dec(v_a_5210_);
lean_dec(v_val_5206_);
lean_dec_ref(v_b_5185_);
lean_dec_ref(v_a_5184_);
v___x_5286_ = lean_box(0);
if (v_isShared_5213_ == 0)
{
lean_ctor_set(v___x_5212_, 0, v___x_5286_);
v___x_5288_ = v___x_5212_;
goto v_reusejp_5287_;
}
else
{
lean_object* v_reuseFailAlloc_5289_; 
v_reuseFailAlloc_5289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5289_, 0, v___x_5286_);
v___x_5288_ = v_reuseFailAlloc_5289_;
goto v_reusejp_5287_;
}
v_reusejp_5287_:
{
return v___x_5288_;
}
}
}
}
else
{
lean_object* v_a_5291_; lean_object* v___x_5293_; uint8_t v_isShared_5294_; uint8_t v_isSharedCheck_5298_; 
lean_dec(v_val_5206_);
lean_dec_ref(v_b_5185_);
lean_dec_ref(v_a_5184_);
v_a_5291_ = lean_ctor_get(v___x_5209_, 0);
v_isSharedCheck_5298_ = !lean_is_exclusive(v___x_5209_);
if (v_isSharedCheck_5298_ == 0)
{
v___x_5293_ = v___x_5209_;
v_isShared_5294_ = v_isSharedCheck_5298_;
goto v_resetjp_5292_;
}
else
{
lean_inc(v_a_5291_);
lean_dec(v___x_5209_);
v___x_5293_ = lean_box(0);
v_isShared_5294_ = v_isSharedCheck_5298_;
goto v_resetjp_5292_;
}
v_resetjp_5292_:
{
lean_object* v___x_5296_; 
if (v_isShared_5294_ == 0)
{
v___x_5296_ = v___x_5293_;
goto v_reusejp_5295_;
}
else
{
lean_object* v_reuseFailAlloc_5297_; 
v_reuseFailAlloc_5297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5297_, 0, v_a_5291_);
v___x_5296_ = v_reuseFailAlloc_5297_;
goto v_reusejp_5295_;
}
v_reusejp_5295_:
{
return v___x_5296_;
}
}
}
}
else
{
lean_object* v___x_5299_; lean_object* v___x_5301_; 
lean_dec(v_a_5202_);
lean_dec_ref(v_b_5185_);
lean_dec_ref(v_a_5184_);
v___x_5299_ = lean_box(0);
if (v_isShared_5205_ == 0)
{
lean_ctor_set(v___x_5204_, 0, v___x_5299_);
v___x_5301_ = v___x_5204_;
goto v_reusejp_5300_;
}
else
{
lean_object* v_reuseFailAlloc_5302_; 
v_reuseFailAlloc_5302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5302_, 0, v___x_5299_);
v___x_5301_ = v_reuseFailAlloc_5302_;
goto v_reusejp_5300_;
}
v_reusejp_5300_:
{
return v___x_5301_;
}
}
}
}
else
{
lean_object* v_a_5304_; lean_object* v___x_5306_; uint8_t v_isShared_5307_; uint8_t v_isSharedCheck_5311_; 
lean_dec_ref(v_b_5185_);
lean_dec_ref(v_a_5184_);
v_a_5304_ = lean_ctor_get(v___x_5201_, 0);
v_isSharedCheck_5311_ = !lean_is_exclusive(v___x_5201_);
if (v_isSharedCheck_5311_ == 0)
{
v___x_5306_ = v___x_5201_;
v_isShared_5307_ = v_isSharedCheck_5311_;
goto v_resetjp_5305_;
}
else
{
lean_inc(v_a_5304_);
lean_dec(v___x_5201_);
v___x_5306_ = lean_box(0);
v_isShared_5307_ = v_isSharedCheck_5311_;
goto v_resetjp_5305_;
}
v_resetjp_5305_:
{
lean_object* v___x_5309_; 
if (v_isShared_5307_ == 0)
{
v___x_5309_ = v___x_5306_;
goto v_reusejp_5308_;
}
else
{
lean_object* v_reuseFailAlloc_5310_; 
v_reuseFailAlloc_5310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5310_, 0, v_a_5304_);
v___x_5309_ = v_reuseFailAlloc_5310_;
goto v_reusejp_5308_;
}
v_reusejp_5308_:
{
return v___x_5309_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq___boxed(lean_object* v_a_5312_, lean_object* v_b_5313_, lean_object* v_a_5314_, lean_object* v_a_5315_, lean_object* v_a_5316_, lean_object* v_a_5317_, lean_object* v_a_5318_, lean_object* v_a_5319_, lean_object* v_a_5320_, lean_object* v_a_5321_, lean_object* v_a_5322_, lean_object* v_a_5323_, lean_object* v_a_5324_, lean_object* v_a_5325_){
_start:
{
lean_object* v_res_5326_; 
v_res_5326_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(v_a_5312_, v_b_5313_, v_a_5314_, v_a_5315_, v_a_5316_, v_a_5317_, v_a_5318_, v_a_5319_, v_a_5320_, v_a_5321_, v_a_5322_, v_a_5323_, v_a_5324_);
lean_dec(v_a_5324_);
lean_dec_ref(v_a_5323_);
lean_dec(v_a_5322_);
lean_dec_ref(v_a_5321_);
lean_dec(v_a_5320_);
lean_dec_ref(v_a_5319_);
lean_dec(v_a_5318_);
lean_dec_ref(v_a_5317_);
lean_dec(v_a_5316_);
lean_dec(v_a_5315_);
lean_dec(v_a_5314_);
return v_res_5326_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(lean_object* v_a_5327_, lean_object* v_b_5328_, lean_object* v_a_5329_, lean_object* v_a_5330_, lean_object* v_a_5331_, lean_object* v_a_5332_, lean_object* v_a_5333_, lean_object* v_a_5334_, lean_object* v_a_5335_, lean_object* v_a_5336_, lean_object* v_a_5337_, lean_object* v_a_5338_, lean_object* v_a_5339_){
_start:
{
uint8_t v___x_5341_; lean_object* v___x_5342_; 
v___x_5341_ = 0;
lean_inc_ref(v_a_5327_);
v___x_5342_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_5327_, v___x_5341_, v_a_5329_, v_a_5330_, v_a_5331_, v_a_5332_, v_a_5333_, v_a_5334_, v_a_5335_, v_a_5336_, v_a_5337_, v_a_5338_, v_a_5339_);
if (lean_ptr_tag(v___x_5342_) == 0)
{
lean_object* v_a_5343_; lean_object* v___x_5345_; uint8_t v_isShared_5346_; uint8_t v_isSharedCheck_5376_; 
v_a_5343_ = lean_ctor_get(v___x_5342_, 0);
v_isSharedCheck_5376_ = !lean_is_exclusive(v___x_5342_);
if (v_isSharedCheck_5376_ == 0)
{
v___x_5345_ = v___x_5342_;
v_isShared_5346_ = v_isSharedCheck_5376_;
goto v_resetjp_5344_;
}
else
{
lean_inc(v_a_5343_);
lean_dec(v___x_5342_);
v___x_5345_ = lean_box(0);
v_isShared_5346_ = v_isSharedCheck_5376_;
goto v_resetjp_5344_;
}
v_resetjp_5344_:
{
if (lean_obj_tag(v_a_5343_) == 1)
{
lean_object* v_val_5347_; lean_object* v___x_5348_; 
lean_del_object(v___x_5345_);
v_val_5347_ = lean_ctor_get(v_a_5343_, 0);
lean_inc(v_val_5347_);
lean_dec_ref_known(v_a_5343_, 1);
lean_inc_ref(v_b_5328_);
v___x_5348_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_5328_, v___x_5341_, v_a_5329_, v_a_5330_, v_a_5331_, v_a_5332_, v_a_5333_, v_a_5334_, v_a_5335_, v_a_5336_, v_a_5337_, v_a_5338_, v_a_5339_);
if (lean_ptr_tag(v___x_5348_) == 0)
{
lean_object* v_a_5349_; lean_object* v___x_5351_; uint8_t v_isShared_5352_; uint8_t v_isSharedCheck_5363_; 
v_a_5349_ = lean_ctor_get(v___x_5348_, 0);
v_isSharedCheck_5363_ = !lean_is_exclusive(v___x_5348_);
if (v_isSharedCheck_5363_ == 0)
{
v___x_5351_ = v___x_5348_;
v_isShared_5352_ = v_isSharedCheck_5363_;
goto v_resetjp_5350_;
}
else
{
lean_inc(v_a_5349_);
lean_dec(v___x_5348_);
v___x_5351_ = lean_box(0);
v_isShared_5352_ = v_isSharedCheck_5363_;
goto v_resetjp_5350_;
}
v_resetjp_5350_:
{
if (lean_obj_tag(v_a_5349_) == 1)
{
lean_object* v_val_5353_; lean_object* v___x_5354_; lean_object* v___x_5355_; lean_object* v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; 
lean_del_object(v___x_5351_);
v_val_5353_ = lean_ctor_get(v_a_5349_, 0);
lean_inc_n(v_val_5353_, 2);
lean_dec_ref_known(v_a_5349_, 1);
lean_inc(v_val_5347_);
v___x_5354_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_5354_, 0, v_val_5347_);
lean_ctor_set(v___x_5354_, 1, v_val_5353_);
v___x_5355_ = l_Lean_Grind_Linarith_Expr_norm(v___x_5354_);
v___x_5356_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5356_, 0, v_a_5327_);
lean_ctor_set(v___x_5356_, 1, v_b_5328_);
lean_ctor_set(v___x_5356_, 2, v_val_5347_);
lean_ctor_set(v___x_5356_, 3, v_val_5353_);
v___x_5357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5357_, 0, v___x_5355_);
lean_ctor_set(v___x_5357_, 1, v___x_5356_);
v___x_5358_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_5357_, v_a_5329_, v_a_5330_, v_a_5331_, v_a_5332_, v_a_5333_, v_a_5334_, v_a_5335_, v_a_5336_, v_a_5337_, v_a_5338_, v_a_5339_);
return v___x_5358_;
}
else
{
lean_object* v___x_5359_; lean_object* v___x_5361_; 
lean_dec(v_a_5349_);
lean_dec(v_val_5347_);
lean_dec_ref(v_b_5328_);
lean_dec_ref(v_a_5327_);
v___x_5359_ = lean_box(0);
if (v_isShared_5352_ == 0)
{
lean_ctor_set(v___x_5351_, 0, v___x_5359_);
v___x_5361_ = v___x_5351_;
goto v_reusejp_5360_;
}
else
{
lean_object* v_reuseFailAlloc_5362_; 
v_reuseFailAlloc_5362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5362_, 0, v___x_5359_);
v___x_5361_ = v_reuseFailAlloc_5362_;
goto v_reusejp_5360_;
}
v_reusejp_5360_:
{
return v___x_5361_;
}
}
}
}
else
{
lean_object* v_a_5364_; lean_object* v___x_5366_; uint8_t v_isShared_5367_; uint8_t v_isSharedCheck_5371_; 
lean_dec(v_val_5347_);
lean_dec_ref(v_b_5328_);
lean_dec_ref(v_a_5327_);
v_a_5364_ = lean_ctor_get(v___x_5348_, 0);
v_isSharedCheck_5371_ = !lean_is_exclusive(v___x_5348_);
if (v_isSharedCheck_5371_ == 0)
{
v___x_5366_ = v___x_5348_;
v_isShared_5367_ = v_isSharedCheck_5371_;
goto v_resetjp_5365_;
}
else
{
lean_inc(v_a_5364_);
lean_dec(v___x_5348_);
v___x_5366_ = lean_box(0);
v_isShared_5367_ = v_isSharedCheck_5371_;
goto v_resetjp_5365_;
}
v_resetjp_5365_:
{
lean_object* v___x_5369_; 
if (v_isShared_5367_ == 0)
{
v___x_5369_ = v___x_5366_;
goto v_reusejp_5368_;
}
else
{
lean_object* v_reuseFailAlloc_5370_; 
v_reuseFailAlloc_5370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5370_, 0, v_a_5364_);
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
lean_object* v___x_5372_; lean_object* v___x_5374_; 
lean_dec(v_a_5343_);
lean_dec_ref(v_b_5328_);
lean_dec_ref(v_a_5327_);
v___x_5372_ = lean_box(0);
if (v_isShared_5346_ == 0)
{
lean_ctor_set(v___x_5345_, 0, v___x_5372_);
v___x_5374_ = v___x_5345_;
goto v_reusejp_5373_;
}
else
{
lean_object* v_reuseFailAlloc_5375_; 
v_reuseFailAlloc_5375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5375_, 0, v___x_5372_);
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
lean_dec_ref(v_b_5328_);
lean_dec_ref(v_a_5327_);
v_a_5377_ = lean_ctor_get(v___x_5342_, 0);
v_isSharedCheck_5384_ = !lean_is_exclusive(v___x_5342_);
if (v_isSharedCheck_5384_ == 0)
{
v___x_5379_ = v___x_5342_;
v_isShared_5380_ = v_isSharedCheck_5384_;
goto v_resetjp_5378_;
}
else
{
lean_inc(v_a_5377_);
lean_dec(v___x_5342_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq___boxed(lean_object* v_a_5385_, lean_object* v_b_5386_, lean_object* v_a_5387_, lean_object* v_a_5388_, lean_object* v_a_5389_, lean_object* v_a_5390_, lean_object* v_a_5391_, lean_object* v_a_5392_, lean_object* v_a_5393_, lean_object* v_a_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_, lean_object* v_a_5397_, lean_object* v_a_5398_){
_start:
{
lean_object* v_res_5399_; 
v_res_5399_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(v_a_5385_, v_b_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_);
lean_dec(v_a_5397_);
lean_dec_ref(v_a_5396_);
lean_dec(v_a_5395_);
lean_dec_ref(v_a_5394_);
lean_dec(v_a_5393_);
lean_dec_ref(v_a_5392_);
lean_dec(v_a_5391_);
lean_dec_ref(v_a_5390_);
lean_dec(v_a_5389_);
lean_dec(v_a_5388_);
lean_dec(v_a_5387_);
return v_res_5399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(lean_object* v_a_5400_, lean_object* v_b_5401_, lean_object* v_a_5402_, lean_object* v_a_5403_, lean_object* v_a_5404_, lean_object* v_a_5405_, lean_object* v_a_5406_, lean_object* v_a_5407_, lean_object* v_a_5408_, lean_object* v_a_5409_, lean_object* v_a_5410_, lean_object* v_a_5411_, lean_object* v_a_5412_){
_start:
{
lean_object* v___x_5414_; 
v___x_5414_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_5402_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
if (lean_ptr_tag(v___x_5414_) == 0)
{
lean_object* v_a_5415_; lean_object* v_addRightCancelInst_x3f_5416_; 
v_a_5415_ = lean_ctor_get(v___x_5414_, 0);
lean_inc(v_a_5415_);
lean_dec_ref_known(v___x_5414_, 1);
v_addRightCancelInst_x3f_5416_ = lean_ctor_get(v_a_5415_, 11);
if (!lean_is_scalar(v_addRightCancelInst_x3f_5416_))
{
lean_object* v_id_5418_; lean_object* v_structId_5419_; lean_object* v___x_5420_; 
v_id_5418_ = lean_ctor_get(v_a_5415_, 0);
lean_inc(v_id_5418_);
v_structId_5419_ = lean_ctor_get(v_a_5415_, 1);
lean_inc(v_structId_5419_);
lean_dec(v_a_5415_);
lean_inc_ref(v_a_5400_);
v___x_5420_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_5400_, v_a_5402_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
if (lean_ptr_tag(v___x_5420_) == 0)
{
lean_object* v_a_5421_; lean_object* v_fst_5422_; lean_object* v___x_5424_; uint8_t v_isShared_5425_; uint8_t v_isSharedCheck_5490_; 
v_a_5421_ = lean_ctor_get(v___x_5420_, 0);
lean_inc(v_a_5421_);
lean_dec_ref_known(v___x_5420_, 1);
v_fst_5422_ = lean_ctor_get(v_a_5421_, 0);
v_isSharedCheck_5490_ = !lean_is_exclusive(v_a_5421_);
if (v_isSharedCheck_5490_ == 0)
{
lean_object* v_unused_5491_; 
v_unused_5491_ = lean_ctor_get(v_a_5421_, 1);
lean_dec(v_unused_5491_);
v___x_5424_ = v_a_5421_;
v_isShared_5425_ = v_isSharedCheck_5490_;
goto v_resetjp_5423_;
}
else
{
lean_inc(v_fst_5422_);
lean_dec(v_a_5421_);
v___x_5424_ = lean_box(0);
v_isShared_5425_ = v_isSharedCheck_5490_;
goto v_resetjp_5423_;
}
v_resetjp_5423_:
{
lean_object* v___x_5426_; 
lean_inc_ref(v_b_5401_);
v___x_5426_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_5401_, v_a_5402_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
if (lean_ptr_tag(v___x_5426_) == 0)
{
lean_object* v_a_5427_; lean_object* v_fst_5428_; lean_object* v___x_5430_; uint8_t v_isShared_5431_; uint8_t v_isSharedCheck_5480_; 
v_a_5427_ = lean_ctor_get(v___x_5426_, 0);
lean_inc(v_a_5427_);
lean_dec_ref_known(v___x_5426_, 1);
v_fst_5428_ = lean_ctor_get(v_a_5427_, 0);
v_isSharedCheck_5480_ = !lean_is_exclusive(v_a_5427_);
if (v_isSharedCheck_5480_ == 0)
{
lean_object* v_unused_5481_; 
v_unused_5481_ = lean_ctor_get(v_a_5427_, 1);
lean_dec(v_unused_5481_);
v___x_5430_ = v_a_5427_;
v_isShared_5431_ = v_isSharedCheck_5480_;
goto v_resetjp_5429_;
}
else
{
lean_inc(v_fst_5428_);
lean_dec(v_a_5427_);
v___x_5430_ = lean_box(0);
v_isShared_5431_ = v_isSharedCheck_5480_;
goto v_resetjp_5429_;
}
v_resetjp_5429_:
{
uint8_t v___x_5432_; lean_object* v___x_5433_; 
v___x_5432_ = 0;
v___x_5433_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_5422_, v___x_5432_, v_structId_5419_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
if (lean_ptr_tag(v___x_5433_) == 0)
{
lean_object* v_a_5434_; lean_object* v___x_5436_; uint8_t v_isShared_5437_; uint8_t v_isSharedCheck_5471_; 
v_a_5434_ = lean_ctor_get(v___x_5433_, 0);
v_isSharedCheck_5471_ = !lean_is_exclusive(v___x_5433_);
if (v_isSharedCheck_5471_ == 0)
{
v___x_5436_ = v___x_5433_;
v_isShared_5437_ = v_isSharedCheck_5471_;
goto v_resetjp_5435_;
}
else
{
lean_inc(v_a_5434_);
lean_dec(v___x_5433_);
v___x_5436_ = lean_box(0);
v_isShared_5437_ = v_isSharedCheck_5471_;
goto v_resetjp_5435_;
}
v_resetjp_5435_:
{
if (lean_obj_tag(v_a_5434_) == 1)
{
lean_object* v_val_5438_; lean_object* v___x_5439_; 
lean_del_object(v___x_5436_);
v_val_5438_ = lean_ctor_get(v_a_5434_, 0);
lean_inc(v_val_5438_);
lean_dec_ref_known(v_a_5434_, 1);
v___x_5439_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_5428_, v___x_5432_, v_structId_5419_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
if (lean_ptr_tag(v___x_5439_) == 0)
{
lean_object* v_a_5440_; lean_object* v___x_5442_; uint8_t v_isShared_5443_; uint8_t v_isSharedCheck_5458_; 
v_a_5440_ = lean_ctor_get(v___x_5439_, 0);
v_isSharedCheck_5458_ = !lean_is_exclusive(v___x_5439_);
if (v_isSharedCheck_5458_ == 0)
{
v___x_5442_ = v___x_5439_;
v_isShared_5443_ = v_isSharedCheck_5458_;
goto v_resetjp_5441_;
}
else
{
lean_inc(v_a_5440_);
lean_dec(v___x_5439_);
v___x_5442_ = lean_box(0);
v_isShared_5443_ = v_isSharedCheck_5458_;
goto v_resetjp_5441_;
}
v_resetjp_5441_:
{
if (lean_obj_tag(v_a_5440_) == 1)
{
lean_object* v_val_5444_; lean_object* v___x_5446_; 
lean_del_object(v___x_5442_);
v_val_5444_ = lean_ctor_get(v_a_5440_, 0);
lean_inc_n(v_val_5444_, 2);
lean_dec_ref_known(v_a_5440_, 1);
lean_inc(v_val_5438_);
if (v_isShared_5431_ == 0)
{
lean_ctor_set_tag(v___x_5430_, 3);
lean_ctor_set(v___x_5430_, 1, v_val_5444_);
lean_ctor_set(v___x_5430_, 0, v_val_5438_);
v___x_5446_ = v___x_5430_;
goto v_reusejp_5445_;
}
else
{
lean_object* v_reuseFailAlloc_5453_; 
v_reuseFailAlloc_5453_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5453_, 0, v_val_5438_);
lean_ctor_set(v_reuseFailAlloc_5453_, 1, v_val_5444_);
v___x_5446_ = v_reuseFailAlloc_5453_;
goto v_reusejp_5445_;
}
v_reusejp_5445_:
{
lean_object* v___x_5447_; lean_object* v___x_5448_; lean_object* v___x_5450_; 
v___x_5447_ = l_Lean_Grind_Linarith_Expr_norm(v___x_5446_);
v___x_5448_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_5448_, 0, v_a_5400_);
lean_ctor_set(v___x_5448_, 1, v_b_5401_);
lean_ctor_set(v___x_5448_, 2, v_id_5418_);
lean_ctor_set(v___x_5448_, 3, v_val_5438_);
lean_ctor_set(v___x_5448_, 4, v_val_5444_);
if (v_isShared_5425_ == 0)
{
lean_ctor_set(v___x_5424_, 1, v___x_5448_);
lean_ctor_set(v___x_5424_, 0, v___x_5447_);
v___x_5450_ = v___x_5424_;
goto v_reusejp_5449_;
}
else
{
lean_object* v_reuseFailAlloc_5452_; 
v_reuseFailAlloc_5452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5452_, 0, v___x_5447_);
lean_ctor_set(v_reuseFailAlloc_5452_, 1, v___x_5448_);
v___x_5450_ = v_reuseFailAlloc_5452_;
goto v_reusejp_5449_;
}
v_reusejp_5449_:
{
lean_object* v___x_5451_; 
v___x_5451_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_5450_, v_structId_5419_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
lean_dec(v_structId_5419_);
return v___x_5451_;
}
}
}
else
{
lean_object* v___x_5454_; lean_object* v___x_5456_; 
lean_dec(v_a_5440_);
lean_dec(v_val_5438_);
lean_del_object(v___x_5430_);
lean_del_object(v___x_5424_);
lean_dec(v_structId_5419_);
lean_dec(v_id_5418_);
lean_dec_ref(v_b_5401_);
lean_dec_ref(v_a_5400_);
v___x_5454_ = lean_box(0);
if (v_isShared_5443_ == 0)
{
lean_ctor_set(v___x_5442_, 0, v___x_5454_);
v___x_5456_ = v___x_5442_;
goto v_reusejp_5455_;
}
else
{
lean_object* v_reuseFailAlloc_5457_; 
v_reuseFailAlloc_5457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5457_, 0, v___x_5454_);
v___x_5456_ = v_reuseFailAlloc_5457_;
goto v_reusejp_5455_;
}
v_reusejp_5455_:
{
return v___x_5456_;
}
}
}
}
else
{
lean_object* v_a_5459_; lean_object* v___x_5461_; uint8_t v_isShared_5462_; uint8_t v_isSharedCheck_5466_; 
lean_dec(v_val_5438_);
lean_del_object(v___x_5430_);
lean_del_object(v___x_5424_);
lean_dec(v_structId_5419_);
lean_dec(v_id_5418_);
lean_dec_ref(v_b_5401_);
lean_dec_ref(v_a_5400_);
v_a_5459_ = lean_ctor_get(v___x_5439_, 0);
v_isSharedCheck_5466_ = !lean_is_exclusive(v___x_5439_);
if (v_isSharedCheck_5466_ == 0)
{
v___x_5461_ = v___x_5439_;
v_isShared_5462_ = v_isSharedCheck_5466_;
goto v_resetjp_5460_;
}
else
{
lean_inc(v_a_5459_);
lean_dec(v___x_5439_);
v___x_5461_ = lean_box(0);
v_isShared_5462_ = v_isSharedCheck_5466_;
goto v_resetjp_5460_;
}
v_resetjp_5460_:
{
lean_object* v___x_5464_; 
if (v_isShared_5462_ == 0)
{
v___x_5464_ = v___x_5461_;
goto v_reusejp_5463_;
}
else
{
lean_object* v_reuseFailAlloc_5465_; 
v_reuseFailAlloc_5465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5465_, 0, v_a_5459_);
v___x_5464_ = v_reuseFailAlloc_5465_;
goto v_reusejp_5463_;
}
v_reusejp_5463_:
{
return v___x_5464_;
}
}
}
}
else
{
lean_object* v___x_5467_; lean_object* v___x_5469_; 
lean_dec(v_a_5434_);
lean_del_object(v___x_5430_);
lean_dec(v_fst_5428_);
lean_del_object(v___x_5424_);
lean_dec(v_structId_5419_);
lean_dec(v_id_5418_);
lean_dec_ref(v_b_5401_);
lean_dec_ref(v_a_5400_);
v___x_5467_ = lean_box(0);
if (v_isShared_5437_ == 0)
{
lean_ctor_set(v___x_5436_, 0, v___x_5467_);
v___x_5469_ = v___x_5436_;
goto v_reusejp_5468_;
}
else
{
lean_object* v_reuseFailAlloc_5470_; 
v_reuseFailAlloc_5470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5470_, 0, v___x_5467_);
v___x_5469_ = v_reuseFailAlloc_5470_;
goto v_reusejp_5468_;
}
v_reusejp_5468_:
{
return v___x_5469_;
}
}
}
}
else
{
lean_object* v_a_5472_; lean_object* v___x_5474_; uint8_t v_isShared_5475_; uint8_t v_isSharedCheck_5479_; 
lean_del_object(v___x_5430_);
lean_dec(v_fst_5428_);
lean_del_object(v___x_5424_);
lean_dec(v_structId_5419_);
lean_dec(v_id_5418_);
lean_dec_ref(v_b_5401_);
lean_dec_ref(v_a_5400_);
v_a_5472_ = lean_ctor_get(v___x_5433_, 0);
v_isSharedCheck_5479_ = !lean_is_exclusive(v___x_5433_);
if (v_isSharedCheck_5479_ == 0)
{
v___x_5474_ = v___x_5433_;
v_isShared_5475_ = v_isSharedCheck_5479_;
goto v_resetjp_5473_;
}
else
{
lean_inc(v_a_5472_);
lean_dec(v___x_5433_);
v___x_5474_ = lean_box(0);
v_isShared_5475_ = v_isSharedCheck_5479_;
goto v_resetjp_5473_;
}
v_resetjp_5473_:
{
lean_object* v___x_5477_; 
if (v_isShared_5475_ == 0)
{
v___x_5477_ = v___x_5474_;
goto v_reusejp_5476_;
}
else
{
lean_object* v_reuseFailAlloc_5478_; 
v_reuseFailAlloc_5478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5478_, 0, v_a_5472_);
v___x_5477_ = v_reuseFailAlloc_5478_;
goto v_reusejp_5476_;
}
v_reusejp_5476_:
{
return v___x_5477_;
}
}
}
}
}
else
{
lean_object* v_a_5482_; lean_object* v___x_5484_; uint8_t v_isShared_5485_; uint8_t v_isSharedCheck_5489_; 
lean_del_object(v___x_5424_);
lean_dec(v_fst_5422_);
lean_dec(v_structId_5419_);
lean_dec(v_id_5418_);
lean_dec_ref(v_b_5401_);
lean_dec_ref(v_a_5400_);
v_a_5482_ = lean_ctor_get(v___x_5426_, 0);
v_isSharedCheck_5489_ = !lean_is_exclusive(v___x_5426_);
if (v_isSharedCheck_5489_ == 0)
{
v___x_5484_ = v___x_5426_;
v_isShared_5485_ = v_isSharedCheck_5489_;
goto v_resetjp_5483_;
}
else
{
lean_inc(v_a_5482_);
lean_dec(v___x_5426_);
v___x_5484_ = lean_box(0);
v_isShared_5485_ = v_isSharedCheck_5489_;
goto v_resetjp_5483_;
}
v_resetjp_5483_:
{
lean_object* v___x_5487_; 
if (v_isShared_5485_ == 0)
{
v___x_5487_ = v___x_5484_;
goto v_reusejp_5486_;
}
else
{
lean_object* v_reuseFailAlloc_5488_; 
v_reuseFailAlloc_5488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5488_, 0, v_a_5482_);
v___x_5487_ = v_reuseFailAlloc_5488_;
goto v_reusejp_5486_;
}
v_reusejp_5486_:
{
return v___x_5487_;
}
}
}
}
}
else
{
lean_object* v_a_5492_; lean_object* v___x_5494_; uint8_t v_isShared_5495_; uint8_t v_isSharedCheck_5499_; 
lean_dec(v_structId_5419_);
lean_dec(v_id_5418_);
lean_dec_ref(v_b_5401_);
lean_dec_ref(v_a_5400_);
v_a_5492_ = lean_ctor_get(v___x_5420_, 0);
v_isSharedCheck_5499_ = !lean_is_exclusive(v___x_5420_);
if (v_isSharedCheck_5499_ == 0)
{
v___x_5494_ = v___x_5420_;
v_isShared_5495_ = v_isSharedCheck_5499_;
goto v_resetjp_5493_;
}
else
{
lean_inc(v_a_5492_);
lean_dec(v___x_5420_);
v___x_5494_ = lean_box(0);
v_isShared_5495_ = v_isSharedCheck_5499_;
goto v_resetjp_5493_;
}
v_resetjp_5493_:
{
lean_object* v___x_5497_; 
if (v_isShared_5495_ == 0)
{
v___x_5497_ = v___x_5494_;
goto v_reusejp_5496_;
}
else
{
lean_object* v_reuseFailAlloc_5498_; 
v_reuseFailAlloc_5498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5498_, 0, v_a_5492_);
v___x_5497_ = v_reuseFailAlloc_5498_;
goto v_reusejp_5496_;
}
v_reusejp_5496_:
{
return v___x_5497_;
}
}
}
}
else
{
lean_object* v___x_5417_; 
lean_dec(v_a_5415_);
v___x_5417_ = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(v_a_5400_, v_b_5401_, v_a_5402_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_, v_a_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_);
return v___x_5417_;
}
}
else
{
lean_object* v_a_5500_; lean_object* v___x_5502_; uint8_t v_isShared_5503_; uint8_t v_isSharedCheck_5507_; 
lean_dec_ref(v_b_5401_);
lean_dec_ref(v_a_5400_);
v_a_5500_ = lean_ctor_get(v___x_5414_, 0);
v_isSharedCheck_5507_ = !lean_is_exclusive(v___x_5414_);
if (v_isSharedCheck_5507_ == 0)
{
v___x_5502_ = v___x_5414_;
v_isShared_5503_ = v_isSharedCheck_5507_;
goto v_resetjp_5501_;
}
else
{
lean_inc(v_a_5500_);
lean_dec(v___x_5414_);
v___x_5502_ = lean_box(0);
v_isShared_5503_ = v_isSharedCheck_5507_;
goto v_resetjp_5501_;
}
v_resetjp_5501_:
{
lean_object* v___x_5505_; 
if (v_isShared_5503_ == 0)
{
v___x_5505_ = v___x_5502_;
goto v_reusejp_5504_;
}
else
{
lean_object* v_reuseFailAlloc_5506_; 
v_reuseFailAlloc_5506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5506_, 0, v_a_5500_);
v___x_5505_ = v_reuseFailAlloc_5506_;
goto v_reusejp_5504_;
}
v_reusejp_5504_:
{
return v___x_5505_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq___boxed(lean_object* v_a_5508_, lean_object* v_b_5509_, lean_object* v_a_5510_, lean_object* v_a_5511_, lean_object* v_a_5512_, lean_object* v_a_5513_, lean_object* v_a_5514_, lean_object* v_a_5515_, lean_object* v_a_5516_, lean_object* v_a_5517_, lean_object* v_a_5518_, lean_object* v_a_5519_, lean_object* v_a_5520_, lean_object* v_a_5521_){
_start:
{
lean_object* v_res_5522_; 
v_res_5522_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(v_a_5508_, v_b_5509_, v_a_5510_, v_a_5511_, v_a_5512_, v_a_5513_, v_a_5514_, v_a_5515_, v_a_5516_, v_a_5517_, v_a_5518_, v_a_5519_, v_a_5520_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(lean_object* v_a_5523_, lean_object* v_b_5524_, lean_object* v_a_5525_, lean_object* v_a_5526_, lean_object* v_a_5527_, lean_object* v_a_5528_, lean_object* v_a_5529_, lean_object* v_a_5530_, lean_object* v_a_5531_, lean_object* v_a_5532_, lean_object* v_a_5533_, lean_object* v_a_5534_){
_start:
{
lean_object* v___x_5536_; 
v___x_5536_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_5523_, v_b_5524_, v_a_5525_, v_a_5533_);
if (lean_ptr_tag(v___x_5536_) == 0)
{
lean_object* v_a_5537_; 
v_a_5537_ = lean_ctor_get(v___x_5536_, 0);
lean_inc(v_a_5537_);
lean_dec_ref_known(v___x_5536_, 1);
if (lean_obj_tag(v_a_5537_) == 1)
{
lean_object* v_val_5538_; lean_object* v___x_5539_; 
v_val_5538_ = lean_ctor_get(v_a_5537_, 0);
lean_inc(v_val_5538_);
lean_dec_ref_known(v_a_5537_, 1);
v___x_5539_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_5538_, v_a_5525_, v_a_5526_, v_a_5527_, v_a_5528_, v_a_5529_, v_a_5530_, v_a_5531_, v_a_5532_, v_a_5533_, v_a_5534_);
if (lean_ptr_tag(v___x_5539_) == 0)
{
lean_object* v_a_5540_; uint8_t v___x_5541_; 
v_a_5540_ = lean_ctor_get(v___x_5539_, 0);
lean_inc(v_a_5540_);
lean_dec_ref_known(v___x_5539_, 1);
v___x_5541_ = lean_unbox(v_a_5540_);
lean_dec(v_a_5540_);
if (v___x_5541_ == 0)
{
lean_object* v___x_5542_; 
v___x_5542_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(v_a_5523_, v_b_5524_, v_val_5538_, v_a_5525_, v_a_5526_, v_a_5527_, v_a_5528_, v_a_5529_, v_a_5530_, v_a_5531_, v_a_5532_, v_a_5533_, v_a_5534_);
lean_dec(v_val_5538_);
return v___x_5542_;
}
else
{
lean_object* v___x_5543_; 
v___x_5543_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(v_a_5523_, v_b_5524_, v_val_5538_, v_a_5525_, v_a_5526_, v_a_5527_, v_a_5528_, v_a_5529_, v_a_5530_, v_a_5531_, v_a_5532_, v_a_5533_, v_a_5534_);
lean_dec(v_val_5538_);
return v___x_5543_;
}
}
else
{
lean_object* v_a_5544_; lean_object* v___x_5546_; uint8_t v_isShared_5547_; uint8_t v_isSharedCheck_5551_; 
lean_dec(v_val_5538_);
lean_dec_ref(v_b_5524_);
lean_dec_ref(v_a_5523_);
v_a_5544_ = lean_ctor_get(v___x_5539_, 0);
v_isSharedCheck_5551_ = !lean_is_exclusive(v___x_5539_);
if (v_isSharedCheck_5551_ == 0)
{
v___x_5546_ = v___x_5539_;
v_isShared_5547_ = v_isSharedCheck_5551_;
goto v_resetjp_5545_;
}
else
{
lean_inc(v_a_5544_);
lean_dec(v___x_5539_);
v___x_5546_ = lean_box(0);
v_isShared_5547_ = v_isSharedCheck_5551_;
goto v_resetjp_5545_;
}
v_resetjp_5545_:
{
lean_object* v___x_5549_; 
if (v_isShared_5547_ == 0)
{
v___x_5549_ = v___x_5546_;
goto v_reusejp_5548_;
}
else
{
lean_object* v_reuseFailAlloc_5550_; 
v_reuseFailAlloc_5550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5550_, 0, v_a_5544_);
v___x_5549_ = v_reuseFailAlloc_5550_;
goto v_reusejp_5548_;
}
v_reusejp_5548_:
{
return v___x_5549_;
}
}
}
}
else
{
lean_object* v___x_5552_; 
lean_dec(v_a_5537_);
v___x_5552_ = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_5523_, v_b_5524_, v_a_5525_, v_a_5533_);
if (lean_ptr_tag(v___x_5552_) == 0)
{
lean_object* v_a_5553_; lean_object* v___x_5555_; uint8_t v_isShared_5556_; uint8_t v_isSharedCheck_5563_; 
v_a_5553_ = lean_ctor_get(v___x_5552_, 0);
v_isSharedCheck_5563_ = !lean_is_exclusive(v___x_5552_);
if (v_isSharedCheck_5563_ == 0)
{
v___x_5555_ = v___x_5552_;
v_isShared_5556_ = v_isSharedCheck_5563_;
goto v_resetjp_5554_;
}
else
{
lean_inc(v_a_5553_);
lean_dec(v___x_5552_);
v___x_5555_ = lean_box(0);
v_isShared_5556_ = v_isSharedCheck_5563_;
goto v_resetjp_5554_;
}
v_resetjp_5554_:
{
if (lean_obj_tag(v_a_5553_) == 1)
{
lean_object* v_val_5557_; lean_object* v___x_5558_; 
lean_del_object(v___x_5555_);
v_val_5557_ = lean_ctor_get(v_a_5553_, 0);
lean_inc(v_val_5557_);
lean_dec_ref_known(v_a_5553_, 1);
v___x_5558_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(v_a_5523_, v_b_5524_, v_val_5557_, v_a_5525_, v_a_5526_, v_a_5527_, v_a_5528_, v_a_5529_, v_a_5530_, v_a_5531_, v_a_5532_, v_a_5533_, v_a_5534_);
lean_dec(v_val_5557_);
return v___x_5558_;
}
else
{
lean_object* v___x_5559_; lean_object* v___x_5561_; 
lean_dec(v_a_5553_);
lean_dec_ref(v_b_5524_);
lean_dec_ref(v_a_5523_);
v___x_5559_ = lean_box(0);
if (v_isShared_5556_ == 0)
{
lean_ctor_set(v___x_5555_, 0, v___x_5559_);
v___x_5561_ = v___x_5555_;
goto v_reusejp_5560_;
}
else
{
lean_object* v_reuseFailAlloc_5562_; 
v_reuseFailAlloc_5562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5562_, 0, v___x_5559_);
v___x_5561_ = v_reuseFailAlloc_5562_;
goto v_reusejp_5560_;
}
v_reusejp_5560_:
{
return v___x_5561_;
}
}
}
}
else
{
lean_object* v_a_5564_; lean_object* v___x_5566_; uint8_t v_isShared_5567_; uint8_t v_isSharedCheck_5571_; 
lean_dec_ref(v_b_5524_);
lean_dec_ref(v_a_5523_);
v_a_5564_ = lean_ctor_get(v___x_5552_, 0);
v_isSharedCheck_5571_ = !lean_is_exclusive(v___x_5552_);
if (v_isSharedCheck_5571_ == 0)
{
v___x_5566_ = v___x_5552_;
v_isShared_5567_ = v_isSharedCheck_5571_;
goto v_resetjp_5565_;
}
else
{
lean_inc(v_a_5564_);
lean_dec(v___x_5552_);
v___x_5566_ = lean_box(0);
v_isShared_5567_ = v_isSharedCheck_5571_;
goto v_resetjp_5565_;
}
v_resetjp_5565_:
{
lean_object* v___x_5569_; 
if (v_isShared_5567_ == 0)
{
v___x_5569_ = v___x_5566_;
goto v_reusejp_5568_;
}
else
{
lean_object* v_reuseFailAlloc_5570_; 
v_reuseFailAlloc_5570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5570_, 0, v_a_5564_);
v___x_5569_ = v_reuseFailAlloc_5570_;
goto v_reusejp_5568_;
}
v_reusejp_5568_:
{
return v___x_5569_;
}
}
}
}
}
else
{
lean_object* v_a_5572_; lean_object* v___x_5574_; uint8_t v_isShared_5575_; uint8_t v_isSharedCheck_5579_; 
lean_dec_ref(v_b_5524_);
lean_dec_ref(v_a_5523_);
v_a_5572_ = lean_ctor_get(v___x_5536_, 0);
v_isSharedCheck_5579_ = !lean_is_exclusive(v___x_5536_);
if (v_isSharedCheck_5579_ == 0)
{
v___x_5574_ = v___x_5536_;
v_isShared_5575_ = v_isSharedCheck_5579_;
goto v_resetjp_5573_;
}
else
{
lean_inc(v_a_5572_);
lean_dec(v___x_5536_);
v___x_5574_ = lean_box(0);
v_isShared_5575_ = v_isSharedCheck_5579_;
goto v_resetjp_5573_;
}
v_resetjp_5573_:
{
lean_object* v___x_5577_; 
if (v_isShared_5575_ == 0)
{
v___x_5577_ = v___x_5574_;
goto v_reusejp_5576_;
}
else
{
lean_object* v_reuseFailAlloc_5578_; 
v_reuseFailAlloc_5578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5578_, 0, v_a_5572_);
v___x_5577_ = v_reuseFailAlloc_5578_;
goto v_reusejp_5576_;
}
v_reusejp_5576_:
{
return v___x_5577_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewDiseq___boxed(lean_object* v_a_5580_, lean_object* v_b_5581_, lean_object* v_a_5582_, lean_object* v_a_5583_, lean_object* v_a_5584_, lean_object* v_a_5585_, lean_object* v_a_5586_, lean_object* v_a_5587_, lean_object* v_a_5588_, lean_object* v_a_5589_, lean_object* v_a_5590_, lean_object* v_a_5591_, lean_object* v_a_5592_){
_start:
{
lean_object* v_res_5593_; 
v_res_5593_ = l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(v_a_5580_, v_b_5581_, v_a_5582_, v_a_5583_, v_a_5584_, v_a_5585_, v_a_5586_, v_a_5587_, v_a_5588_, v_a_5589_, v_a_5590_, v_a_5591_);
lean_dec(v_a_5591_);
lean_dec_ref(v_a_5590_);
lean_dec(v_a_5589_);
lean_dec_ref(v_a_5588_);
lean_dec(v_a_5587_);
lean_dec_ref(v_a_5586_);
lean_dec(v_a_5585_);
lean_dec_ref(v_a_5584_);
lean_dec(v_a_5583_);
lean_dec(v_a_5582_);
return v_res_5593_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Den(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Den(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Den(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Den(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq(builtin);
}
#ifdef __cplusplus
}
#endif
