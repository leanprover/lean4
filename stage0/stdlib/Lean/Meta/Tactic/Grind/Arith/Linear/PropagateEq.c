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
double lean_float_of_nat(lean_object*);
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_setInconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_RingDiseqCnstr_cleanupDenominators(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_div(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateImpEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__2_value;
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
if (lean_obj_tag(v___x_20_) == 0)
{
lean_object* v_a_21_; lean_object* v___x_22_; 
v_a_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_20_, 1);
v___x_22_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
if (lean_obj_tag(v___x_22_) == 0)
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
if (lean_obj_tag(v___x_57_) == 0)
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
if (lean_obj_tag(v_p_97_) == 0)
{
lean_object* v___x_111_; 
v___x_111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_111_, 0, v_acc_98_);
return v___x_111_;
}
else
{
lean_object* v_k_112_; lean_object* v_v_113_; lean_object* v_p_114_; lean_object* v___x_115_; 
v_k_112_ = lean_ctor_get(v_p_97_, 0);
v_v_113_ = lean_ctor_get(v_p_97_, 1);
v_p_114_ = lean_ctor_get(v_p_97_, 2);
v___x_115_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
if (lean_obj_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; lean_object* v___x_117_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_a_116_);
lean_dec_ref_known(v___x_115_, 1);
v___x_117_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_112_, v_v_113_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
if (lean_obj_tag(v___x_117_) == 0)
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
if (lean_obj_tag(v_p_145_) == 0)
{
lean_object* v___x_158_; 
v___x_158_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
if (lean_obj_tag(v___x_158_) == 0)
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
else
{
lean_object* v_k_176_; lean_object* v_v_177_; lean_object* v_p_178_; lean_object* v___x_179_; 
v_k_176_ = lean_ctor_get(v_p_145_, 0);
v_v_177_ = lean_ctor_get(v_p_145_, 1);
v_p_178_ = lean_ctor_get(v_p_145_, 2);
v___x_179_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_176_, v_v_177_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
if (lean_obj_tag(v___x_179_) == 0)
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
if (lean_obj_tag(v___x_213_) == 0)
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
if (lean_obj_tag(v___x_267_) == 0)
{
lean_object* v_a_268_; lean_object* v___x_269_; 
v_a_268_ = lean_ctor_get(v___x_267_, 0);
lean_inc(v_a_268_);
lean_dec_ref_known(v___x_267_, 1);
v___x_269_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
if (lean_obj_tag(v___x_269_) == 0)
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
v___x_311_ = lean_alloc_ctor(3, 2, 0);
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
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_320_; double v___x_321_; 
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = lean_float_of_nat(v___x_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(lean_object* v_cls_325_, lean_object* v_msg_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v_ref_332_; lean_object* v___x_333_; lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_379_; 
v_ref_332_ = lean_ctor_get(v___y_329_, 2);
v___x_333_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msg_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_);
v_a_334_ = lean_ctor_get(v___x_333_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_333_);
if (v_isSharedCheck_379_ == 0)
{
v___x_336_ = v___x_333_;
v_isShared_337_ = v_isSharedCheck_379_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_dec(v___x_333_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_379_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v_traceState_339_; lean_object* v_env_340_; lean_object* v_nextMacroScope_341_; lean_object* v_ngen_342_; lean_object* v_auxDeclNGen_343_; lean_object* v_cache_344_; lean_object* v_recordedDeps_345_; lean_object* v_messages_346_; lean_object* v_infoState_347_; lean_object* v_snapshotTasks_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_378_; 
v___x_338_ = lean_st_ref_take(v___y_330_);
v_traceState_339_ = lean_ctor_get(v___x_338_, 4);
v_env_340_ = lean_ctor_get(v___x_338_, 0);
v_nextMacroScope_341_ = lean_ctor_get(v___x_338_, 1);
v_ngen_342_ = lean_ctor_get(v___x_338_, 2);
v_auxDeclNGen_343_ = lean_ctor_get(v___x_338_, 3);
v_cache_344_ = lean_ctor_get(v___x_338_, 5);
v_recordedDeps_345_ = lean_ctor_get(v___x_338_, 6);
v_messages_346_ = lean_ctor_get(v___x_338_, 7);
v_infoState_347_ = lean_ctor_get(v___x_338_, 8);
v_snapshotTasks_348_ = lean_ctor_get(v___x_338_, 9);
v_isSharedCheck_378_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_378_ == 0)
{
v___x_350_ = v___x_338_;
v_isShared_351_ = v_isSharedCheck_378_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_snapshotTasks_348_);
lean_inc(v_infoState_347_);
lean_inc(v_messages_346_);
lean_inc(v_recordedDeps_345_);
lean_inc(v_cache_344_);
lean_inc(v_traceState_339_);
lean_inc(v_auxDeclNGen_343_);
lean_inc(v_ngen_342_);
lean_inc(v_nextMacroScope_341_);
lean_inc(v_env_340_);
lean_dec(v___x_338_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_378_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
uint64_t v_tid_352_; lean_object* v_traces_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_377_; 
v_tid_352_ = lean_ctor_get_uint64(v_traceState_339_, sizeof(void*)*1);
v_traces_353_ = lean_ctor_get(v_traceState_339_, 0);
v_isSharedCheck_377_ = !lean_is_exclusive(v_traceState_339_);
if (v_isSharedCheck_377_ == 0)
{
v___x_355_ = v_traceState_339_;
v_isShared_356_ = v_isSharedCheck_377_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_traces_353_);
lean_dec(v_traceState_339_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_377_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_358_; double v___x_359_; uint8_t v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_357_ = lean_box(0);
v___x_358_ = lean_box(0);
v___x_359_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0);
v___x_360_ = 0;
v___x_361_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1));
v___x_362_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_362_, 0, v_cls_325_);
lean_ctor_set(v___x_362_, 1, v___x_358_);
lean_ctor_set(v___x_362_, 2, v___x_361_);
lean_ctor_set_float(v___x_362_, sizeof(void*)*3, v___x_359_);
lean_ctor_set_float(v___x_362_, sizeof(void*)*3 + 8, v___x_359_);
lean_ctor_set_uint8(v___x_362_, sizeof(void*)*3 + 16, v___x_360_);
v___x_363_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__2));
v___x_364_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_364_, 0, v___x_362_);
lean_ctor_set(v___x_364_, 1, v_a_334_);
lean_ctor_set(v___x_364_, 2, v___x_363_);
lean_inc(v_ref_332_);
v___x_365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_365_, 0, v_ref_332_);
lean_ctor_set(v___x_365_, 1, v___x_364_);
v___x_366_ = l_Lean_PersistentArray_push___redArg(v_traces_353_, v___x_365_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 0, v___x_366_);
v___x_368_ = v___x_355_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v___x_366_);
lean_ctor_set_uint64(v_reuseFailAlloc_376_, sizeof(void*)*1, v_tid_352_);
v___x_368_ = v_reuseFailAlloc_376_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___x_370_; 
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 4, v___x_368_);
v___x_370_ = v___x_350_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_env_340_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_nextMacroScope_341_);
lean_ctor_set(v_reuseFailAlloc_375_, 2, v_ngen_342_);
lean_ctor_set(v_reuseFailAlloc_375_, 3, v_auxDeclNGen_343_);
lean_ctor_set(v_reuseFailAlloc_375_, 4, v___x_368_);
lean_ctor_set(v_reuseFailAlloc_375_, 5, v_cache_344_);
lean_ctor_set(v_reuseFailAlloc_375_, 6, v_recordedDeps_345_);
lean_ctor_set(v_reuseFailAlloc_375_, 7, v_messages_346_);
lean_ctor_set(v_reuseFailAlloc_375_, 8, v_infoState_347_);
lean_ctor_set(v_reuseFailAlloc_375_, 9, v_snapshotTasks_348_);
v___x_370_ = v_reuseFailAlloc_375_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
lean_object* v___x_371_; lean_object* v___x_373_; 
v___x_371_ = lean_st_ref_put(v___y_330_, v___x_370_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 0, v___x_357_);
v___x_373_ = v___x_336_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_357_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
return v___x_373_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___boxed(lean_object* v_cls_380_, lean_object* v_msg_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_380_, v_msg_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
return v_res_387_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_401_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_402_ = l_Lean_Name_append(v___x_401_, v___x_400_);
return v___x_402_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__8));
v___x_405_ = l_Lean_stringToMessageData(v___x_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(lean_object* v_p_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_);
if (lean_obj_tag(v___x_419_) == 0)
{
lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_543_; 
v_a_420_ = lean_ctor_get(v___x_419_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_543_ == 0)
{
v___x_422_ = v___x_419_;
v_isShared_423_ = v_isSharedCheck_543_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_dec(v___x_419_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_543_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
if (lean_obj_tag(v_a_420_) == 0)
{
lean_object* v___x_424_; lean_object* v___x_426_; 
lean_dec(v_p_406_);
v___x_424_ = lean_box(0);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v___x_424_);
v___x_426_ = v___x_422_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v___x_424_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
else
{
lean_object* v_val_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_542_; 
v_val_428_ = lean_ctor_get(v_a_420_, 0);
v_isSharedCheck_542_ = !lean_is_exclusive(v_a_420_);
if (v_isSharedCheck_542_ == 0)
{
v___x_430_ = v_a_420_;
v_isShared_431_ = v_isSharedCheck_542_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_val_428_);
lean_dec(v_a_420_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_542_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v_snd_432_; lean_object* v_snd_433_; lean_object* v_toCold_434_; lean_object* v_options_435_; lean_object* v_fst_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_540_; 
v_snd_432_ = lean_ctor_get(v_val_428_, 1);
lean_inc(v_snd_432_);
v_snd_433_ = lean_ctor_get(v_snd_432_, 1);
lean_inc(v_snd_433_);
v_toCold_434_ = lean_ctor_get(v_a_416_, 0);
v_options_435_ = lean_ctor_get(v_toCold_434_, 2);
v_fst_436_ = lean_ctor_get(v_val_428_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v_val_428_);
if (v_isSharedCheck_540_ == 0)
{
lean_object* v_unused_541_; 
v_unused_541_ = lean_ctor_get(v_val_428_, 1);
lean_dec(v_unused_541_);
v___x_438_ = v_val_428_;
v_isShared_439_ = v_isSharedCheck_540_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_fst_436_);
lean_dec(v_val_428_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_540_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
lean_object* v_fst_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_538_; 
v_fst_440_ = lean_ctor_get(v_snd_432_, 0);
v_isSharedCheck_538_ = !lean_is_exclusive(v_snd_432_);
if (v_isSharedCheck_538_ == 0)
{
lean_object* v_unused_539_; 
v_unused_539_ = lean_ctor_get(v_snd_432_, 1);
lean_dec(v_unused_539_);
v___x_442_ = v_snd_432_;
v_isShared_443_ = v_isSharedCheck_538_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_fst_440_);
lean_dec(v_snd_432_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_538_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v_p_444_; lean_object* v_inheritedTraceOptions_445_; uint8_t v_hasTrace_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v_p_444_ = lean_ctor_get(v_snd_433_, 0);
v_inheritedTraceOptions_445_ = lean_ctor_get(v_toCold_434_, 11);
v_hasTrace_446_ = lean_ctor_get_uint8(v_options_435_, sizeof(void*)*1);
v___x_447_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_444_, v_fst_440_);
lean_inc(v_p_406_);
v___x_448_ = l_Lean_Grind_Linarith_Poly_mul(v_p_406_, v___x_447_);
v___x_449_ = lean_int_neg(v_fst_436_);
lean_inc(v_p_444_);
v___x_450_ = l_Lean_Grind_Linarith_Poly_mul(v_p_444_, v___x_449_);
lean_dec(v___x_449_);
v___x_451_ = l_Lean_Grind_Linarith_Poly_combine(v___x_448_, v___x_450_);
if (v_hasTrace_446_ == 0)
{
lean_dec(v___x_447_);
lean_dec(v_fst_436_);
lean_dec(v_p_406_);
goto v___jp_452_;
}
else
{
lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_465_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_466_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_467_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_445_, v_options_435_, v___x_466_);
if (v___x_467_ == 0)
{
lean_dec(v___x_447_);
lean_dec(v_fst_436_);
lean_dec(v_p_406_);
goto v___jp_452_;
}
else
{
lean_object* v___x_468_; 
v___x_468_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_);
lean_dec(v_p_406_);
if (lean_obj_tag(v___x_468_) == 0)
{
lean_object* v_a_469_; lean_object* v___x_470_; 
v_a_469_ = lean_ctor_get(v___x_468_, 0);
lean_inc(v_a_469_);
lean_dec_ref_known(v___x_468_, 1);
v___x_470_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_440_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_);
if (lean_obj_tag(v___x_470_) == 0)
{
lean_object* v_a_471_; lean_object* v___x_472_; 
v_a_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_a_471_);
lean_dec_ref_known(v___x_470_, 1);
v___x_472_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_snd_433_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_);
if (lean_obj_tag(v___x_472_) == 0)
{
lean_object* v_a_473_; lean_object* v___x_474_; 
v_a_473_ = lean_ctor_get(v___x_472_, 0);
lean_inc(v_a_473_);
lean_dec_ref_known(v___x_472_, 1);
v___x_474_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v___x_451_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_);
if (lean_obj_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v___x_474_, 1);
v___x_476_ = l_Lean_MessageData_ofExpr(v_a_469_);
v___x_477_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_478_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_478_, 0, v___x_476_);
lean_ctor_set(v___x_478_, 1, v___x_477_);
v___x_479_ = l_Int_repr(v_fst_436_);
lean_dec(v_fst_436_);
v___x_480_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
v___x_481_ = l_Lean_MessageData_ofFormat(v___x_480_);
v___x_482_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_478_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
lean_ctor_set(v___x_483_, 1, v___x_477_);
v___x_484_ = l_Lean_MessageData_ofExpr(v_a_471_);
v___x_485_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_485_, 0, v___x_483_);
lean_ctor_set(v___x_485_, 1, v___x_484_);
v___x_486_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
lean_ctor_set(v___x_486_, 1, v___x_477_);
v___x_487_ = l_Lean_MessageData_ofExpr(v_a_473_);
v___x_488_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_488_, 0, v___x_486_);
lean_ctor_set(v___x_488_, 1, v___x_487_);
v___x_489_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_489_, 0, v___x_488_);
lean_ctor_set(v___x_489_, 1, v___x_477_);
v___x_490_ = l_Int_repr(v___x_447_);
lean_dec(v___x_447_);
v___x_491_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
v___x_492_ = l_Lean_MessageData_ofFormat(v___x_491_);
v___x_493_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_489_);
lean_ctor_set(v___x_493_, 1, v___x_492_);
v___x_494_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
lean_ctor_set(v___x_494_, 1, v___x_477_);
v___x_495_ = l_Lean_MessageData_ofExpr(v_a_475_);
v___x_496_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_496_, 0, v___x_494_);
lean_ctor_set(v___x_496_, 1, v___x_495_);
v___x_497_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_465_, v___x_496_, v_a_414_, v_a_415_, v_a_416_, v_a_417_);
if (lean_obj_tag(v___x_497_) == 0)
{
lean_dec_ref_known(v___x_497_, 1);
goto v___jp_452_;
}
else
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_505_; 
lean_dec(v___x_451_);
lean_del_object(v___x_442_);
lean_dec(v_fst_440_);
lean_del_object(v___x_438_);
lean_dec(v_snd_433_);
lean_del_object(v___x_430_);
lean_del_object(v___x_422_);
v_a_498_ = lean_ctor_get(v___x_497_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_505_ == 0)
{
v___x_500_ = v___x_497_;
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v___x_497_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_498_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
else
{
lean_object* v_a_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_513_; 
lean_dec(v_a_473_);
lean_dec(v_a_471_);
lean_dec(v_a_469_);
lean_dec(v___x_451_);
lean_dec(v___x_447_);
lean_del_object(v___x_442_);
lean_dec(v_fst_440_);
lean_del_object(v___x_438_);
lean_dec(v_fst_436_);
lean_dec(v_snd_433_);
lean_del_object(v___x_430_);
lean_del_object(v___x_422_);
v_a_506_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_513_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_513_ == 0)
{
v___x_508_ = v___x_474_;
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_a_506_);
lean_dec(v___x_474_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_511_; 
if (v_isShared_509_ == 0)
{
v___x_511_ = v___x_508_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v_a_506_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
}
}
else
{
lean_object* v_a_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_521_; 
lean_dec(v_a_471_);
lean_dec(v_a_469_);
lean_dec(v___x_451_);
lean_dec(v___x_447_);
lean_del_object(v___x_442_);
lean_dec(v_fst_440_);
lean_del_object(v___x_438_);
lean_dec(v_fst_436_);
lean_dec(v_snd_433_);
lean_del_object(v___x_430_);
lean_del_object(v___x_422_);
v_a_514_ = lean_ctor_get(v___x_472_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v___x_472_);
if (v_isSharedCheck_521_ == 0)
{
v___x_516_ = v___x_472_;
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_a_514_);
lean_dec(v___x_472_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_519_; 
if (v_isShared_517_ == 0)
{
v___x_519_ = v___x_516_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_a_514_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
}
else
{
lean_object* v_a_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_529_; 
lean_dec(v_a_469_);
lean_dec(v___x_451_);
lean_dec(v___x_447_);
lean_del_object(v___x_442_);
lean_dec(v_fst_440_);
lean_del_object(v___x_438_);
lean_dec(v_fst_436_);
lean_dec(v_snd_433_);
lean_del_object(v___x_430_);
lean_del_object(v___x_422_);
v_a_522_ = lean_ctor_get(v___x_470_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_470_);
if (v_isSharedCheck_529_ == 0)
{
v___x_524_ = v___x_470_;
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_a_522_);
lean_dec(v___x_470_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_527_; 
if (v_isShared_525_ == 0)
{
v___x_527_ = v___x_524_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_a_522_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
else
{
lean_object* v_a_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_537_; 
lean_dec(v___x_451_);
lean_dec(v___x_447_);
lean_del_object(v___x_442_);
lean_dec(v_fst_440_);
lean_del_object(v___x_438_);
lean_dec(v_fst_436_);
lean_dec(v_snd_433_);
lean_del_object(v___x_430_);
lean_del_object(v___x_422_);
v_a_530_ = lean_ctor_get(v___x_468_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_468_);
if (v_isSharedCheck_537_ == 0)
{
v___x_532_ = v___x_468_;
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_a_530_);
lean_dec(v___x_468_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_535_; 
if (v_isShared_533_ == 0)
{
v___x_535_ = v___x_532_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_a_530_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
}
v___jp_452_:
{
lean_object* v___x_454_; 
if (v_isShared_443_ == 0)
{
lean_ctor_set(v___x_442_, 1, v___x_451_);
lean_ctor_set(v___x_442_, 0, v_snd_433_);
v___x_454_ = v___x_442_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_snd_433_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v___x_451_);
v___x_454_ = v_reuseFailAlloc_464_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
lean_object* v___x_456_; 
if (v_isShared_439_ == 0)
{
lean_ctor_set(v___x_438_, 1, v___x_454_);
lean_ctor_set(v___x_438_, 0, v_fst_440_);
v___x_456_ = v___x_438_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_fst_440_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v___x_454_);
v___x_456_ = v_reuseFailAlloc_463_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
lean_object* v___x_458_; 
if (v_isShared_431_ == 0)
{
lean_ctor_set(v___x_430_, 0, v___x_456_);
v___x_458_ = v___x_430_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v___x_456_);
v___x_458_ = v_reuseFailAlloc_462_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_object* v___x_460_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v___x_458_);
v___x_460_ = v___x_422_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_458_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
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
else
{
lean_object* v_a_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_551_; 
lean_dec(v_p_406_);
v_a_544_ = lean_ctor_get(v___x_419_, 0);
v_isSharedCheck_551_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_551_ == 0)
{
v___x_546_ = v___x_419_;
v_isShared_547_ = v_isSharedCheck_551_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_a_544_);
lean_dec(v___x_419_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_551_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_549_; 
if (v_isShared_547_ == 0)
{
v___x_549_ = v___x_546_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_a_544_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___boxed(lean_object* v_p_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(v_p_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
lean_dec(v_a_563_);
lean_dec_ref(v_a_562_);
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec(v_a_554_);
lean_dec(v_a_553_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(lean_object* v_cls_566_, lean_object* v_msg_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_566_, v_msg_567_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___boxed(lean_object* v_cls_581_, lean_object* v_msg_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(v_cls_581_, v_msg_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
lean_dec(v___y_591_);
lean_dec_ref(v___y_590_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec(v___y_584_);
lean_dec(v___y_583_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(lean_object* v_c_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v_p_609_; lean_object* v___x_610_; 
v_p_609_ = lean_ctor_get(v_c_596_, 0);
v___x_610_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_609_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
if (lean_obj_tag(v___x_610_) == 0)
{
lean_object* v_a_611_; lean_object* v___x_612_; 
v_a_611_ = lean_ctor_get(v___x_610_, 0);
lean_inc(v_a_611_);
lean_dec_ref_known(v___x_610_, 1);
v___x_612_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
if (lean_obj_tag(v___x_612_) == 0)
{
lean_object* v_a_613_; lean_object* v_ofNatZero_614_; lean_object* v___x_615_; 
v_a_613_ = lean_ctor_get(v___x_612_, 0);
lean_inc(v_a_613_);
lean_dec_ref_known(v___x_612_, 1);
v_ofNatZero_614_ = lean_ctor_get(v_a_613_, 18);
lean_inc_ref(v_ofNatZero_614_);
lean_dec(v_a_613_);
v___x_615_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(v_a_611_, v_ofNatZero_614_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
if (lean_obj_tag(v___x_615_) == 0)
{
lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_624_; 
v_a_616_ = lean_ctor_get(v___x_615_, 0);
v_isSharedCheck_624_ = !lean_is_exclusive(v___x_615_);
if (v_isSharedCheck_624_ == 0)
{
v___x_618_ = v___x_615_;
v_isShared_619_ = v_isSharedCheck_624_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_dec(v___x_615_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_624_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_620_; lean_object* v___x_622_; 
v___x_620_ = l_Lean_mkNot(v_a_616_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 0, v___x_620_);
v___x_622_ = v___x_618_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___x_620_);
v___x_622_ = v_reuseFailAlloc_623_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
return v___x_622_;
}
}
}
else
{
return v___x_615_;
}
}
else
{
lean_object* v_a_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_632_; 
lean_dec(v_a_611_);
v_a_625_ = lean_ctor_get(v___x_612_, 0);
v_isSharedCheck_632_ = !lean_is_exclusive(v___x_612_);
if (v_isSharedCheck_632_ == 0)
{
v___x_627_ = v___x_612_;
v_isShared_628_ = v_isSharedCheck_632_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_a_625_);
lean_dec(v___x_612_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_632_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___x_630_; 
if (v_isShared_628_ == 0)
{
v___x_630_ = v___x_627_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v_a_625_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
}
else
{
return v___x_610_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0___boxed(lean_object* v_c_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
lean_dec(v___y_640_);
lean_dec_ref(v___y_639_);
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
lean_dec(v___y_636_);
lean_dec(v___y_635_);
lean_dec(v___y_634_);
lean_dec_ref(v_c_633_);
return v_res_646_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0(void){
_start:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = lean_unsigned_to_nat(0u);
v___x_648_ = lean_nat_to_int(v___x_647_);
return v___x_648_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2(void){
_start:
{
lean_object* v_cls_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v_cls_653_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_654_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_655_ = l_Lean_Name_append(v___x_654_, v_cls_653_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(lean_object* v_a_656_, lean_object* v_x_657_, lean_object* v_c_u2081_658_, lean_object* v_b_659_, lean_object* v_c_u2082_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_){
_start:
{
lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v_toCold_727_; lean_object* v_options_728_; uint8_t v_hasTrace_729_; 
v_toCold_727_ = lean_ctor_get(v_a_670_, 0);
v_options_728_ = lean_ctor_get(v_toCold_727_, 2);
v_hasTrace_729_ = lean_ctor_get_uint8(v_options_728_, sizeof(void*)*1);
if (v_hasTrace_729_ == 0)
{
v___y_674_ = v_a_661_;
v___y_675_ = v_a_662_;
v___y_676_ = v_a_663_;
v___y_677_ = v_a_664_;
v___y_678_ = v_a_665_;
v___y_679_ = v_a_666_;
v___y_680_ = v_a_667_;
v___y_681_ = v_a_668_;
v___y_682_ = v_a_669_;
v___y_683_ = v_a_670_;
v___y_684_ = v_a_671_;
goto v___jp_673_;
}
else
{
lean_object* v_inheritedTraceOptions_730_; lean_object* v_cls_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v_inheritedTraceOptions_730_ = lean_ctor_get(v_toCold_727_, 11);
v_cls_731_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_732_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2);
v___x_733_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_730_, v_options_728_, v___x_732_);
if (v___x_733_ == 0)
{
v___y_674_ = v_a_661_;
v___y_675_ = v_a_662_;
v___y_676_ = v_a_663_;
v___y_677_ = v_a_664_;
v___y_678_ = v_a_665_;
v___y_679_ = v_a_666_;
v___y_680_ = v_a_667_;
v___y_681_ = v_a_668_;
v___y_682_ = v_a_669_;
v___y_683_ = v_a_670_;
v___y_684_ = v_a_671_;
goto v___jp_673_;
}
else
{
lean_object* v___x_734_; 
v___x_734_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_657_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
if (lean_obj_tag(v___x_734_) == 0)
{
lean_object* v_a_735_; lean_object* v___x_736_; 
v_a_735_ = lean_ctor_get(v___x_734_, 0);
lean_inc(v_a_735_);
lean_dec_ref_known(v___x_734_, 1);
v___x_736_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_u2081_658_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
if (lean_obj_tag(v___x_736_) == 0)
{
lean_object* v_a_737_; lean_object* v___x_738_; 
v_a_737_ = lean_ctor_get(v___x_736_, 0);
lean_inc(v_a_737_);
lean_dec_ref_known(v___x_736_, 1);
v___x_738_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_u2082_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
if (lean_obj_tag(v___x_738_) == 0)
{
lean_object* v_a_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v_a_739_ = lean_ctor_get(v___x_738_, 0);
lean_inc(v_a_739_);
lean_dec_ref_known(v___x_738_, 1);
v___x_740_ = l_Lean_MessageData_ofExpr(v_a_735_);
v___x_741_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_742_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_740_);
lean_ctor_set(v___x_742_, 1, v___x_741_);
v___x_743_ = l_Lean_MessageData_ofExpr(v_a_737_);
v___x_744_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_744_, 0, v___x_742_);
lean_ctor_set(v___x_744_, 1, v___x_743_);
v___x_745_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v___x_741_);
v___x_746_ = l_Lean_MessageData_ofExpr(v_a_739_);
v___x_747_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_745_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
v___x_748_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_731_, v___x_747_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
if (lean_obj_tag(v___x_748_) == 0)
{
lean_dec_ref_known(v___x_748_, 1);
v___y_674_ = v_a_661_;
v___y_675_ = v_a_662_;
v___y_676_ = v_a_663_;
v___y_677_ = v_a_664_;
v___y_678_ = v_a_665_;
v___y_679_ = v_a_666_;
v___y_680_ = v_a_667_;
v___y_681_ = v_a_668_;
v___y_682_ = v_a_669_;
v___y_683_ = v_a_670_;
v___y_684_ = v_a_671_;
goto v___jp_673_;
}
else
{
lean_object* v_a_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_756_; 
lean_dec_ref(v_c_u2082_660_);
lean_dec(v_b_659_);
lean_dec_ref(v_c_u2081_658_);
v_a_749_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_756_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_756_ == 0)
{
v___x_751_ = v___x_748_;
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_a_749_);
lean_dec(v___x_748_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_754_; 
if (v_isShared_752_ == 0)
{
v___x_754_ = v___x_751_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v_a_749_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
}
}
else
{
lean_object* v_a_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_764_; 
lean_dec(v_a_737_);
lean_dec(v_a_735_);
lean_dec_ref(v_c_u2082_660_);
lean_dec(v_b_659_);
lean_dec_ref(v_c_u2081_658_);
v_a_757_ = lean_ctor_get(v___x_738_, 0);
v_isSharedCheck_764_ = !lean_is_exclusive(v___x_738_);
if (v_isSharedCheck_764_ == 0)
{
v___x_759_ = v___x_738_;
v_isShared_760_ = v_isSharedCheck_764_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_a_757_);
lean_dec(v___x_738_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_764_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_762_; 
if (v_isShared_760_ == 0)
{
v___x_762_ = v___x_759_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v_a_757_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
return v___x_762_;
}
}
}
}
else
{
lean_object* v_a_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_772_; 
lean_dec(v_a_735_);
lean_dec_ref(v_c_u2082_660_);
lean_dec(v_b_659_);
lean_dec_ref(v_c_u2081_658_);
v_a_765_ = lean_ctor_get(v___x_736_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_736_);
if (v_isSharedCheck_772_ == 0)
{
v___x_767_ = v___x_736_;
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_a_765_);
lean_dec(v___x_736_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_770_; 
if (v_isShared_768_ == 0)
{
v___x_770_ = v___x_767_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_a_765_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
else
{
lean_object* v_a_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_780_; 
lean_dec_ref(v_c_u2082_660_);
lean_dec(v_b_659_);
lean_dec_ref(v_c_u2081_658_);
v_a_773_ = lean_ctor_get(v___x_734_, 0);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_734_);
if (v_isSharedCheck_780_ == 0)
{
v___x_775_ = v___x_734_;
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_a_773_);
lean_dec(v___x_734_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_778_; 
if (v_isShared_776_ == 0)
{
v___x_778_ = v___x_775_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v_a_773_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
}
}
}
v___jp_673_:
{
lean_object* v_p_685_; lean_object* v_p_686_; lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v_p_685_ = lean_ctor_get(v_c_u2081_658_, 0);
v_p_686_ = lean_ctor_get(v_c_u2082_660_, 0);
v___x_687_ = lean_int_emod(v_b_659_, v_a_656_);
v___x_688_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_689_ = lean_int_dec_eq(v___x_687_, v___x_688_);
lean_dec(v___x_687_);
if (v___x_689_ == 0)
{
lean_object* v___x_690_; 
v___x_690_ = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_);
if (lean_obj_tag(v___x_690_) == 0)
{
lean_object* v_a_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_710_; 
v_a_691_ = lean_ctor_get(v___x_690_, 0);
v_isSharedCheck_710_ = !lean_is_exclusive(v___x_690_);
if (v_isSharedCheck_710_ == 0)
{
v___x_693_ = v___x_690_;
v_isShared_694_ = v_isSharedCheck_710_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_a_691_);
lean_dec(v___x_690_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_710_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
uint8_t v___x_695_; 
v___x_695_ = lean_unbox(v_a_691_);
lean_dec(v_a_691_);
if (v___x_695_ == 0)
{
lean_object* v___x_696_; lean_object* v___x_698_; 
lean_dec_ref(v_c_u2082_660_);
lean_dec(v_b_659_);
lean_dec_ref(v_c_u2081_658_);
v___x_696_ = lean_box(0);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 0, v___x_696_);
v___x_698_ = v___x_693_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_696_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
else
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
lean_inc(v_p_685_);
v___x_700_ = l_Lean_Grind_Linarith_Poly_mul(v_p_685_, v_b_659_);
v___x_701_ = lean_int_neg(v_a_656_);
lean_inc(v_p_686_);
v___x_702_ = l_Lean_Grind_Linarith_Poly_mul(v_p_686_, v___x_701_);
v___x_703_ = l_Lean_Grind_Linarith_Poly_combine(v___x_700_, v___x_702_);
v___x_704_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v___x_704_, 0, v___x_701_);
lean_ctor_set(v___x_704_, 1, v_b_659_);
lean_ctor_set(v___x_704_, 2, v_c_u2081_658_);
lean_ctor_set(v___x_704_, 3, v_c_u2082_660_);
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_703_);
lean_ctor_set(v___x_705_, 1, v___x_704_);
v___x_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 0, v___x_706_);
v___x_708_ = v___x_693_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_706_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
}
else
{
lean_object* v_a_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_718_; 
lean_dec_ref(v_c_u2082_660_);
lean_dec(v_b_659_);
lean_dec_ref(v_c_u2081_658_);
v_a_711_ = lean_ctor_get(v___x_690_, 0);
v_isSharedCheck_718_ = !lean_is_exclusive(v___x_690_);
if (v_isSharedCheck_718_ == 0)
{
v___x_713_ = v___x_690_;
v_isShared_714_ = v_isSharedCheck_718_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_a_711_);
lean_dec(v___x_690_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_718_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_716_; 
if (v_isShared_714_ == 0)
{
v___x_716_ = v___x_713_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_a_711_);
v___x_716_ = v_reuseFailAlloc_717_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
return v___x_716_;
}
}
}
}
else
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_719_ = lean_int_neg(v_b_659_);
lean_dec(v_b_659_);
v___x_720_ = lean_int_ediv(v___x_719_, v_a_656_);
lean_dec(v___x_719_);
lean_inc(v_p_685_);
v___x_721_ = l_Lean_Grind_Linarith_Poly_mul(v_p_685_, v___x_720_);
lean_inc(v_p_686_);
v___x_722_ = l_Lean_Grind_Linarith_Poly_combine(v___x_721_, v_p_686_);
v___x_723_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_723_, 0, v___x_720_);
lean_ctor_set(v___x_723_, 1, v_c_u2081_658_);
lean_ctor_set(v___x_723_, 2, v_c_u2082_660_);
v___x_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_722_);
lean_ctor_set(v___x_724_, 1, v___x_723_);
v___x_725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_725_, 0, v___x_724_);
v___x_726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
return v___x_726_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___boxed(lean_object** _args){
lean_object* v_a_781_ = _args[0];
lean_object* v_x_782_ = _args[1];
lean_object* v_c_u2081_783_ = _args[2];
lean_object* v_b_784_ = _args[3];
lean_object* v_c_u2082_785_ = _args[4];
lean_object* v_a_786_ = _args[5];
lean_object* v_a_787_ = _args[6];
lean_object* v_a_788_ = _args[7];
lean_object* v_a_789_ = _args[8];
lean_object* v_a_790_ = _args[9];
lean_object* v_a_791_ = _args[10];
lean_object* v_a_792_ = _args[11];
lean_object* v_a_793_ = _args[12];
lean_object* v_a_794_ = _args[13];
lean_object* v_a_795_ = _args[14];
lean_object* v_a_796_ = _args[15];
lean_object* v_a_797_ = _args[16];
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v_a_781_, v_x_782_, v_c_u2081_783_, v_b_784_, v_c_u2082_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_);
lean_dec(v_a_796_);
lean_dec_ref(v_a_795_);
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
lean_dec(v_a_792_);
lean_dec_ref(v_a_791_);
lean_dec(v_a_790_);
lean_dec_ref(v_a_789_);
lean_dec(v_a_788_);
lean_dec(v_a_787_);
lean_dec(v_a_786_);
lean_dec(v_x_782_);
lean_dec(v_a_781_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(lean_object* v_a_799_, lean_object* v_b_800_, lean_object* v_a_801_, lean_object* v_a_802_){
_start:
{
lean_object* v___x_804_; 
v___x_804_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_a_799_, v_a_801_, v_a_802_);
if (lean_obj_tag(v___x_804_) == 0)
{
lean_object* v_a_805_; 
v_a_805_ = lean_ctor_get(v___x_804_, 0);
if (lean_obj_tag(v_a_805_) == 0)
{
return v___x_804_;
}
else
{
lean_object* v_val_806_; lean_object* v___x_807_; 
lean_inc_ref(v_a_805_);
lean_dec_ref_known(v___x_804_, 1);
v_val_806_ = lean_ctor_get(v_a_805_, 0);
v___x_807_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_b_800_, v_a_801_, v_a_802_);
if (lean_obj_tag(v___x_807_) == 0)
{
lean_object* v_a_808_; 
v_a_808_ = lean_ctor_get(v___x_807_, 0);
if (lean_obj_tag(v_a_808_) == 0)
{
lean_dec_ref_known(v_a_805_, 1);
return v___x_807_;
}
else
{
lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_821_; 
lean_inc_ref(v_a_808_);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_807_);
if (v_isSharedCheck_821_ == 0)
{
lean_object* v_unused_822_; 
v_unused_822_ = lean_ctor_get(v___x_807_, 0);
lean_dec(v_unused_822_);
v___x_810_ = v___x_807_;
v_isShared_811_ = v_isSharedCheck_821_;
goto v_resetjp_809_;
}
else
{
lean_dec(v___x_807_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_821_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v_val_812_; uint8_t v___x_813_; 
v_val_812_ = lean_ctor_get(v_a_808_, 0);
lean_inc(v_val_812_);
lean_dec_ref_known(v_a_808_, 1);
v___x_813_ = lean_nat_dec_eq(v_val_806_, v_val_812_);
lean_dec(v_val_812_);
if (v___x_813_ == 0)
{
lean_object* v___x_814_; lean_object* v___x_816_; 
lean_dec_ref_known(v_a_805_, 1);
v___x_814_ = lean_box(0);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v___x_814_);
v___x_816_ = v___x_810_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_814_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
else
{
lean_object* v___x_819_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v_a_805_);
v___x_819_ = v___x_810_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_a_805_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_a_805_, 1);
return v___x_807_;
}
}
}
else
{
return v___x_804_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg___boxed(lean_object* v_a_823_, lean_object* v_b_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_res_828_; 
v_res_828_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_823_, v_b_824_, v_a_825_, v_a_826_);
lean_dec_ref(v_a_826_);
lean_dec(v_a_825_);
lean_dec_ref(v_b_824_);
lean_dec_ref(v_a_823_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(lean_object* v_a_829_, lean_object* v_b_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_829_, v_b_830_, v_a_831_, v_a_839_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___boxed(lean_object* v_a_843_, lean_object* v_b_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(v_a_843_, v_b_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
lean_dec(v_a_854_);
lean_dec_ref(v_a_853_);
lean_dec(v_a_852_);
lean_dec_ref(v_a_851_);
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
lean_dec(v_a_846_);
lean_dec(v_a_845_);
lean_dec_ref(v_b_844_);
lean_dec_ref(v_a_843_);
return v_res_856_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0(void){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_857_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_858_ = lean_int_neg(v___x_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(lean_object* v_a_859_, lean_object* v_b_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_){
_start:
{
uint8_t v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_873_ = 0;
v___x_874_ = lean_box(v___x_873_);
lean_inc_ref(v_a_859_);
v___x_875_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_875_, 0, v_a_859_);
lean_closure_set(v___x_875_, 1, v___x_874_);
v___x_876_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_875_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_876_) == 0)
{
lean_object* v_a_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_1028_; 
v_a_877_ = lean_ctor_get(v___x_876_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_879_ = v___x_876_;
v_isShared_880_ = v_isSharedCheck_1028_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_a_877_);
lean_dec(v___x_876_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_1028_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
if (lean_obj_tag(v_a_877_) == 0)
{
lean_object* v___x_881_; lean_object* v___x_883_; 
lean_dec_ref(v_b_860_);
lean_dec_ref(v_a_859_);
v___x_881_ = lean_box(0);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 0, v___x_881_);
v___x_883_ = v___x_879_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v___x_881_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
return v___x_883_;
}
}
else
{
lean_object* v_val_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
lean_del_object(v___x_879_);
v_val_885_ = lean_ctor_get(v_a_877_, 0);
lean_inc(v_val_885_);
lean_dec_ref_known(v_a_877_, 1);
v___x_886_ = lean_box(v___x_873_);
lean_inc_ref(v_b_860_);
v___x_887_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_887_, 0, v_b_860_);
lean_closure_set(v___x_887_, 1, v___x_886_);
v___x_888_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_887_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_888_) == 0)
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_1019_; 
v_a_889_ = lean_ctor_get(v___x_888_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_891_ = v___x_888_;
v_isShared_892_ = v_isSharedCheck_1019_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_888_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_1019_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
if (lean_obj_tag(v_a_889_) == 0)
{
lean_object* v___x_893_; lean_object* v___x_895_; 
lean_dec(v_val_885_);
lean_dec_ref(v_b_860_);
lean_dec_ref(v_a_859_);
v___x_893_ = lean_box(0);
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 0, v___x_893_);
v___x_895_ = v___x_891_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_893_);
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
lean_object* v_val_897_; lean_object* v___x_898_; 
lean_del_object(v___x_891_);
v_val_897_ = lean_ctor_get(v_a_889_, 0);
lean_inc(v_val_897_);
lean_dec_ref_known(v_a_889_, 1);
v___x_898_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_859_, v_a_862_);
if (lean_obj_tag(v___x_898_) == 0)
{
lean_object* v_a_899_; lean_object* v___x_900_; 
v_a_899_ = lean_ctor_get(v___x_898_, 0);
lean_inc(v_a_899_);
lean_dec_ref_known(v___x_898_, 1);
v___x_900_ = l_Lean_Meta_Grind_getGeneration___redArg(v_b_860_, v_a_862_);
if (lean_obj_tag(v___x_900_) == 0)
{
lean_object* v_a_901_; lean_object* v___y_903_; uint8_t v___x_1002_; 
v_a_901_ = lean_ctor_get(v___x_900_, 0);
lean_inc(v_a_901_);
lean_dec_ref_known(v___x_900_, 1);
v___x_1002_ = lean_nat_dec_le(v_a_899_, v_a_901_);
if (v___x_1002_ == 0)
{
lean_dec(v_a_901_);
v___y_903_ = v_a_899_;
goto v___jp_902_;
}
else
{
lean_dec(v_a_899_);
v___y_903_ = v_a_901_;
goto v___jp_902_;
}
v___jp_902_:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
lean_inc(v_val_897_);
lean_inc(v_val_885_);
v___x_904_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_904_, 0, v_val_885_);
lean_ctor_set(v___x_904_, 1, v_val_897_);
v___x_905_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_904_);
v___x_906_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_906_, 0, v_a_859_);
lean_ctor_set(v___x_906_, 1, v_b_860_);
lean_ctor_set(v___x_906_, 2, v_val_885_);
lean_ctor_set(v___x_906_, 3, v_val_897_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_905_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___x_908_ = l_Lean_Meta_Grind_Arith_Linear_RingEqCnstr_cleanupDenominators(v___x_907_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_908_) == 0)
{
lean_object* v_a_909_; lean_object* v_p_910_; lean_object* v___x_911_; 
v_a_909_ = lean_ctor_get(v___x_908_, 0);
lean_inc(v_a_909_);
lean_dec_ref_known(v___x_908_, 1);
v_p_910_ = lean_ctor_get(v_a_909_, 0);
lean_inc(v___y_903_);
lean_inc_ref(v_p_910_);
v___x_911_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_910_, v___y_903_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_911_) == 0)
{
lean_object* v_a_912_; lean_object* v___x_913_; 
v_a_912_ = lean_ctor_get(v___x_911_, 0);
lean_inc(v_a_912_);
lean_dec_ref_known(v___x_911_, 1);
v___x_913_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_912_, v___x_873_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_913_) == 0)
{
lean_object* v_a_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_977_; 
v_a_914_ = lean_ctor_get(v___x_913_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_977_ == 0)
{
v___x_916_ = v___x_913_;
v_isShared_917_ = v_isSharedCheck_977_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_a_914_);
lean_dec(v___x_913_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_977_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
if (lean_obj_tag(v_a_914_) == 0)
{
lean_object* v___x_918_; lean_object* v___x_920_; 
lean_dec(v_a_909_);
lean_dec(v___y_903_);
v___x_918_ = lean_box(0);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 0, v___x_918_);
v___x_920_ = v___x_916_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_918_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
else
{
lean_object* v_val_922_; lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v_val_922_ = lean_ctor_get(v_a_914_, 0);
lean_inc_n(v_val_922_, 2);
lean_dec_ref_known(v_a_914_, 1);
v___x_923_ = l_Lean_Grind_Linarith_Expr_norm(v_val_922_);
v___x_924_ = lean_box(0);
v___x_925_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
lean_del_object(v___x_916_);
lean_inc(v_a_909_);
v___x_926_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_926_, 0, v_a_909_);
lean_ctor_set(v___x_926_, 1, v_val_922_);
lean_inc(v___x_923_);
v___x_927_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_927_, 0, v___x_923_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
lean_ctor_set_uint8(v___x_927_, sizeof(void*)*2, v___x_873_);
v___x_928_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_927_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_928_) == 0)
{
lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_971_; 
v_isSharedCheck_971_ = !lean_is_exclusive(v___x_928_);
if (v_isSharedCheck_971_ == 0)
{
lean_object* v_unused_972_; 
v_unused_972_ = lean_ctor_get(v___x_928_, 0);
lean_dec(v_unused_972_);
v___x_930_ = v___x_928_;
v_isShared_931_ = v_isSharedCheck_971_;
goto v_resetjp_929_;
}
else
{
lean_dec(v___x_928_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_971_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_932_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
lean_inc_ref(v_p_910_);
v___x_933_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_932_, v_p_910_);
if (v_isShared_931_ == 0)
{
lean_ctor_set_tag(v___x_930_, 1);
lean_ctor_set(v___x_930_, 0, v_a_909_);
v___x_935_ = v___x_930_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_a_909_);
v___x_935_ = v_reuseFailAlloc_970_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
lean_inc_ref(v___x_933_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_933_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v___x_937_ = l_Lean_Grind_Linarith_Poly_mul(v___x_923_, v___x_932_);
v___x_938_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v___x_933_, v___y_903_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_938_) == 0)
{
lean_object* v_a_939_; lean_object* v___x_940_; 
v_a_939_ = lean_ctor_get(v___x_938_, 0);
lean_inc(v_a_939_);
lean_dec_ref_known(v___x_938_, 1);
v___x_940_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_939_, v___x_873_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
if (lean_obj_tag(v___x_940_) == 0)
{
lean_object* v_a_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_953_; 
v_a_941_ = lean_ctor_get(v___x_940_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_940_);
if (v_isSharedCheck_953_ == 0)
{
v___x_943_ = v___x_940_;
v_isShared_944_ = v_isSharedCheck_953_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_a_941_);
lean_dec(v___x_940_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_953_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
if (lean_obj_tag(v_a_941_) == 0)
{
lean_object* v___x_945_; lean_object* v___x_947_; 
lean_dec(v___x_937_);
lean_dec_ref_known(v___x_936_, 2);
v___x_945_ = lean_box(0);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 0, v___x_945_);
v___x_947_ = v___x_943_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_945_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
return v___x_947_;
}
}
else
{
lean_object* v_val_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
lean_del_object(v___x_943_);
v_val_949_ = lean_ctor_get(v_a_941_, 0);
lean_inc(v_val_949_);
lean_dec_ref_known(v_a_941_, 1);
v___x_950_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_950_, 0, v___x_936_);
lean_ctor_set(v___x_950_, 1, v_val_949_);
v___x_951_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_951_, 0, v___x_937_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
lean_ctor_set_uint8(v___x_951_, sizeof(void*)*2, v___x_873_);
v___x_952_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_951_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
return v___x_952_;
}
}
}
else
{
lean_object* v_a_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_961_; 
lean_dec(v___x_937_);
lean_dec_ref_known(v___x_936_, 2);
v_a_954_ = lean_ctor_get(v___x_940_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v___x_940_);
if (v_isSharedCheck_961_ == 0)
{
v___x_956_ = v___x_940_;
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_a_954_);
lean_dec(v___x_940_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___x_959_; 
if (v_isShared_957_ == 0)
{
v___x_959_ = v___x_956_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_a_954_);
v___x_959_ = v_reuseFailAlloc_960_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
return v___x_959_;
}
}
}
}
else
{
lean_object* v_a_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_969_; 
lean_dec(v___x_937_);
lean_dec_ref_known(v___x_936_, 2);
v_a_962_ = lean_ctor_get(v___x_938_, 0);
v_isSharedCheck_969_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_969_ == 0)
{
v___x_964_ = v___x_938_;
v_isShared_965_ = v_isSharedCheck_969_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_a_962_);
lean_dec(v___x_938_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_969_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v___x_967_; 
if (v_isShared_965_ == 0)
{
v___x_967_ = v___x_964_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_a_962_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
}
}
}
else
{
lean_dec(v___x_923_);
lean_dec(v_a_909_);
lean_dec(v___y_903_);
return v___x_928_;
}
}
else
{
lean_object* v___x_973_; lean_object* v___x_975_; 
lean_dec(v___x_923_);
lean_dec(v_val_922_);
lean_dec(v_a_909_);
lean_dec(v___y_903_);
v___x_973_ = lean_box(0);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 0, v___x_973_);
v___x_975_ = v___x_916_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_973_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
}
else
{
lean_object* v_a_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_985_; 
lean_dec(v_a_909_);
lean_dec(v___y_903_);
v_a_978_ = lean_ctor_get(v___x_913_, 0);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_985_ == 0)
{
v___x_980_ = v___x_913_;
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_a_978_);
lean_dec(v___x_913_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_983_; 
if (v_isShared_981_ == 0)
{
v___x_983_ = v___x_980_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_a_978_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
else
{
lean_object* v_a_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_993_; 
lean_dec(v_a_909_);
lean_dec(v___y_903_);
v_a_986_ = lean_ctor_get(v___x_911_, 0);
v_isSharedCheck_993_ = !lean_is_exclusive(v___x_911_);
if (v_isSharedCheck_993_ == 0)
{
v___x_988_ = v___x_911_;
v_isShared_989_ = v_isSharedCheck_993_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_a_986_);
lean_dec(v___x_911_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_993_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_991_; 
if (v_isShared_989_ == 0)
{
v___x_991_ = v___x_988_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v_a_986_);
v___x_991_ = v_reuseFailAlloc_992_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
return v___x_991_;
}
}
}
}
else
{
lean_object* v_a_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1001_; 
lean_dec(v___y_903_);
v_a_994_ = lean_ctor_get(v___x_908_, 0);
v_isSharedCheck_1001_ = !lean_is_exclusive(v___x_908_);
if (v_isSharedCheck_1001_ == 0)
{
v___x_996_ = v___x_908_;
v_isShared_997_ = v_isSharedCheck_1001_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_a_994_);
lean_dec(v___x_908_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1001_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v___x_999_; 
if (v_isShared_997_ == 0)
{
v___x_999_ = v___x_996_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_a_994_);
v___x_999_ = v_reuseFailAlloc_1000_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
return v___x_999_;
}
}
}
}
}
else
{
lean_object* v_a_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1010_; 
lean_dec(v_a_899_);
lean_dec(v_val_897_);
lean_dec(v_val_885_);
lean_dec_ref(v_b_860_);
lean_dec_ref(v_a_859_);
v_a_1003_ = lean_ctor_get(v___x_900_, 0);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_900_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_1005_ = v___x_900_;
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_a_1003_);
lean_dec(v___x_900_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___x_1008_; 
if (v_isShared_1006_ == 0)
{
v___x_1008_ = v___x_1005_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_a_1003_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
}
else
{
lean_object* v_a_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1018_; 
lean_dec(v_val_897_);
lean_dec(v_val_885_);
lean_dec_ref(v_b_860_);
lean_dec_ref(v_a_859_);
v_a_1011_ = lean_ctor_get(v___x_898_, 0);
v_isSharedCheck_1018_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_1013_ = v___x_898_;
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_a_1011_);
lean_dec(v___x_898_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1016_; 
if (v_isShared_1014_ == 0)
{
v___x_1016_ = v___x_1013_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_a_1011_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
}
}
}
}
else
{
lean_object* v_a_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1027_; 
lean_dec(v_val_885_);
lean_dec_ref(v_b_860_);
lean_dec_ref(v_a_859_);
v_a_1020_ = lean_ctor_get(v___x_888_, 0);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1022_ = v___x_888_;
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_a_1020_);
lean_dec(v___x_888_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1025_; 
if (v_isShared_1023_ == 0)
{
v___x_1025_ = v___x_1022_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_a_1020_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
}
}
}
}
else
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1036_; 
lean_dec_ref(v_b_860_);
lean_dec_ref(v_a_859_);
v_a_1029_ = lean_ctor_get(v___x_876_, 0);
v_isSharedCheck_1036_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1031_ = v___x_876_;
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_876_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1034_; 
if (v_isShared_1032_ == 0)
{
v___x_1034_ = v___x_1031_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v_a_1029_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
return v___x_1034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___boxed(lean_object* v_a_1037_, lean_object* v_b_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_){
_start:
{
lean_object* v_res_1051_; 
v_res_1051_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(v_a_1037_, v_b_1038_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
lean_dec(v_a_1049_);
lean_dec_ref(v_a_1048_);
lean_dec(v_a_1047_);
lean_dec_ref(v_a_1046_);
lean_dec(v_a_1045_);
lean_dec_ref(v_a_1044_);
lean_dec(v_a_1043_);
lean_dec_ref(v_a_1042_);
lean_dec(v_a_1041_);
lean_dec(v_a_1040_);
lean_dec(v_a_1039_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(lean_object* v_a_1052_, lean_object* v_b_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_){
_start:
{
uint8_t v___x_1066_; lean_object* v___x_1067_; 
v___x_1066_ = 0;
lean_inc_ref(v_a_1052_);
v___x_1067_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_1052_, v___x_1066_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_);
if (lean_obj_tag(v___x_1067_) == 0)
{
lean_object* v_a_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1112_; 
v_a_1068_ = lean_ctor_get(v___x_1067_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1067_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1070_ = v___x_1067_;
v_isShared_1071_ = v_isSharedCheck_1112_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_a_1068_);
lean_dec(v___x_1067_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1112_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
if (lean_obj_tag(v_a_1068_) == 0)
{
lean_object* v___x_1072_; lean_object* v___x_1074_; 
lean_dec_ref(v_b_1053_);
lean_dec_ref(v_a_1052_);
v___x_1072_ = lean_box(0);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 0, v___x_1072_);
v___x_1074_ = v___x_1070_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_1072_);
v___x_1074_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
return v___x_1074_;
}
}
else
{
lean_object* v_val_1076_; lean_object* v___x_1077_; 
lean_del_object(v___x_1070_);
v_val_1076_ = lean_ctor_get(v_a_1068_, 0);
lean_inc(v_val_1076_);
lean_dec_ref_known(v_a_1068_, 1);
lean_inc_ref(v_b_1053_);
v___x_1077_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_1053_, v___x_1066_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_);
if (lean_obj_tag(v___x_1077_) == 0)
{
lean_object* v_a_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1103_; 
v_a_1078_ = lean_ctor_get(v___x_1077_, 0);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1077_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1080_ = v___x_1077_;
v_isShared_1081_ = v_isSharedCheck_1103_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_a_1078_);
lean_dec(v___x_1077_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1103_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
if (lean_obj_tag(v_a_1078_) == 0)
{
lean_object* v___x_1082_; lean_object* v___x_1084_; 
lean_dec(v_val_1076_);
lean_dec_ref(v_b_1053_);
lean_dec_ref(v_a_1052_);
v___x_1082_ = lean_box(0);
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 0, v___x_1082_);
v___x_1084_ = v___x_1080_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v___x_1082_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
return v___x_1084_;
}
}
else
{
lean_object* v_val_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; uint8_t v___x_1090_; 
v_val_1086_ = lean_ctor_get(v_a_1078_, 0);
lean_inc_n(v_val_1086_, 2);
lean_dec_ref_known(v_a_1078_, 1);
lean_inc(v_val_1076_);
v___x_1087_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1087_, 0, v_val_1076_);
lean_ctor_set(v___x_1087_, 1, v_val_1086_);
v___x_1088_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1087_);
v___x_1089_ = lean_box(0);
v___x_1090_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_1088_, v___x_1089_);
if (v___x_1090_ == 0)
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
lean_del_object(v___x_1080_);
lean_inc(v_val_1086_);
lean_inc(v_val_1076_);
lean_inc_ref(v_b_1053_);
lean_inc_ref(v_a_1052_);
v___x_1091_ = lean_alloc_ctor(10, 4, 0);
lean_ctor_set(v___x_1091_, 0, v_a_1052_);
lean_ctor_set(v___x_1091_, 1, v_b_1053_);
lean_ctor_set(v___x_1091_, 2, v_val_1076_);
lean_ctor_set(v___x_1091_, 3, v_val_1086_);
lean_inc(v___x_1088_);
v___x_1092_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1092_, 0, v___x_1088_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
lean_ctor_set_uint8(v___x_1092_, sizeof(void*)*2, v___x_1066_);
v___x_1093_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1092_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_);
if (lean_obj_tag(v___x_1093_) == 0)
{
lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
lean_dec_ref_known(v___x_1093_, 1);
v___x_1094_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_1095_ = l_Lean_Grind_Linarith_Poly_mul(v___x_1088_, v___x_1094_);
v___x_1096_ = lean_alloc_ctor(10, 4, 0);
lean_ctor_set(v___x_1096_, 0, v_b_1053_);
lean_ctor_set(v___x_1096_, 1, v_a_1052_);
lean_ctor_set(v___x_1096_, 2, v_val_1086_);
lean_ctor_set(v___x_1096_, 3, v_val_1076_);
v___x_1097_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1097_, 0, v___x_1095_);
lean_ctor_set(v___x_1097_, 1, v___x_1096_);
lean_ctor_set_uint8(v___x_1097_, sizeof(void*)*2, v___x_1066_);
v___x_1098_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1097_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_);
return v___x_1098_;
}
else
{
lean_dec(v___x_1088_);
lean_dec(v_val_1086_);
lean_dec(v_val_1076_);
lean_dec_ref(v_b_1053_);
lean_dec_ref(v_a_1052_);
return v___x_1093_;
}
}
else
{
lean_object* v___x_1099_; lean_object* v___x_1101_; 
lean_dec(v___x_1088_);
lean_dec(v_val_1086_);
lean_dec(v_val_1076_);
lean_dec_ref(v_b_1053_);
lean_dec_ref(v_a_1052_);
v___x_1099_ = lean_box(0);
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 0, v___x_1099_);
v___x_1101_ = v___x_1080_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1099_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
}
}
else
{
lean_object* v_a_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1111_; 
lean_dec(v_val_1076_);
lean_dec_ref(v_b_1053_);
lean_dec_ref(v_a_1052_);
v_a_1104_ = lean_ctor_get(v___x_1077_, 0);
v_isSharedCheck_1111_ = !lean_is_exclusive(v___x_1077_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_1106_ = v___x_1077_;
v_isShared_1107_ = v_isSharedCheck_1111_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_a_1104_);
lean_dec(v___x_1077_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1111_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1109_; 
if (v_isShared_1107_ == 0)
{
v___x_1109_ = v___x_1106_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v_a_1104_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
}
}
}
}
else
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
lean_dec_ref(v_b_1053_);
lean_dec_ref(v_a_1052_);
v_a_1113_ = lean_ctor_get(v___x_1067_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1067_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1067_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1067_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27___boxed(lean_object* v_a_1121_, lean_object* v_b_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(v_a_1121_, v_b_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_);
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
lean_dec_ref(v_a_1128_);
lean_dec(v_a_1127_);
lean_dec_ref(v_a_1126_);
lean_dec(v_a_1125_);
lean_dec(v_a_1124_);
lean_dec(v_a_1123_);
return v_res_1135_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1136_; 
v___x_1136_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(lean_object* v_msg_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v___x_1150_; lean_object* v___f_1151_; lean_object* v___x_2796__overap_1152_; lean_object* v___x_1153_; 
v___x_1150_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0);
v___f_1151_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1151_, 0, v___x_1150_);
v___x_2796__overap_1152_ = lean_panic_fn_borrowed(v___f_1151_, v_msg_1137_);
lean_dec_ref(v___f_1151_);
lean_inc(v___y_1148_);
lean_inc_ref(v___y_1147_);
lean_inc(v___y_1146_);
lean_inc_ref(v___y_1145_);
lean_inc(v___y_1144_);
lean_inc_ref(v___y_1143_);
lean_inc(v___y_1142_);
lean_inc_ref(v___y_1141_);
lean_inc(v___y_1140_);
lean_inc(v___y_1139_);
lean_inc(v___y_1138_);
v___x_1153_ = lean_apply_12(v___x_2796__overap_1152_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, lean_box(0));
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___boxed(lean_object* v_msg_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(v_msg_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec(v___y_1155_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__1(lean_object* v_a_1168_){
_start:
{
lean_object* v___x_1169_; 
v___x_1169_ = lean_nat_to_int(v_a_1168_);
return v___x_1169_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3(void){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1173_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__2));
v___x_1174_ = lean_unsigned_to_nat(42u);
v___x_1175_ = lean_unsigned_to_nat(87u);
v___x_1176_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__1));
v___x_1177_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__0));
v___x_1178_ = l_mkPanicMessageWithDecl(v___x_1177_, v___x_1176_, v___x_1175_, v___x_1174_, v___x_1173_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(lean_object* v_c_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_){
_start:
{
lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v_c_1195_; lean_object* v_c_1201_; lean_object* v_p_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; lean_object* v___y_1205_; lean_object* v___y_1206_; lean_object* v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___x_1238_; 
v___x_1238_ = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_);
if (lean_obj_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; uint8_t v___x_1240_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_a_1239_);
lean_dec_ref_known(v___x_1238_, 1);
v___x_1240_ = lean_unbox(v_a_1239_);
lean_dec(v_a_1239_);
if (v___x_1240_ == 0)
{
lean_object* v_p_1241_; 
v_p_1241_ = lean_ctor_get(v_c_1179_, 0);
lean_inc(v_p_1241_);
v_c_1201_ = v_c_1179_;
v_p_1202_ = v_p_1241_;
v___y_1203_ = v_a_1180_;
v___y_1204_ = v_a_1181_;
v___y_1205_ = v_a_1182_;
v___y_1206_ = v_a_1183_;
v___y_1207_ = v_a_1184_;
v___y_1208_ = v_a_1185_;
v___y_1209_ = v_a_1186_;
v___y_1210_ = v_a_1187_;
v___y_1211_ = v_a_1188_;
v___y_1212_ = v_a_1189_;
v___y_1213_ = v_a_1190_;
goto v___jp_1200_;
}
else
{
lean_object* v_p_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; uint8_t v___x_1245_; 
v_p_1242_ = lean_ctor_get(v_c_1179_, 0);
v___x_1243_ = l_Lean_Grind_Linarith_Poly_gcdCoeffs(v_p_1242_);
v___x_1244_ = lean_unsigned_to_nat(1u);
v___x_1245_ = lean_nat_dec_eq(v___x_1243_, v___x_1244_);
if (v___x_1245_ == 0)
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
lean_inc(v___x_1243_);
v___x_1246_ = lean_nat_to_int(v___x_1243_);
lean_inc(v_p_1242_);
v___x_1247_ = l_Lean_Grind_Linarith_Poly_div(v_p_1242_, v___x_1246_);
lean_dec(v___x_1246_);
v___x_1248_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1243_);
lean_ctor_set(v___x_1248_, 1, v_c_1179_);
lean_inc(v___x_1247_);
v___x_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1247_);
lean_ctor_set(v___x_1249_, 1, v___x_1248_);
v_c_1201_ = v___x_1249_;
v_p_1202_ = v___x_1247_;
v___y_1203_ = v_a_1180_;
v___y_1204_ = v_a_1181_;
v___y_1205_ = v_a_1182_;
v___y_1206_ = v_a_1183_;
v___y_1207_ = v_a_1184_;
v___y_1208_ = v_a_1185_;
v___y_1209_ = v_a_1186_;
v___y_1210_ = v_a_1187_;
v___y_1211_ = v_a_1188_;
v___y_1212_ = v_a_1189_;
v___y_1213_ = v_a_1190_;
goto v___jp_1200_;
}
else
{
lean_inc(v_p_1242_);
lean_dec(v___x_1243_);
v_c_1201_ = v_c_1179_;
v_p_1202_ = v_p_1242_;
v___y_1203_ = v_a_1180_;
v___y_1204_ = v_a_1181_;
v___y_1205_ = v_a_1182_;
v___y_1206_ = v_a_1183_;
v___y_1207_ = v_a_1184_;
v___y_1208_ = v_a_1185_;
v___y_1209_ = v_a_1186_;
v___y_1210_ = v_a_1187_;
v___y_1211_ = v_a_1188_;
v___y_1212_ = v_a_1189_;
v___y_1213_ = v_a_1190_;
goto v___jp_1200_;
}
}
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1257_; 
lean_dec_ref(v_c_1179_);
v_a_1250_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1252_ = v___x_1238_;
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_dec(v___x_1238_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1255_; 
if (v_isShared_1253_ == 0)
{
v___x_1255_ = v___x_1252_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_a_1250_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
}
v___jp_1192_:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1196_ = lean_nat_abs(v___y_1193_);
lean_dec(v___y_1193_);
v___x_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___y_1194_);
lean_ctor_set(v___x_1197_, 1, v_c_1195_);
v___x_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1196_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
v___x_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
return v___x_1199_;
}
v___jp_1200_:
{
lean_object* v___x_1214_; 
lean_inc(v_p_1202_);
v___x_1214_ = l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(v_p_1202_);
if (lean_obj_tag(v___x_1214_) == 0)
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
lean_dec(v_p_1202_);
lean_dec_ref(v_c_1201_);
v___x_1215_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3);
v___x_1216_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(v___x_1215_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
return v___x_1216_;
}
else
{
lean_object* v_val_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1237_; 
v_val_1217_ = lean_ctor_get(v___x_1214_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1219_ = v___x_1214_;
v_isShared_1220_ = v_isSharedCheck_1237_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_val_1217_);
lean_dec(v___x_1214_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1237_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v_fst_1221_; lean_object* v_snd_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1236_; 
v_fst_1221_ = lean_ctor_get(v_val_1217_, 0);
v_snd_1222_ = lean_ctor_get(v_val_1217_, 1);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_val_1217_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1224_ = v_val_1217_;
v_isShared_1225_ = v_isSharedCheck_1236_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_snd_1222_);
lean_inc(v_fst_1221_);
lean_dec(v_val_1217_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1236_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1226_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_1227_ = lean_int_dec_lt(v_fst_1221_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_del_object(v___x_1224_);
lean_del_object(v___x_1219_);
lean_dec(v_p_1202_);
v___y_1193_ = v_fst_1221_;
v___y_1194_ = v_snd_1222_;
v_c_1195_ = v_c_1201_;
goto v___jp_1192_;
}
else
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1231_; 
v___x_1228_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_1229_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1202_, v___x_1228_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set_tag(v___x_1219_, 3);
lean_ctor_set(v___x_1219_, 0, v_c_1201_);
v___x_1231_ = v___x_1219_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_c_1201_);
v___x_1231_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
lean_object* v___x_1233_; 
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 1, v___x_1231_);
lean_ctor_set(v___x_1224_, 0, v___x_1229_);
v___x_1233_ = v___x_1224_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___x_1229_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v___x_1231_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
v___y_1193_ = v_fst_1221_;
v___y_1194_ = v_snd_1222_;
v_c_1195_ = v___x_1233_;
goto v___jp_1192_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___boxed(lean_object* v_c_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(v_c_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_);
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
lean_dec(v_a_1265_);
lean_dec_ref(v_a_1264_);
lean_dec(v_a_1263_);
lean_dec_ref(v_a_1262_);
lean_dec(v_a_1261_);
lean_dec(v_a_1260_);
lean_dec(v_a_1259_);
return v_res_1271_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1277_ = l_Lean_maxRecDepthErrorMessage;
v___x_1278_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1277_);
return v___x_1278_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1279_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3);
v___x_1280_ = l_Lean_MessageData_ofFormat(v___x_1279_);
return v___x_1280_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1281_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4);
v___x_1282_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2));
v___x_1283_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v___x_1281_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(lean_object* v_ref_1284_){
_start:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1286_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5);
v___x_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1287_, 0, v_ref_1284_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
v___x_1288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1287_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___boxed(lean_object* v_ref_1289_, lean_object* v___y_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(lean_object* v_00_u03b1_1292_, lean_object* v_ref_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_1293_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___boxed(lean_object* v_00_u03b1_1307_, lean_object* v_ref_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(v_00_u03b1_1307_, v_ref_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec(v___y_1309_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(lean_object* v_c_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_){
_start:
{
lean_object* v___y_1336_; lean_object* v___y_1337_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v_toCold_1353_; lean_object* v_p_1354_; lean_object* v_currRecDepth_1355_; lean_object* v_ref_1356_; uint16_t v_optionFlags_1357_; uint8_t v_suppressElabErrors_1358_; uint8_t v_checkDeprecated_1359_; uint8_t v_isRecordingDeps_1360_; lean_object* v_options_1361_; lean_object* v_maxRecDepth_1362_; lean_object* v_inheritedTraceOptions_1363_; lean_object* v___x_1457_; uint8_t v___x_1458_; 
v_toCold_1353_ = lean_ctor_get(v_a_1332_, 0);
lean_inc_ref(v_toCold_1353_);
v_p_1354_ = lean_ctor_get(v_c_1322_, 0);
v_currRecDepth_1355_ = lean_ctor_get(v_a_1332_, 1);
lean_inc(v_currRecDepth_1355_);
v_ref_1356_ = lean_ctor_get(v_a_1332_, 2);
lean_inc(v_ref_1356_);
v_optionFlags_1357_ = lean_ctor_get_uint16(v_a_1332_, sizeof(void*)*3);
v_suppressElabErrors_1358_ = lean_ctor_get_uint8(v_a_1332_, sizeof(void*)*3 + 2);
v_checkDeprecated_1359_ = lean_ctor_get_uint8(v_a_1332_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1360_ = lean_ctor_get_uint8(v_a_1332_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_1332_);
v_options_1361_ = lean_ctor_get(v_toCold_1353_, 2);
lean_inc_ref(v_options_1361_);
v_maxRecDepth_1362_ = lean_ctor_get(v_toCold_1353_, 3);
v_inheritedTraceOptions_1363_ = lean_ctor_get(v_toCold_1353_, 11);
lean_inc_ref(v_inheritedTraceOptions_1363_);
v___x_1457_ = lean_unsigned_to_nat(0u);
v___x_1458_ = lean_nat_dec_eq(v_maxRecDepth_1362_, v___x_1457_);
if (v___x_1458_ == 0)
{
uint8_t v___x_1459_; 
v___x_1459_ = lean_nat_dec_eq(v_currRecDepth_1355_, v_maxRecDepth_1362_);
if (v___x_1459_ == 0)
{
goto v___jp_1364_;
}
else
{
lean_object* v___x_1460_; 
lean_dec_ref(v_inheritedTraceOptions_1363_);
lean_dec_ref(v_options_1361_);
lean_dec(v_currRecDepth_1355_);
lean_dec_ref(v_toCold_1353_);
lean_dec_ref(v_c_1322_);
v___x_1460_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_1356_);
return v___x_1460_;
}
}
else
{
goto v___jp_1364_;
}
v___jp_1335_:
{
lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1350_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_1350_, 0, v___y_1336_);
lean_ctor_set(v___x_1350_, 1, v___y_1338_);
lean_ctor_set(v___x_1350_, 2, v_c_1322_);
v___x_1351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___y_1337_);
lean_ctor_set(v___x_1351_, 1, v___x_1350_);
v_c_1322_ = v___x_1351_;
v_a_1323_ = v___y_1339_;
v_a_1324_ = v___y_1340_;
v_a_1325_ = v___y_1341_;
v_a_1326_ = v___y_1342_;
v_a_1327_ = v___y_1343_;
v_a_1328_ = v___y_1344_;
v_a_1329_ = v___y_1345_;
v_a_1330_ = v___y_1346_;
v_a_1331_ = v___y_1347_;
v_a_1332_ = v___y_1348_;
v_a_1333_ = v___y_1349_;
goto _start;
}
v___jp_1364_:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1365_ = lean_unsigned_to_nat(1u);
v___x_1366_ = lean_nat_add(v_currRecDepth_1355_, v___x_1365_);
lean_dec(v_currRecDepth_1355_);
v___x_1367_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1367_, 0, v_toCold_1353_);
lean_ctor_set(v___x_1367_, 1, v___x_1366_);
lean_ctor_set(v___x_1367_, 2, v_ref_1356_);
lean_ctor_set_uint16(v___x_1367_, sizeof(void*)*3, v_optionFlags_1357_);
lean_ctor_set_uint8(v___x_1367_, sizeof(void*)*3 + 2, v_suppressElabErrors_1358_);
lean_ctor_set_uint8(v___x_1367_, sizeof(void*)*3 + 3, v_checkDeprecated_1359_);
lean_ctor_set_uint8(v___x_1367_, sizeof(void*)*3 + 4, v_isRecordingDeps_1360_);
lean_inc(v_p_1354_);
v___x_1368_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(v_p_1354_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v___x_1367_, v_a_1333_);
if (lean_obj_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1448_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1371_ = v___x_1368_;
v_isShared_1372_ = v_isSharedCheck_1448_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_a_1369_);
lean_dec(v___x_1368_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1448_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
if (lean_obj_tag(v_a_1369_) == 0)
{
lean_object* v___x_1374_; 
lean_dec_ref_known(v___x_1367_, 3);
lean_dec_ref(v_inheritedTraceOptions_1363_);
lean_dec_ref(v_options_1361_);
if (v_isShared_1372_ == 0)
{
lean_ctor_set(v___x_1371_, 0, v_c_1322_);
v___x_1374_ = v___x_1371_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_c_1322_);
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
lean_object* v_val_1376_; lean_object* v_snd_1377_; uint8_t v_hasTrace_1378_; 
lean_del_object(v___x_1371_);
v_val_1376_ = lean_ctor_get(v_a_1369_, 0);
lean_inc(v_val_1376_);
lean_dec_ref_known(v_a_1369_, 1);
v_snd_1377_ = lean_ctor_get(v_val_1376_, 1);
lean_inc(v_snd_1377_);
v_hasTrace_1378_ = lean_ctor_get_uint8(v_options_1361_, sizeof(void*)*1);
if (v_hasTrace_1378_ == 0)
{
lean_object* v_fst_1379_; lean_object* v_fst_1380_; lean_object* v_snd_1381_; 
lean_dec_ref(v_inheritedTraceOptions_1363_);
lean_dec_ref(v_options_1361_);
v_fst_1379_ = lean_ctor_get(v_val_1376_, 0);
lean_inc(v_fst_1379_);
lean_dec(v_val_1376_);
v_fst_1380_ = lean_ctor_get(v_snd_1377_, 0);
lean_inc(v_fst_1380_);
v_snd_1381_ = lean_ctor_get(v_snd_1377_, 1);
lean_inc(v_snd_1381_);
lean_dec(v_snd_1377_);
v___y_1336_ = v_fst_1379_;
v___y_1337_ = v_snd_1381_;
v___y_1338_ = v_fst_1380_;
v___y_1339_ = v_a_1323_;
v___y_1340_ = v_a_1324_;
v___y_1341_ = v_a_1325_;
v___y_1342_ = v_a_1326_;
v___y_1343_ = v_a_1327_;
v___y_1344_ = v_a_1328_;
v___y_1345_ = v_a_1329_;
v___y_1346_ = v_a_1330_;
v___y_1347_ = v_a_1331_;
v___y_1348_ = v___x_1367_;
v___y_1349_ = v_a_1333_;
goto v___jp_1335_;
}
else
{
lean_object* v_fst_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1446_; 
v_fst_1382_ = lean_ctor_get(v_val_1376_, 0);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_val_1376_);
if (v_isSharedCheck_1446_ == 0)
{
lean_object* v_unused_1447_; 
v_unused_1447_ = lean_ctor_get(v_val_1376_, 1);
lean_dec(v_unused_1447_);
v___x_1384_ = v_val_1376_;
v_isShared_1385_ = v_isSharedCheck_1446_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_fst_1382_);
lean_dec(v_val_1376_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1446_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v_fst_1386_; lean_object* v_snd_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1445_; 
v_fst_1386_ = lean_ctor_get(v_snd_1377_, 0);
v_snd_1387_ = lean_ctor_get(v_snd_1377_, 1);
v_isSharedCheck_1445_ = !lean_is_exclusive(v_snd_1377_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1389_ = v_snd_1377_;
v_isShared_1390_ = v_isSharedCheck_1445_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_snd_1387_);
lean_inc(v_fst_1386_);
lean_dec(v_snd_1377_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1445_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; uint8_t v___x_1393_; 
v___x_1391_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_1392_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_1393_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1363_, v_options_1361_, v___x_1392_);
lean_dec_ref(v_options_1361_);
lean_dec_ref(v_inheritedTraceOptions_1363_);
if (v___x_1393_ == 0)
{
lean_del_object(v___x_1389_);
lean_del_object(v___x_1384_);
v___y_1336_ = v_fst_1382_;
v___y_1337_ = v_snd_1387_;
v___y_1338_ = v_fst_1386_;
v___y_1339_ = v_a_1323_;
v___y_1340_ = v_a_1324_;
v___y_1341_ = v_a_1325_;
v___y_1342_ = v_a_1326_;
v___y_1343_ = v_a_1327_;
v___y_1344_ = v_a_1328_;
v___y_1345_ = v_a_1329_;
v___y_1346_ = v_a_1330_;
v___y_1347_ = v_a_1331_;
v___y_1348_ = v___x_1367_;
v___y_1349_ = v_a_1333_;
goto v___jp_1335_;
}
else
{
lean_object* v___x_1394_; 
v___x_1394_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_1382_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v___x_1367_, v_a_1333_);
if (lean_obj_tag(v___x_1394_) == 0)
{
lean_object* v_a_1395_; lean_object* v___x_1396_; 
v_a_1395_ = lean_ctor_get(v___x_1394_, 0);
lean_inc(v_a_1395_);
lean_dec_ref_known(v___x_1394_, 1);
v___x_1396_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v___x_1367_, v_a_1333_);
if (lean_obj_tag(v___x_1396_) == 0)
{
lean_object* v_a_1397_; lean_object* v___x_1398_; 
v_a_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc(v_a_1397_);
lean_dec_ref_known(v___x_1396_, 1);
v___x_1398_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_fst_1386_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v___x_1367_, v_a_1333_);
if (lean_obj_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1403_; 
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1399_);
lean_dec_ref_known(v___x_1398_, 1);
v___x_1400_ = l_Lean_MessageData_ofExpr(v_a_1395_);
v___x_1401_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
if (v_isShared_1390_ == 0)
{
lean_ctor_set_tag(v___x_1389_, 7);
lean_ctor_set(v___x_1389_, 1, v___x_1401_);
lean_ctor_set(v___x_1389_, 0, v___x_1400_);
v___x_1403_ = v___x_1389_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v___x_1400_);
lean_ctor_set(v_reuseFailAlloc_1420_, 1, v___x_1401_);
v___x_1403_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
lean_object* v___x_1404_; lean_object* v___x_1406_; 
v___x_1404_ = l_Lean_MessageData_ofExpr(v_a_1397_);
if (v_isShared_1385_ == 0)
{
lean_ctor_set_tag(v___x_1384_, 7);
lean_ctor_set(v___x_1384_, 1, v___x_1404_);
lean_ctor_set(v___x_1384_, 0, v___x_1403_);
v___x_1406_ = v___x_1384_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1403_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v___x_1404_);
v___x_1406_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1407_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
lean_ctor_set(v___x_1407_, 1, v___x_1401_);
v___x_1408_ = l_Lean_MessageData_ofExpr(v_a_1399_);
v___x_1409_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1407_);
lean_ctor_set(v___x_1409_, 1, v___x_1408_);
v___x_1410_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_1391_, v___x_1409_, v_a_1330_, v_a_1331_, v___x_1367_, v_a_1333_);
if (lean_obj_tag(v___x_1410_) == 0)
{
lean_dec_ref_known(v___x_1410_, 1);
v___y_1336_ = v_fst_1382_;
v___y_1337_ = v_snd_1387_;
v___y_1338_ = v_fst_1386_;
v___y_1339_ = v_a_1323_;
v___y_1340_ = v_a_1324_;
v___y_1341_ = v_a_1325_;
v___y_1342_ = v_a_1326_;
v___y_1343_ = v_a_1327_;
v___y_1344_ = v_a_1328_;
v___y_1345_ = v_a_1329_;
v___y_1346_ = v_a_1330_;
v___y_1347_ = v_a_1331_;
v___y_1348_ = v___x_1367_;
v___y_1349_ = v_a_1333_;
goto v___jp_1335_;
}
else
{
lean_object* v_a_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1418_; 
lean_dec(v_snd_1387_);
lean_dec(v_fst_1386_);
lean_dec(v_fst_1382_);
lean_dec_ref_known(v___x_1367_, 3);
lean_dec_ref(v_c_1322_);
v_a_1411_ = lean_ctor_get(v___x_1410_, 0);
v_isSharedCheck_1418_ = !lean_is_exclusive(v___x_1410_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1413_ = v___x_1410_;
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_a_1411_);
lean_dec(v___x_1410_);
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
}
}
else
{
lean_object* v_a_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1428_; 
lean_dec(v_a_1397_);
lean_dec(v_a_1395_);
lean_del_object(v___x_1389_);
lean_dec(v_snd_1387_);
lean_dec(v_fst_1386_);
lean_del_object(v___x_1384_);
lean_dec(v_fst_1382_);
lean_dec_ref_known(v___x_1367_, 3);
lean_dec_ref(v_c_1322_);
v_a_1421_ = lean_ctor_get(v___x_1398_, 0);
v_isSharedCheck_1428_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1428_ == 0)
{
v___x_1423_ = v___x_1398_;
v_isShared_1424_ = v_isSharedCheck_1428_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_a_1421_);
lean_dec(v___x_1398_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1428_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1426_; 
if (v_isShared_1424_ == 0)
{
v___x_1426_ = v___x_1423_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v_a_1421_);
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
lean_dec(v_a_1395_);
lean_del_object(v___x_1389_);
lean_dec(v_snd_1387_);
lean_dec(v_fst_1386_);
lean_del_object(v___x_1384_);
lean_dec(v_fst_1382_);
lean_dec_ref_known(v___x_1367_, 3);
lean_dec_ref(v_c_1322_);
v_a_1429_ = lean_ctor_get(v___x_1396_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1431_ = v___x_1396_;
v_isShared_1432_ = v_isSharedCheck_1436_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_a_1429_);
lean_dec(v___x_1396_);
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
else
{
lean_object* v_a_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1444_; 
lean_del_object(v___x_1389_);
lean_dec(v_snd_1387_);
lean_dec(v_fst_1386_);
lean_del_object(v___x_1384_);
lean_dec(v_fst_1382_);
lean_dec_ref_known(v___x_1367_, 3);
lean_dec_ref(v_c_1322_);
v_a_1437_ = lean_ctor_get(v___x_1394_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1394_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1439_ = v___x_1394_;
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_a_1437_);
lean_dec(v___x_1394_);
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
}
}
}
}
}
else
{
lean_object* v_a_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1456_; 
lean_dec_ref_known(v___x_1367_, 3);
lean_dec_ref(v_inheritedTraceOptions_1363_);
lean_dec_ref(v_options_1361_);
lean_dec_ref(v_c_1322_);
v_a_1449_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1451_ = v___x_1368_;
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_a_1449_);
lean_dec(v___x_1368_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1454_; 
if (v_isShared_1452_ == 0)
{
v___x_1454_ = v___x_1451_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v_a_1449_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts___boxed(lean_object* v_c_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_){
_start:
{
lean_object* v_res_1474_; 
v_res_1474_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(v_c_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_);
lean_dec(v_a_1472_);
lean_dec(v_a_1470_);
lean_dec_ref(v_a_1469_);
lean_dec(v_a_1468_);
lean_dec_ref(v_a_1467_);
lean_dec(v_a_1466_);
lean_dec_ref(v_a_1465_);
lean_dec(v_a_1464_);
lean_dec(v_a_1463_);
lean_dec(v_a_1462_);
return v_res_1474_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_msg_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
lean_object* v_ref_1481_; lean_object* v___x_1482_; lean_object* v_a_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1491_; 
v_ref_1481_ = lean_ctor_get(v___y_1478_, 2);
v___x_1482_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msg_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_);
v_a_1483_ = lean_ctor_get(v___x_1482_, 0);
v_isSharedCheck_1491_ = !lean_is_exclusive(v___x_1482_);
if (v_isSharedCheck_1491_ == 0)
{
v___x_1485_ = v___x_1482_;
v_isShared_1486_ = v_isSharedCheck_1491_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_a_1483_);
lean_dec(v___x_1482_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1491_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1487_; lean_object* v___x_1489_; 
lean_inc(v_ref_1481_);
v___x_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1487_, 0, v_ref_1481_);
lean_ctor_set(v___x_1487_, 1, v_a_1483_);
if (v_isShared_1486_ == 0)
{
lean_ctor_set_tag(v___x_1485_, 1);
lean_ctor_set(v___x_1485_, 0, v___x_1487_);
v___x_1489_ = v___x_1485_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1487_);
v___x_1489_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
return v___x_1489_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_msg_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v_msg_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
return v_res_1498_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1500_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0));
v___x_1501_ = l_Lean_stringToMessageData(v___x_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
lean_object* v___x_1514_; 
v___x_1514_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
if (lean_obj_tag(v___x_1514_) == 0)
{
lean_object* v_a_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1526_; 
v_a_1515_ = lean_ctor_get(v___x_1514_, 0);
v_isSharedCheck_1526_ = !lean_is_exclusive(v___x_1514_);
if (v_isSharedCheck_1526_ == 0)
{
v___x_1517_ = v___x_1514_;
v_isShared_1518_ = v_isSharedCheck_1526_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_a_1515_);
lean_dec(v___x_1514_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1526_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v_leFn_x3f_1519_; 
v_leFn_x3f_1519_ = lean_ctor_get(v_a_1515_, 20);
lean_inc(v_leFn_x3f_1519_);
lean_dec(v_a_1515_);
if (lean_obj_tag(v_leFn_x3f_1519_) == 0)
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
lean_del_object(v___x_1517_);
v___x_1520_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1);
v___x_1521_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1520_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
return v___x_1521_;
}
else
{
lean_object* v_val_1522_; lean_object* v___x_1524_; 
v_val_1522_ = lean_ctor_get(v_leFn_x3f_1519_, 0);
lean_inc(v_val_1522_);
lean_dec_ref_known(v_leFn_x3f_1519_, 1);
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 0, v_val_1522_);
v___x_1524_ = v___x_1517_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_val_1522_);
v___x_1524_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
return v___x_1524_;
}
}
}
}
else
{
lean_object* v_a_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1534_; 
v_a_1527_ = lean_ctor_get(v___x_1514_, 0);
v_isSharedCheck_1534_ = !lean_is_exclusive(v___x_1514_);
if (v_isSharedCheck_1534_ == 0)
{
v___x_1529_ = v___x_1514_;
v_isShared_1530_ = v_isSharedCheck_1534_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_a_1527_);
lean_dec(v___x_1514_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1534_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
lean_object* v___x_1532_; 
if (v_isShared_1530_ == 0)
{
v___x_1532_ = v___x_1529_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v_a_1527_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___boxed(lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v_res_1547_; 
v_res_1547_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
lean_dec(v___y_1541_);
lean_dec_ref(v___y_1540_);
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec(v___y_1535_);
return v_res_1547_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1549_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0));
v___x_1550_ = l_Lean_stringToMessageData(v___x_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
if (lean_obj_tag(v___x_1563_) == 0)
{
lean_object* v_a_1564_; lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1575_; 
v_a_1564_ = lean_ctor_get(v___x_1563_, 0);
v_isSharedCheck_1575_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1566_ = v___x_1563_;
v_isShared_1567_ = v_isSharedCheck_1575_;
goto v_resetjp_1565_;
}
else
{
lean_inc(v_a_1564_);
lean_dec(v___x_1563_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1575_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v_ltFn_x3f_1568_; 
v_ltFn_x3f_1568_ = lean_ctor_get(v_a_1564_, 21);
lean_inc(v_ltFn_x3f_1568_);
lean_dec(v_a_1564_);
if (lean_obj_tag(v_ltFn_x3f_1568_) == 0)
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
lean_del_object(v___x_1566_);
v___x_1569_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1);
v___x_1570_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1569_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
return v___x_1570_;
}
else
{
lean_object* v_val_1571_; lean_object* v___x_1573_; 
v_val_1571_ = lean_ctor_get(v_ltFn_x3f_1568_, 0);
lean_inc(v_val_1571_);
lean_dec_ref_known(v_ltFn_x3f_1568_, 1);
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 0, v_val_1571_);
v___x_1573_ = v___x_1566_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_val_1571_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
}
}
else
{
lean_object* v_a_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1583_; 
v_a_1576_ = lean_ctor_get(v___x_1563_, 0);
v_isSharedCheck_1583_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1583_ == 0)
{
v___x_1578_ = v___x_1563_;
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_a_1576_);
lean_dec(v___x_1563_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1581_; 
if (v_isShared_1579_ == 0)
{
v___x_1581_ = v___x_1578_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_a_1576_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___boxed(lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_){
_start:
{
lean_object* v_res_1596_; 
v_res_1596_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec(v___y_1584_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(lean_object* v_p_1597_, uint8_t v_strict_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_){
_start:
{
if (v_strict_1598_ == 0)
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
if (lean_obj_tag(v___x_1611_) == 0)
{
lean_object* v_a_1612_; lean_object* v___x_1613_; 
v_a_1612_ = lean_ctor_get(v___x_1611_, 0);
lean_inc(v_a_1612_);
lean_dec_ref_known(v___x_1611_, 1);
v___x_1613_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_1597_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
if (lean_obj_tag(v___x_1613_) == 0)
{
lean_object* v_a_1614_; lean_object* v___x_1615_; 
v_a_1614_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_a_1614_);
lean_dec_ref_known(v___x_1613_, 1);
v___x_1615_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
if (lean_obj_tag(v___x_1615_) == 0)
{
lean_object* v_a_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1625_; 
v_a_1616_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1625_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1625_ == 0)
{
v___x_1618_ = v___x_1615_;
v_isShared_1619_ = v_isSharedCheck_1625_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_a_1616_);
lean_dec(v___x_1615_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1625_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v_ofNatZero_1620_; lean_object* v___x_1621_; lean_object* v___x_1623_; 
v_ofNatZero_1620_ = lean_ctor_get(v_a_1616_, 18);
lean_inc_ref(v_ofNatZero_1620_);
lean_dec(v_a_1616_);
v___x_1621_ = l_Lean_mkAppB(v_a_1612_, v_a_1614_, v_ofNatZero_1620_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 0, v___x_1621_);
v___x_1623_ = v___x_1618_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v___x_1621_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
else
{
lean_object* v_a_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1633_; 
lean_dec(v_a_1614_);
lean_dec(v_a_1612_);
v_a_1626_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1628_ = v___x_1615_;
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_a_1626_);
lean_dec(v___x_1615_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1631_; 
if (v_isShared_1629_ == 0)
{
v___x_1631_ = v___x_1628_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1626_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
else
{
lean_dec(v_a_1612_);
return v___x_1613_;
}
}
else
{
return v___x_1611_;
}
}
else
{
lean_object* v___x_1634_; 
v___x_1634_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
if (lean_obj_tag(v___x_1634_) == 0)
{
lean_object* v_a_1635_; lean_object* v___x_1636_; 
v_a_1635_ = lean_ctor_get(v___x_1634_, 0);
lean_inc(v_a_1635_);
lean_dec_ref_known(v___x_1634_, 1);
v___x_1636_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_1597_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
if (lean_obj_tag(v___x_1636_) == 0)
{
lean_object* v_a_1637_; lean_object* v___x_1638_; 
v_a_1637_ = lean_ctor_get(v___x_1636_, 0);
lean_inc(v_a_1637_);
lean_dec_ref_known(v___x_1636_, 1);
v___x_1638_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
if (lean_obj_tag(v___x_1638_) == 0)
{
lean_object* v_a_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1648_; 
v_a_1639_ = lean_ctor_get(v___x_1638_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1648_ == 0)
{
v___x_1641_ = v___x_1638_;
v_isShared_1642_ = v_isSharedCheck_1648_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_a_1639_);
lean_dec(v___x_1638_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1648_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v_ofNatZero_1643_; lean_object* v___x_1644_; lean_object* v___x_1646_; 
v_ofNatZero_1643_ = lean_ctor_get(v_a_1639_, 18);
lean_inc_ref(v_ofNatZero_1643_);
lean_dec(v_a_1639_);
v___x_1644_ = l_Lean_mkAppB(v_a_1635_, v_a_1637_, v_ofNatZero_1643_);
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 0, v___x_1644_);
v___x_1646_ = v___x_1641_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___x_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
}
else
{
lean_object* v_a_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1656_; 
lean_dec(v_a_1637_);
lean_dec(v_a_1635_);
v_a_1649_ = lean_ctor_get(v___x_1638_, 0);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1651_ = v___x_1638_;
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_a_1649_);
lean_dec(v___x_1638_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___x_1654_; 
if (v_isShared_1652_ == 0)
{
v___x_1654_ = v___x_1651_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_a_1649_);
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
else
{
lean_dec(v_a_1635_);
return v___x_1636_;
}
}
else
{
return v___x_1634_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0___boxed(lean_object* v_p_1657_, lean_object* v_strict_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
uint8_t v_strict_boxed_1671_; lean_object* v_res_1672_; 
v_strict_boxed_1671_ = lean_unbox(v_strict_1658_);
v_res_1672_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(v_p_1657_, v_strict_boxed_1671_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
lean_dec(v___y_1669_);
lean_dec_ref(v___y_1668_);
lean_dec(v___y_1667_);
lean_dec_ref(v___y_1666_);
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
lean_dec(v___y_1661_);
lean_dec(v___y_1660_);
lean_dec(v___y_1659_);
lean_dec(v_p_1657_);
return v_res_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(lean_object* v_c_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
lean_object* v_p_1686_; uint8_t v_strict_1687_; lean_object* v___x_1688_; 
v_p_1686_ = lean_ctor_get(v_c_1673_, 0);
v_strict_1687_ = lean_ctor_get_uint8(v_c_1673_, sizeof(void*)*2);
v___x_1688_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(v_p_1686_, v_strict_1687_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0___boxed(lean_object* v_c_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
lean_object* v_res_1702_; 
v_res_1702_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(v_c_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_);
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec(v___y_1698_);
lean_dec_ref(v___y_1697_);
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec(v___y_1690_);
lean_dec_ref(v_c_1689_);
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(lean_object* v_a_1703_, lean_object* v_x_1704_, lean_object* v_c_u2081_1705_, lean_object* v_b_1706_, lean_object* v_c_u2082_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_){
_start:
{
lean_object* v_toCold_1720_; lean_object* v_options_1721_; lean_object* v_p_1722_; lean_object* v_p_1723_; uint8_t v_strict_1724_; lean_object* v_inheritedTraceOptions_1725_; uint8_t v_hasTrace_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v_p_1731_; 
v_toCold_1720_ = lean_ctor_get(v_a_1717_, 0);
v_options_1721_ = lean_ctor_get(v_toCold_1720_, 2);
v_p_1722_ = lean_ctor_get(v_c_u2081_1705_, 0);
v_p_1723_ = lean_ctor_get(v_c_u2082_1707_, 0);
v_strict_1724_ = lean_ctor_get_uint8(v_c_u2082_1707_, sizeof(void*)*2);
v_inheritedTraceOptions_1725_ = lean_ctor_get(v_toCold_1720_, 11);
v_hasTrace_1726_ = lean_ctor_get_uint8(v_options_1721_, sizeof(void*)*1);
v___x_1727_ = lean_nat_to_int(v_a_1703_);
lean_inc(v_p_1723_);
v___x_1728_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1723_, v___x_1727_);
lean_dec(v___x_1727_);
v___x_1729_ = lean_int_neg(v_b_1706_);
lean_inc(v_p_1722_);
v___x_1730_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1722_, v___x_1729_);
lean_dec(v___x_1729_);
v_p_1731_ = l_Lean_Grind_Linarith_Poly_combine(v___x_1728_, v___x_1730_);
if (v_hasTrace_1726_ == 0)
{
goto v___jp_1732_;
}
else
{
lean_object* v_cls_1736_; lean_object* v___x_1737_; uint8_t v___x_1738_; 
v_cls_1736_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_1737_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2);
v___x_1738_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1725_, v_options_1721_, v___x_1737_);
if (v___x_1738_ == 0)
{
goto v___jp_1732_;
}
else
{
lean_object* v___x_1739_; 
v___x_1739_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_1704_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_);
if (lean_obj_tag(v___x_1739_) == 0)
{
lean_object* v_a_1740_; lean_object* v___x_1741_; 
v_a_1740_ = lean_ctor_get(v___x_1739_, 0);
lean_inc(v_a_1740_);
lean_dec_ref_known(v___x_1739_, 1);
v___x_1741_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_u2081_1705_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_);
if (lean_obj_tag(v___x_1741_) == 0)
{
lean_object* v_a_1742_; lean_object* v___x_1743_; 
v_a_1742_ = lean_ctor_get(v___x_1741_, 0);
lean_inc(v_a_1742_);
lean_dec_ref_known(v___x_1741_, 1);
v___x_1743_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(v_c_u2082_1707_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_);
if (lean_obj_tag(v___x_1743_) == 0)
{
lean_object* v_a_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; 
v_a_1744_ = lean_ctor_get(v___x_1743_, 0);
lean_inc(v_a_1744_);
lean_dec_ref_known(v___x_1743_, 1);
v___x_1745_ = l_Lean_MessageData_ofExpr(v_a_1740_);
v___x_1746_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_1747_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1745_);
lean_ctor_set(v___x_1747_, 1, v___x_1746_);
v___x_1748_ = l_Lean_MessageData_ofExpr(v_a_1742_);
v___x_1749_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1747_);
lean_ctor_set(v___x_1749_, 1, v___x_1748_);
v___x_1750_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1750_, 0, v___x_1749_);
lean_ctor_set(v___x_1750_, 1, v___x_1746_);
v___x_1751_ = l_Lean_MessageData_ofExpr(v_a_1744_);
v___x_1752_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1750_);
lean_ctor_set(v___x_1752_, 1, v___x_1751_);
v___x_1753_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_1736_, v___x_1752_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_);
if (lean_obj_tag(v___x_1753_) == 0)
{
lean_dec_ref_known(v___x_1753_, 1);
goto v___jp_1732_;
}
else
{
lean_object* v_a_1754_; lean_object* v___x_1756_; uint8_t v_isShared_1757_; uint8_t v_isSharedCheck_1761_; 
lean_dec(v_p_1731_);
lean_dec_ref(v_c_u2082_1707_);
lean_dec_ref(v_c_u2081_1705_);
lean_dec(v_x_1704_);
v_a_1754_ = lean_ctor_get(v___x_1753_, 0);
v_isSharedCheck_1761_ = !lean_is_exclusive(v___x_1753_);
if (v_isSharedCheck_1761_ == 0)
{
v___x_1756_ = v___x_1753_;
v_isShared_1757_ = v_isSharedCheck_1761_;
goto v_resetjp_1755_;
}
else
{
lean_inc(v_a_1754_);
lean_dec(v___x_1753_);
v___x_1756_ = lean_box(0);
v_isShared_1757_ = v_isSharedCheck_1761_;
goto v_resetjp_1755_;
}
v_resetjp_1755_:
{
lean_object* v___x_1759_; 
if (v_isShared_1757_ == 0)
{
v___x_1759_ = v___x_1756_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v_a_1754_);
v___x_1759_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
return v___x_1759_;
}
}
}
}
else
{
lean_object* v_a_1762_; lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1769_; 
lean_dec(v_a_1742_);
lean_dec(v_a_1740_);
lean_dec(v_p_1731_);
lean_dec_ref(v_c_u2082_1707_);
lean_dec_ref(v_c_u2081_1705_);
lean_dec(v_x_1704_);
v_a_1762_ = lean_ctor_get(v___x_1743_, 0);
v_isSharedCheck_1769_ = !lean_is_exclusive(v___x_1743_);
if (v_isSharedCheck_1769_ == 0)
{
v___x_1764_ = v___x_1743_;
v_isShared_1765_ = v_isSharedCheck_1769_;
goto v_resetjp_1763_;
}
else
{
lean_inc(v_a_1762_);
lean_dec(v___x_1743_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1769_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v___x_1767_; 
if (v_isShared_1765_ == 0)
{
v___x_1767_ = v___x_1764_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v_a_1762_);
v___x_1767_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
return v___x_1767_;
}
}
}
}
else
{
lean_object* v_a_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1777_; 
lean_dec(v_a_1740_);
lean_dec(v_p_1731_);
lean_dec_ref(v_c_u2082_1707_);
lean_dec_ref(v_c_u2081_1705_);
lean_dec(v_x_1704_);
v_a_1770_ = lean_ctor_get(v___x_1741_, 0);
v_isSharedCheck_1777_ = !lean_is_exclusive(v___x_1741_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1772_ = v___x_1741_;
v_isShared_1773_ = v_isSharedCheck_1777_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_a_1770_);
lean_dec(v___x_1741_);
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
else
{
lean_object* v_a_1778_; lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1785_; 
lean_dec(v_p_1731_);
lean_dec_ref(v_c_u2082_1707_);
lean_dec_ref(v_c_u2081_1705_);
lean_dec(v_x_1704_);
v_a_1778_ = lean_ctor_get(v___x_1739_, 0);
v_isSharedCheck_1785_ = !lean_is_exclusive(v___x_1739_);
if (v_isSharedCheck_1785_ == 0)
{
v___x_1780_ = v___x_1739_;
v_isShared_1781_ = v_isSharedCheck_1785_;
goto v_resetjp_1779_;
}
else
{
lean_inc(v_a_1778_);
lean_dec(v___x_1739_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1785_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___x_1783_; 
if (v_isShared_1781_ == 0)
{
v___x_1783_ = v___x_1780_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v_a_1778_);
v___x_1783_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
return v___x_1783_;
}
}
}
}
}
v___jp_1732_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v___x_1733_ = lean_alloc_ctor(13, 3, 0);
lean_ctor_set(v___x_1733_, 0, v_x_1704_);
lean_ctor_set(v___x_1733_, 1, v_c_u2081_1705_);
lean_ctor_set(v___x_1733_, 2, v_c_u2082_1707_);
v___x_1734_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1734_, 0, v_p_1731_);
lean_ctor_set(v___x_1734_, 1, v___x_1733_);
lean_ctor_set_uint8(v___x_1734_, sizeof(void*)*2, v_strict_1724_);
v___x_1735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1734_);
return v___x_1735_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq___boxed(lean_object** _args){
lean_object* v_a_1786_ = _args[0];
lean_object* v_x_1787_ = _args[1];
lean_object* v_c_u2081_1788_ = _args[2];
lean_object* v_b_1789_ = _args[3];
lean_object* v_c_u2082_1790_ = _args[4];
lean_object* v_a_1791_ = _args[5];
lean_object* v_a_1792_ = _args[6];
lean_object* v_a_1793_ = _args[7];
lean_object* v_a_1794_ = _args[8];
lean_object* v_a_1795_ = _args[9];
lean_object* v_a_1796_ = _args[10];
lean_object* v_a_1797_ = _args[11];
lean_object* v_a_1798_ = _args[12];
lean_object* v_a_1799_ = _args[13];
lean_object* v_a_1800_ = _args[14];
lean_object* v_a_1801_ = _args[15];
lean_object* v_a_1802_ = _args[16];
_start:
{
lean_object* v_res_1803_; 
v_res_1803_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(v_a_1786_, v_x_1787_, v_c_u2081_1788_, v_b_1789_, v_c_u2082_1790_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_);
lean_dec(v_a_1801_);
lean_dec_ref(v_a_1800_);
lean_dec(v_a_1799_);
lean_dec_ref(v_a_1798_);
lean_dec(v_a_1797_);
lean_dec_ref(v_a_1796_);
lean_dec(v_a_1795_);
lean_dec_ref(v_a_1794_);
lean_dec(v_a_1793_);
lean_dec(v_a_1792_);
lean_dec(v_a_1791_);
lean_dec(v_b_1789_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1804_, lean_object* v_msg_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v_msg_1805_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1819_, lean_object* v_msg_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1819_, v_msg_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_);
lean_dec(v___y_1831_);
lean_dec_ref(v___y_1830_);
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec(v___y_1823_);
lean_dec(v___y_1822_);
lean_dec(v___y_1821_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(lean_object* v_a_1842_, lean_object* v_x_1843_, lean_object* v_c_u2081_1844_, lean_object* v_as_1845_, size_t v_sz_1846_, size_t v_i_1847_, lean_object* v_b_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_){
_start:
{
uint8_t v___x_1861_; 
v___x_1861_ = lean_usize_dec_lt(v_i_1847_, v_sz_1846_);
if (v___x_1861_ == 0)
{
lean_object* v___x_1862_; 
lean_dec_ref(v_c_u2081_1844_);
lean_dec(v_x_1843_);
lean_dec(v_a_1842_);
v___x_1862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1862_, 0, v_b_1848_);
return v___x_1862_;
}
else
{
lean_object* v_a_1863_; lean_object* v_fst_1864_; lean_object* v_snd_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; 
lean_dec_ref(v_b_1848_);
v_a_1863_ = lean_array_uget_borrowed(v_as_1845_, v_i_1847_);
v_fst_1864_ = lean_ctor_get(v_a_1863_, 0);
v_snd_1865_ = lean_ctor_get(v_a_1863_, 1);
v___x_1866_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
lean_inc(v_snd_1865_);
lean_inc_ref(v_c_u2081_1844_);
lean_inc(v_x_1843_);
lean_inc(v_a_1842_);
v___x_1867_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(v_a_1842_, v_x_1843_, v_c_u2081_1844_, v_fst_1864_, v_snd_1865_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_);
if (lean_obj_tag(v___x_1867_) == 0)
{
lean_object* v_a_1868_; lean_object* v___x_1869_; 
v_a_1868_ = lean_ctor_get(v___x_1867_, 0);
lean_inc(v_a_1868_);
lean_dec_ref_known(v___x_1867_, 1);
v___x_1869_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v_a_1868_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_);
if (lean_obj_tag(v___x_1869_) == 0)
{
lean_object* v___x_1870_; 
lean_dec_ref_known(v___x_1869_, 1);
v___x_1870_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_);
if (lean_obj_tag(v___x_1870_) == 0)
{
lean_object* v_a_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1883_; 
v_a_1871_ = lean_ctor_get(v___x_1870_, 0);
v_isSharedCheck_1883_ = !lean_is_exclusive(v___x_1870_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1873_ = v___x_1870_;
v_isShared_1874_ = v_isSharedCheck_1883_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_a_1871_);
lean_dec(v___x_1870_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1883_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
uint8_t v___x_1875_; 
v___x_1875_ = lean_unbox(v_a_1871_);
lean_dec(v_a_1871_);
if (v___x_1875_ == 0)
{
size_t v___x_1876_; size_t v___x_1877_; 
lean_del_object(v___x_1873_);
v___x_1876_ = ((size_t)1ULL);
v___x_1877_ = lean_usize_add(v_i_1847_, v___x_1876_);
v_i_1847_ = v___x_1877_;
v_b_1848_ = v___x_1866_;
goto _start;
}
else
{
lean_object* v___x_1879_; lean_object* v___x_1881_; 
lean_dec_ref(v_c_u2081_1844_);
lean_dec(v_x_1843_);
lean_dec(v_a_1842_);
v___x_1879_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2));
if (v_isShared_1874_ == 0)
{
lean_ctor_set(v___x_1873_, 0, v___x_1879_);
v___x_1881_ = v___x_1873_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v___x_1879_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
}
}
else
{
lean_object* v_a_1884_; lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1891_; 
lean_dec_ref(v_c_u2081_1844_);
lean_dec(v_x_1843_);
lean_dec(v_a_1842_);
v_a_1884_ = lean_ctor_get(v___x_1870_, 0);
v_isSharedCheck_1891_ = !lean_is_exclusive(v___x_1870_);
if (v_isSharedCheck_1891_ == 0)
{
v___x_1886_ = v___x_1870_;
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
else
{
lean_inc(v_a_1884_);
lean_dec(v___x_1870_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1889_; 
if (v_isShared_1887_ == 0)
{
v___x_1889_ = v___x_1886_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1890_; 
v_reuseFailAlloc_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1890_, 0, v_a_1884_);
v___x_1889_ = v_reuseFailAlloc_1890_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
return v___x_1889_;
}
}
}
}
else
{
lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1899_; 
lean_dec_ref(v_c_u2081_1844_);
lean_dec(v_x_1843_);
lean_dec(v_a_1842_);
v_a_1892_ = lean_ctor_get(v___x_1869_, 0);
v_isSharedCheck_1899_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1894_ = v___x_1869_;
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v___x_1869_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1897_; 
if (v_isShared_1895_ == 0)
{
v___x_1897_ = v___x_1894_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v_a_1892_);
v___x_1897_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
return v___x_1897_;
}
}
}
}
else
{
lean_object* v_a_1900_; lean_object* v___x_1902_; uint8_t v_isShared_1903_; uint8_t v_isSharedCheck_1907_; 
lean_dec_ref(v_c_u2081_1844_);
lean_dec(v_x_1843_);
lean_dec(v_a_1842_);
v_a_1900_ = lean_ctor_get(v___x_1867_, 0);
v_isSharedCheck_1907_ = !lean_is_exclusive(v___x_1867_);
if (v_isSharedCheck_1907_ == 0)
{
v___x_1902_ = v___x_1867_;
v_isShared_1903_ = v_isSharedCheck_1907_;
goto v_resetjp_1901_;
}
else
{
lean_inc(v_a_1900_);
lean_dec(v___x_1867_);
v___x_1902_ = lean_box(0);
v_isShared_1903_ = v_isSharedCheck_1907_;
goto v_resetjp_1901_;
}
v_resetjp_1901_:
{
lean_object* v___x_1905_; 
if (v_isShared_1903_ == 0)
{
v___x_1905_ = v___x_1902_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_a_1900_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
return v___x_1905_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___boxed(lean_object** _args){
lean_object* v_a_1908_ = _args[0];
lean_object* v_x_1909_ = _args[1];
lean_object* v_c_u2081_1910_ = _args[2];
lean_object* v_as_1911_ = _args[3];
lean_object* v_sz_1912_ = _args[4];
lean_object* v_i_1913_ = _args[5];
lean_object* v_b_1914_ = _args[6];
lean_object* v___y_1915_ = _args[7];
lean_object* v___y_1916_ = _args[8];
lean_object* v___y_1917_ = _args[9];
lean_object* v___y_1918_ = _args[10];
lean_object* v___y_1919_ = _args[11];
lean_object* v___y_1920_ = _args[12];
lean_object* v___y_1921_ = _args[13];
lean_object* v___y_1922_ = _args[14];
lean_object* v___y_1923_ = _args[15];
lean_object* v___y_1924_ = _args[16];
lean_object* v___y_1925_ = _args[17];
lean_object* v___y_1926_ = _args[18];
_start:
{
size_t v_sz_boxed_1927_; size_t v_i_boxed_1928_; lean_object* v_res_1929_; 
v_sz_boxed_1927_ = lean_unbox_usize(v_sz_1912_);
lean_dec(v_sz_1912_);
v_i_boxed_1928_ = lean_unbox_usize(v_i_1913_);
lean_dec(v_i_1913_);
v_res_1929_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(v_a_1908_, v_x_1909_, v_c_u2081_1910_, v_as_1911_, v_sz_boxed_1927_, v_i_boxed_1928_, v_b_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_);
lean_dec(v___y_1925_);
lean_dec_ref(v___y_1924_);
lean_dec(v___y_1923_);
lean_dec_ref(v___y_1922_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
lean_dec(v___y_1917_);
lean_dec(v___y_1916_);
lean_dec(v___y_1915_);
lean_dec_ref(v_as_1911_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(lean_object* v_a_1930_, lean_object* v_x_1931_, lean_object* v_c_u2081_1932_, lean_object* v_todo_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_){
_start:
{
lean_object* v___x_1946_; lean_object* v___x_1947_; size_t v_sz_1948_; size_t v___x_1949_; lean_object* v___x_1950_; 
v___x_1946_ = lean_box(0);
v___x_1947_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
v_sz_1948_ = lean_array_size(v_todo_1933_);
v___x_1949_ = ((size_t)0ULL);
v___x_1950_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(v_a_1930_, v_x_1931_, v_c_u2081_1932_, v_todo_1933_, v_sz_1948_, v___x_1949_, v___x_1947_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_);
if (lean_obj_tag(v___x_1950_) == 0)
{
lean_object* v_a_1951_; lean_object* v___x_1953_; uint8_t v_isShared_1954_; uint8_t v_isSharedCheck_1963_; 
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1953_ = v___x_1950_;
v_isShared_1954_ = v_isSharedCheck_1963_;
goto v_resetjp_1952_;
}
else
{
lean_inc(v_a_1951_);
lean_dec(v___x_1950_);
v___x_1953_ = lean_box(0);
v_isShared_1954_ = v_isSharedCheck_1963_;
goto v_resetjp_1952_;
}
v_resetjp_1952_:
{
lean_object* v_fst_1955_; 
v_fst_1955_ = lean_ctor_get(v_a_1951_, 0);
lean_inc(v_fst_1955_);
lean_dec(v_a_1951_);
if (lean_obj_tag(v_fst_1955_) == 0)
{
lean_object* v___x_1957_; 
if (v_isShared_1954_ == 0)
{
lean_ctor_set(v___x_1953_, 0, v___x_1946_);
v___x_1957_ = v___x_1953_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1946_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
else
{
lean_object* v_val_1959_; lean_object* v___x_1961_; 
v_val_1959_ = lean_ctor_get(v_fst_1955_, 0);
lean_inc(v_val_1959_);
lean_dec_ref_known(v_fst_1955_, 1);
if (v_isShared_1954_ == 0)
{
lean_ctor_set(v___x_1953_, 0, v_val_1959_);
v___x_1961_ = v___x_1953_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_val_1959_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
}
else
{
lean_object* v_a_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1971_; 
v_a_1964_ = lean_ctor_get(v___x_1950_, 0);
v_isSharedCheck_1971_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1966_ = v___x_1950_;
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_a_1964_);
lean_dec(v___x_1950_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1969_; 
if (v_isShared_1967_ == 0)
{
v___x_1969_ = v___x_1966_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_a_1964_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs___boxed(lean_object* v_a_1972_, lean_object* v_x_1973_, lean_object* v_c_u2081_1974_, lean_object* v_todo_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_){
_start:
{
lean_object* v_res_1988_; 
v_res_1988_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_1972_, v_x_1973_, v_c_u2081_1974_, v_todo_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_, v_a_1985_, v_a_1986_);
lean_dec(v_a_1986_);
lean_dec_ref(v_a_1985_);
lean_dec(v_a_1984_);
lean_dec_ref(v_a_1983_);
lean_dec(v_a_1982_);
lean_dec_ref(v_a_1981_);
lean_dec(v_a_1980_);
lean_dec_ref(v_a_1979_);
lean_dec(v_a_1978_);
lean_dec(v_a_1977_);
lean_dec(v_a_1976_);
lean_dec_ref(v_todo_1975_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_1989_, lean_object* v_as_1990_, size_t v_sz_1991_, size_t v_i_1992_, lean_object* v_b_1993_){
_start:
{
uint8_t v___x_1994_; 
v___x_1994_ = lean_usize_dec_lt(v_i_1992_, v_sz_1991_);
if (v___x_1994_ == 0)
{
return v_b_1993_;
}
else
{
lean_object* v_snd_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2028_; 
v_snd_1995_ = lean_ctor_get(v_b_1993_, 1);
v_isSharedCheck_2028_ = !lean_is_exclusive(v_b_1993_);
if (v_isSharedCheck_2028_ == 0)
{
lean_object* v_unused_2029_; 
v_unused_2029_ = lean_ctor_get(v_b_1993_, 0);
lean_dec(v_unused_2029_);
v___x_1997_ = v_b_1993_;
v_isShared_1998_ = v_isSharedCheck_2028_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_snd_1995_);
lean_dec(v_b_1993_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2028_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v_fst_1999_; lean_object* v_snd_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2027_; 
v_fst_1999_ = lean_ctor_get(v_snd_1995_, 0);
v_snd_2000_ = lean_ctor_get(v_snd_1995_, 1);
v_isSharedCheck_2027_ = !lean_is_exclusive(v_snd_1995_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2002_ = v_snd_1995_;
v_isShared_2003_ = v_isSharedCheck_2027_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_snd_2000_);
lean_inc(v_fst_1999_);
lean_dec(v_snd_1995_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2027_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v_a_2004_; lean_object* v_p_2005_; lean_object* v___x_2006_; lean_object* v_a_2008_; lean_object* v_b_2015_; lean_object* v___x_2016_; uint8_t v___x_2017_; 
v_a_2004_ = lean_array_uget_borrowed(v_as_1990_, v_i_1992_);
v_p_2005_ = lean_ctor_get(v_a_2004_, 0);
v___x_2006_ = lean_box(0);
v_b_2015_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2005_, v_x_1989_);
v___x_2016_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2017_ = lean_int_dec_eq(v_b_2015_, v___x_2016_);
if (v___x_2017_ == 0)
{
lean_object* v___x_2019_; 
lean_inc(v_a_2004_);
if (v_isShared_1998_ == 0)
{
lean_ctor_set(v___x_1997_, 1, v_a_2004_);
lean_ctor_set(v___x_1997_, 0, v_b_2015_);
v___x_2019_ = v___x_1997_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v_b_2015_);
lean_ctor_set(v_reuseFailAlloc_2022_, 1, v_a_2004_);
v___x_2019_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
lean_object* v_todo_2020_; lean_object* v___x_2021_; 
v_todo_2020_ = lean_array_push(v_snd_2000_, v___x_2019_);
v___x_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2021_, 0, v_fst_1999_);
lean_ctor_set(v___x_2021_, 1, v_todo_2020_);
v_a_2008_ = v___x_2021_;
goto v___jp_2007_;
}
}
else
{
lean_object* v_cs_x27_2023_; lean_object* v___x_2025_; 
lean_dec(v_b_2015_);
lean_inc(v_a_2004_);
v_cs_x27_2023_ = l_Lean_PersistentArray_push___redArg(v_fst_1999_, v_a_2004_);
if (v_isShared_1998_ == 0)
{
lean_ctor_set(v___x_1997_, 1, v_snd_2000_);
lean_ctor_set(v___x_1997_, 0, v_cs_x27_2023_);
v___x_2025_ = v___x_1997_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_cs_x27_2023_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v_snd_2000_);
v___x_2025_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
v_a_2008_ = v___x_2025_;
goto v___jp_2007_;
}
}
v___jp_2007_:
{
lean_object* v___x_2010_; 
if (v_isShared_2003_ == 0)
{
lean_ctor_set(v___x_2002_, 1, v_a_2008_);
lean_ctor_set(v___x_2002_, 0, v___x_2006_);
v___x_2010_ = v___x_2002_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_2006_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_a_2008_);
v___x_2010_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
size_t v___x_2011_; size_t v___x_2012_; 
v___x_2011_ = ((size_t)1ULL);
v___x_2012_ = lean_usize_add(v_i_1992_, v___x_2011_);
v_i_1992_ = v___x_2012_;
v_b_1993_ = v___x_2010_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_x_2030_, lean_object* v_as_2031_, lean_object* v_sz_2032_, lean_object* v_i_2033_, lean_object* v_b_2034_){
_start:
{
size_t v_sz_boxed_2035_; size_t v_i_boxed_2036_; lean_object* v_res_2037_; 
v_sz_boxed_2035_ = lean_unbox_usize(v_sz_2032_);
lean_dec(v_sz_2032_);
v_i_boxed_2036_ = lean_unbox_usize(v_i_2033_);
lean_dec(v_i_2033_);
v_res_2037_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(v_x_2030_, v_as_2031_, v_sz_boxed_2035_, v_i_boxed_2036_, v_b_2034_);
lean_dec_ref(v_as_2031_);
lean_dec(v_x_2030_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(lean_object* v_x_2038_, lean_object* v_as_2039_, size_t v_sz_2040_, size_t v_i_2041_, lean_object* v_b_2042_){
_start:
{
uint8_t v___x_2043_; 
v___x_2043_ = lean_usize_dec_lt(v_i_2041_, v_sz_2040_);
if (v___x_2043_ == 0)
{
return v_b_2042_;
}
else
{
lean_object* v_snd_2044_; lean_object* v___x_2046_; uint8_t v_isShared_2047_; uint8_t v_isSharedCheck_2077_; 
v_snd_2044_ = lean_ctor_get(v_b_2042_, 1);
v_isSharedCheck_2077_ = !lean_is_exclusive(v_b_2042_);
if (v_isSharedCheck_2077_ == 0)
{
lean_object* v_unused_2078_; 
v_unused_2078_ = lean_ctor_get(v_b_2042_, 0);
lean_dec(v_unused_2078_);
v___x_2046_ = v_b_2042_;
v_isShared_2047_ = v_isSharedCheck_2077_;
goto v_resetjp_2045_;
}
else
{
lean_inc(v_snd_2044_);
lean_dec(v_b_2042_);
v___x_2046_ = lean_box(0);
v_isShared_2047_ = v_isSharedCheck_2077_;
goto v_resetjp_2045_;
}
v_resetjp_2045_:
{
lean_object* v_fst_2048_; lean_object* v_snd_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2076_; 
v_fst_2048_ = lean_ctor_get(v_snd_2044_, 0);
v_snd_2049_ = lean_ctor_get(v_snd_2044_, 1);
v_isSharedCheck_2076_ = !lean_is_exclusive(v_snd_2044_);
if (v_isSharedCheck_2076_ == 0)
{
v___x_2051_ = v_snd_2044_;
v_isShared_2052_ = v_isSharedCheck_2076_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_snd_2049_);
lean_inc(v_fst_2048_);
lean_dec(v_snd_2044_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2076_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v_a_2053_; lean_object* v_p_2054_; lean_object* v___x_2055_; lean_object* v_a_2057_; lean_object* v_b_2064_; lean_object* v___x_2065_; uint8_t v___x_2066_; 
v_a_2053_ = lean_array_uget_borrowed(v_as_2039_, v_i_2041_);
v_p_2054_ = lean_ctor_get(v_a_2053_, 0);
v___x_2055_ = lean_box(0);
v_b_2064_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2054_, v_x_2038_);
v___x_2065_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2066_ = lean_int_dec_eq(v_b_2064_, v___x_2065_);
if (v___x_2066_ == 0)
{
lean_object* v___x_2068_; 
lean_inc(v_a_2053_);
if (v_isShared_2047_ == 0)
{
lean_ctor_set(v___x_2046_, 1, v_a_2053_);
lean_ctor_set(v___x_2046_, 0, v_b_2064_);
v___x_2068_ = v___x_2046_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v_b_2064_);
lean_ctor_set(v_reuseFailAlloc_2071_, 1, v_a_2053_);
v___x_2068_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
lean_object* v_todo_2069_; lean_object* v___x_2070_; 
v_todo_2069_ = lean_array_push(v_snd_2049_, v___x_2068_);
v___x_2070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2070_, 0, v_fst_2048_);
lean_ctor_set(v___x_2070_, 1, v_todo_2069_);
v_a_2057_ = v___x_2070_;
goto v___jp_2056_;
}
}
else
{
lean_object* v_cs_x27_2072_; lean_object* v___x_2074_; 
lean_dec(v_b_2064_);
lean_inc(v_a_2053_);
v_cs_x27_2072_ = l_Lean_PersistentArray_push___redArg(v_fst_2048_, v_a_2053_);
if (v_isShared_2047_ == 0)
{
lean_ctor_set(v___x_2046_, 1, v_snd_2049_);
lean_ctor_set(v___x_2046_, 0, v_cs_x27_2072_);
v___x_2074_ = v___x_2046_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v_cs_x27_2072_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v_snd_2049_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
v_a_2057_ = v___x_2074_;
goto v___jp_2056_;
}
}
v___jp_2056_:
{
lean_object* v___x_2059_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 1, v_a_2057_);
lean_ctor_set(v___x_2051_, 0, v___x_2055_);
v___x_2059_ = v___x_2051_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v___x_2055_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v_a_2057_);
v___x_2059_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
size_t v___x_2060_; size_t v___x_2061_; lean_object* v___x_2062_; 
v___x_2060_ = ((size_t)1ULL);
v___x_2061_ = lean_usize_add(v_i_2041_, v___x_2060_);
v___x_2062_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(v_x_2038_, v_as_2039_, v_sz_2040_, v___x_2061_, v___x_2059_);
return v___x_2062_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2___boxed(lean_object* v_x_2079_, lean_object* v_as_2080_, lean_object* v_sz_2081_, lean_object* v_i_2082_, lean_object* v_b_2083_){
_start:
{
size_t v_sz_boxed_2084_; size_t v_i_boxed_2085_; lean_object* v_res_2086_; 
v_sz_boxed_2084_ = lean_unbox_usize(v_sz_2081_);
lean_dec(v_sz_2081_);
v_i_boxed_2085_ = lean_unbox_usize(v_i_2082_);
lean_dec(v_i_2082_);
v_res_2086_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(v_x_2079_, v_as_2080_, v_sz_boxed_2084_, v_i_boxed_2085_, v_b_2083_);
lean_dec_ref(v_as_2080_);
lean_dec(v_x_2079_);
return v_res_2086_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_x_2087_, lean_object* v_as_2088_, size_t v_sz_2089_, size_t v_i_2090_, lean_object* v_b_2091_){
_start:
{
uint8_t v___x_2092_; 
v___x_2092_ = lean_usize_dec_lt(v_i_2090_, v_sz_2089_);
if (v___x_2092_ == 0)
{
return v_b_2091_;
}
else
{
lean_object* v_snd_2093_; lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2126_; 
v_snd_2093_ = lean_ctor_get(v_b_2091_, 1);
v_isSharedCheck_2126_ = !lean_is_exclusive(v_b_2091_);
if (v_isSharedCheck_2126_ == 0)
{
lean_object* v_unused_2127_; 
v_unused_2127_ = lean_ctor_get(v_b_2091_, 0);
lean_dec(v_unused_2127_);
v___x_2095_ = v_b_2091_;
v_isShared_2096_ = v_isSharedCheck_2126_;
goto v_resetjp_2094_;
}
else
{
lean_inc(v_snd_2093_);
lean_dec(v_b_2091_);
v___x_2095_ = lean_box(0);
v_isShared_2096_ = v_isSharedCheck_2126_;
goto v_resetjp_2094_;
}
v_resetjp_2094_:
{
lean_object* v_fst_2097_; lean_object* v_snd_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2125_; 
v_fst_2097_ = lean_ctor_get(v_snd_2093_, 0);
v_snd_2098_ = lean_ctor_get(v_snd_2093_, 1);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_snd_2093_);
if (v_isSharedCheck_2125_ == 0)
{
v___x_2100_ = v_snd_2093_;
v_isShared_2101_ = v_isSharedCheck_2125_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_snd_2098_);
lean_inc(v_fst_2097_);
lean_dec(v_snd_2093_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2125_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v_a_2102_; lean_object* v_p_2103_; lean_object* v___x_2104_; lean_object* v_a_2106_; lean_object* v_b_2113_; lean_object* v___x_2114_; uint8_t v___x_2115_; 
v_a_2102_ = lean_array_uget_borrowed(v_as_2088_, v_i_2090_);
v_p_2103_ = lean_ctor_get(v_a_2102_, 0);
v___x_2104_ = lean_box(0);
v_b_2113_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2103_, v_x_2087_);
v___x_2114_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2115_ = lean_int_dec_eq(v_b_2113_, v___x_2114_);
if (v___x_2115_ == 0)
{
lean_object* v___x_2117_; 
lean_inc(v_a_2102_);
if (v_isShared_2096_ == 0)
{
lean_ctor_set(v___x_2095_, 1, v_a_2102_);
lean_ctor_set(v___x_2095_, 0, v_b_2113_);
v___x_2117_ = v___x_2095_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v_b_2113_);
lean_ctor_set(v_reuseFailAlloc_2120_, 1, v_a_2102_);
v___x_2117_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
lean_object* v_todo_2118_; lean_object* v___x_2119_; 
v_todo_2118_ = lean_array_push(v_snd_2098_, v___x_2117_);
v___x_2119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2119_, 0, v_fst_2097_);
lean_ctor_set(v___x_2119_, 1, v_todo_2118_);
v_a_2106_ = v___x_2119_;
goto v___jp_2105_;
}
}
else
{
lean_object* v_cs_x27_2121_; lean_object* v___x_2123_; 
lean_dec(v_b_2113_);
lean_inc(v_a_2102_);
v_cs_x27_2121_ = l_Lean_PersistentArray_push___redArg(v_fst_2097_, v_a_2102_);
if (v_isShared_2096_ == 0)
{
lean_ctor_set(v___x_2095_, 1, v_snd_2098_);
lean_ctor_set(v___x_2095_, 0, v_cs_x27_2121_);
v___x_2123_ = v___x_2095_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v_cs_x27_2121_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_snd_2098_);
v___x_2123_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
v_a_2106_ = v___x_2123_;
goto v___jp_2105_;
}
}
v___jp_2105_:
{
lean_object* v___x_2108_; 
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 1, v_a_2106_);
lean_ctor_set(v___x_2100_, 0, v___x_2104_);
v___x_2108_ = v___x_2100_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2104_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v_a_2106_);
v___x_2108_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
size_t v___x_2109_; size_t v___x_2110_; 
v___x_2109_ = ((size_t)1ULL);
v___x_2110_ = lean_usize_add(v_i_2090_, v___x_2109_);
v_i_2090_ = v___x_2110_;
v_b_2091_ = v___x_2108_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_x_2128_, lean_object* v_as_2129_, lean_object* v_sz_2130_, lean_object* v_i_2131_, lean_object* v_b_2132_){
_start:
{
size_t v_sz_boxed_2133_; size_t v_i_boxed_2134_; lean_object* v_res_2135_; 
v_sz_boxed_2133_ = lean_unbox_usize(v_sz_2130_);
lean_dec(v_sz_2130_);
v_i_boxed_2134_ = lean_unbox_usize(v_i_2131_);
lean_dec(v_i_2131_);
v_res_2135_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_2128_, v_as_2129_, v_sz_boxed_2133_, v_i_boxed_2134_, v_b_2132_);
lean_dec_ref(v_as_2129_);
lean_dec(v_x_2128_);
return v_res_2135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_2136_, lean_object* v_as_2137_, size_t v_sz_2138_, size_t v_i_2139_, lean_object* v_b_2140_){
_start:
{
uint8_t v___x_2141_; 
v___x_2141_ = lean_usize_dec_lt(v_i_2139_, v_sz_2138_);
if (v___x_2141_ == 0)
{
return v_b_2140_;
}
else
{
lean_object* v_snd_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2175_; 
v_snd_2142_ = lean_ctor_get(v_b_2140_, 1);
v_isSharedCheck_2175_ = !lean_is_exclusive(v_b_2140_);
if (v_isSharedCheck_2175_ == 0)
{
lean_object* v_unused_2176_; 
v_unused_2176_ = lean_ctor_get(v_b_2140_, 0);
lean_dec(v_unused_2176_);
v___x_2144_ = v_b_2140_;
v_isShared_2145_ = v_isSharedCheck_2175_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_snd_2142_);
lean_dec(v_b_2140_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2175_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v_fst_2146_; lean_object* v_snd_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2174_; 
v_fst_2146_ = lean_ctor_get(v_snd_2142_, 0);
v_snd_2147_ = lean_ctor_get(v_snd_2142_, 1);
v_isSharedCheck_2174_ = !lean_is_exclusive(v_snd_2142_);
if (v_isSharedCheck_2174_ == 0)
{
v___x_2149_ = v_snd_2142_;
v_isShared_2150_ = v_isSharedCheck_2174_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_snd_2147_);
lean_inc(v_fst_2146_);
lean_dec(v_snd_2142_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2174_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v_a_2151_; lean_object* v_p_2152_; lean_object* v___x_2153_; lean_object* v_a_2155_; lean_object* v_b_2162_; lean_object* v___x_2163_; uint8_t v___x_2164_; 
v_a_2151_ = lean_array_uget_borrowed(v_as_2137_, v_i_2139_);
v_p_2152_ = lean_ctor_get(v_a_2151_, 0);
v___x_2153_ = lean_box(0);
v_b_2162_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2152_, v_x_2136_);
v___x_2163_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2164_ = lean_int_dec_eq(v_b_2162_, v___x_2163_);
if (v___x_2164_ == 0)
{
lean_object* v___x_2166_; 
lean_inc(v_a_2151_);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 1, v_a_2151_);
lean_ctor_set(v___x_2144_, 0, v_b_2162_);
v___x_2166_ = v___x_2144_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2169_; 
v_reuseFailAlloc_2169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2169_, 0, v_b_2162_);
lean_ctor_set(v_reuseFailAlloc_2169_, 1, v_a_2151_);
v___x_2166_ = v_reuseFailAlloc_2169_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
lean_object* v_todo_2167_; lean_object* v___x_2168_; 
v_todo_2167_ = lean_array_push(v_snd_2147_, v___x_2166_);
v___x_2168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2168_, 0, v_fst_2146_);
lean_ctor_set(v___x_2168_, 1, v_todo_2167_);
v_a_2155_ = v___x_2168_;
goto v___jp_2154_;
}
}
else
{
lean_object* v_cs_x27_2170_; lean_object* v___x_2172_; 
lean_dec(v_b_2162_);
lean_inc(v_a_2151_);
v_cs_x27_2170_ = l_Lean_PersistentArray_push___redArg(v_fst_2146_, v_a_2151_);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 1, v_snd_2147_);
lean_ctor_set(v___x_2144_, 0, v_cs_x27_2170_);
v___x_2172_ = v___x_2144_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2173_; 
v_reuseFailAlloc_2173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2173_, 0, v_cs_x27_2170_);
lean_ctor_set(v_reuseFailAlloc_2173_, 1, v_snd_2147_);
v___x_2172_ = v_reuseFailAlloc_2173_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
v_a_2155_ = v___x_2172_;
goto v___jp_2154_;
}
}
v___jp_2154_:
{
lean_object* v___x_2157_; 
if (v_isShared_2150_ == 0)
{
lean_ctor_set(v___x_2149_, 1, v_a_2155_);
lean_ctor_set(v___x_2149_, 0, v___x_2153_);
v___x_2157_ = v___x_2149_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v_a_2155_);
v___x_2157_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
size_t v___x_2158_; size_t v___x_2159_; lean_object* v___x_2160_; 
v___x_2158_ = ((size_t)1ULL);
v___x_2159_ = lean_usize_add(v_i_2139_, v___x_2158_);
v___x_2160_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_2136_, v_as_2137_, v_sz_2138_, v___x_2159_, v___x_2157_);
return v___x_2160_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_2177_, lean_object* v_as_2178_, lean_object* v_sz_2179_, lean_object* v_i_2180_, lean_object* v_b_2181_){
_start:
{
size_t v_sz_boxed_2182_; size_t v_i_boxed_2183_; lean_object* v_res_2184_; 
v_sz_boxed_2182_ = lean_unbox_usize(v_sz_2179_);
lean_dec(v_sz_2179_);
v_i_boxed_2183_ = lean_unbox_usize(v_i_2180_);
lean_dec(v_i_2180_);
v_res_2184_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(v_x_2177_, v_as_2178_, v_sz_boxed_2182_, v_i_boxed_2183_, v_b_2181_);
lean_dec_ref(v_as_2178_);
lean_dec(v_x_2177_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(lean_object* v_init_2185_, lean_object* v_x_2186_, lean_object* v_n_2187_, lean_object* v_b_2188_){
_start:
{
if (lean_obj_tag(v_n_2187_) == 0)
{
lean_object* v_cs_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; size_t v_sz_2192_; size_t v___x_2193_; lean_object* v___x_2194_; lean_object* v_fst_2195_; 
v_cs_2189_ = lean_ctor_get(v_n_2187_, 0);
v___x_2190_ = lean_box(0);
v___x_2191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2191_, 0, v___x_2190_);
lean_ctor_set(v___x_2191_, 1, v_b_2188_);
v_sz_2192_ = lean_array_size(v_cs_2189_);
v___x_2193_ = ((size_t)0ULL);
v___x_2194_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(v_init_2185_, v_x_2186_, v_cs_2189_, v_sz_2192_, v___x_2193_, v___x_2191_);
v_fst_2195_ = lean_ctor_get(v___x_2194_, 0);
if (lean_obj_tag(v_fst_2195_) == 0)
{
lean_object* v_snd_2196_; lean_object* v___x_2197_; 
v_snd_2196_ = lean_ctor_get(v___x_2194_, 1);
lean_inc(v_snd_2196_);
lean_dec_ref(v___x_2194_);
v___x_2197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2197_, 0, v_snd_2196_);
return v___x_2197_;
}
else
{
lean_object* v_val_2198_; 
lean_inc_ref(v_fst_2195_);
lean_dec_ref(v___x_2194_);
v_val_2198_ = lean_ctor_get(v_fst_2195_, 0);
lean_inc(v_val_2198_);
lean_dec_ref_known(v_fst_2195_, 1);
return v_val_2198_;
}
}
else
{
lean_object* v_vs_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; size_t v_sz_2202_; size_t v___x_2203_; lean_object* v___x_2204_; lean_object* v_fst_2205_; 
v_vs_2199_ = lean_ctor_get(v_n_2187_, 0);
v___x_2200_ = lean_box(0);
v___x_2201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2201_, 0, v___x_2200_);
lean_ctor_set(v___x_2201_, 1, v_b_2188_);
v_sz_2202_ = lean_array_size(v_vs_2199_);
v___x_2203_ = ((size_t)0ULL);
v___x_2204_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(v_x_2186_, v_vs_2199_, v_sz_2202_, v___x_2203_, v___x_2201_);
v_fst_2205_ = lean_ctor_get(v___x_2204_, 0);
if (lean_obj_tag(v_fst_2205_) == 0)
{
lean_object* v_snd_2206_; lean_object* v___x_2207_; 
v_snd_2206_ = lean_ctor_get(v___x_2204_, 1);
lean_inc(v_snd_2206_);
lean_dec_ref(v___x_2204_);
v___x_2207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2207_, 0, v_snd_2206_);
return v___x_2207_;
}
else
{
lean_object* v_val_2208_; 
lean_inc_ref(v_fst_2205_);
lean_dec_ref(v___x_2204_);
v_val_2208_ = lean_ctor_get(v_fst_2205_, 0);
lean_inc(v_val_2208_);
lean_dec_ref_known(v_fst_2205_, 1);
return v_val_2208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(lean_object* v_init_2209_, lean_object* v_x_2210_, lean_object* v_as_2211_, size_t v_sz_2212_, size_t v_i_2213_, lean_object* v_b_2214_){
_start:
{
uint8_t v___x_2215_; 
v___x_2215_ = lean_usize_dec_lt(v_i_2213_, v_sz_2212_);
if (v___x_2215_ == 0)
{
return v_b_2214_;
}
else
{
lean_object* v_snd_2216_; lean_object* v___x_2218_; uint8_t v_isShared_2219_; uint8_t v_isSharedCheck_2234_; 
v_snd_2216_ = lean_ctor_get(v_b_2214_, 1);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_b_2214_);
if (v_isSharedCheck_2234_ == 0)
{
lean_object* v_unused_2235_; 
v_unused_2235_ = lean_ctor_get(v_b_2214_, 0);
lean_dec(v_unused_2235_);
v___x_2218_ = v_b_2214_;
v_isShared_2219_ = v_isSharedCheck_2234_;
goto v_resetjp_2217_;
}
else
{
lean_inc(v_snd_2216_);
lean_dec(v_b_2214_);
v___x_2218_ = lean_box(0);
v_isShared_2219_ = v_isSharedCheck_2234_;
goto v_resetjp_2217_;
}
v_resetjp_2217_:
{
lean_object* v_a_2220_; lean_object* v___x_2221_; 
v_a_2220_ = lean_array_uget_borrowed(v_as_2211_, v_i_2213_);
lean_inc(v_snd_2216_);
v___x_2221_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_2209_, v_x_2210_, v_a_2220_, v_snd_2216_);
if (lean_obj_tag(v___x_2221_) == 0)
{
lean_object* v___x_2222_; lean_object* v___x_2224_; 
v___x_2222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2221_);
if (v_isShared_2219_ == 0)
{
lean_ctor_set(v___x_2218_, 0, v___x_2222_);
v___x_2224_ = v___x_2218_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v___x_2222_);
lean_ctor_set(v_reuseFailAlloc_2225_, 1, v_snd_2216_);
v___x_2224_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
return v___x_2224_;
}
}
else
{
lean_object* v_a_2226_; lean_object* v___x_2227_; lean_object* v___x_2229_; 
lean_dec(v_snd_2216_);
v_a_2226_ = lean_ctor_get(v___x_2221_, 0);
lean_inc(v_a_2226_);
lean_dec_ref_known(v___x_2221_, 1);
v___x_2227_ = lean_box(0);
if (v_isShared_2219_ == 0)
{
lean_ctor_set(v___x_2218_, 1, v_a_2226_);
lean_ctor_set(v___x_2218_, 0, v___x_2227_);
v___x_2229_ = v___x_2218_;
goto v_reusejp_2228_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v___x_2227_);
lean_ctor_set(v_reuseFailAlloc_2233_, 1, v_a_2226_);
v___x_2229_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2228_;
}
v_reusejp_2228_:
{
size_t v___x_2230_; size_t v___x_2231_; 
v___x_2230_ = ((size_t)1ULL);
v___x_2231_ = lean_usize_add(v_i_2213_, v___x_2230_);
v_i_2213_ = v___x_2231_;
v_b_2214_ = v___x_2229_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_init_2236_, lean_object* v_x_2237_, lean_object* v_as_2238_, lean_object* v_sz_2239_, lean_object* v_i_2240_, lean_object* v_b_2241_){
_start:
{
size_t v_sz_boxed_2242_; size_t v_i_boxed_2243_; lean_object* v_res_2244_; 
v_sz_boxed_2242_ = lean_unbox_usize(v_sz_2239_);
lean_dec(v_sz_2239_);
v_i_boxed_2243_ = lean_unbox_usize(v_i_2240_);
lean_dec(v_i_2240_);
v_res_2244_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(v_init_2236_, v_x_2237_, v_as_2238_, v_sz_boxed_2242_, v_i_boxed_2243_, v_b_2241_);
lean_dec_ref(v_as_2238_);
lean_dec(v_x_2237_);
lean_dec_ref(v_init_2236_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1___boxed(lean_object* v_init_2245_, lean_object* v_x_2246_, lean_object* v_n_2247_, lean_object* v_b_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_2245_, v_x_2246_, v_n_2247_, v_b_2248_);
lean_dec_ref(v_n_2247_);
lean_dec(v_x_2246_);
lean_dec_ref(v_init_2245_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(lean_object* v_x_2250_, lean_object* v_t_2251_, lean_object* v_init_2252_){
_start:
{
lean_object* v_root_2253_; lean_object* v_tail_2254_; lean_object* v___x_2255_; 
v_root_2253_ = lean_ctor_get(v_t_2251_, 0);
v_tail_2254_ = lean_ctor_get(v_t_2251_, 1);
lean_inc_ref(v_init_2252_);
v___x_2255_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_2252_, v_x_2250_, v_root_2253_, v_init_2252_);
lean_dec_ref(v_init_2252_);
if (lean_obj_tag(v___x_2255_) == 0)
{
lean_object* v_a_2256_; 
v_a_2256_ = lean_ctor_get(v___x_2255_, 0);
lean_inc(v_a_2256_);
lean_dec_ref_known(v___x_2255_, 1);
return v_a_2256_;
}
else
{
lean_object* v_a_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; size_t v_sz_2260_; size_t v___x_2261_; lean_object* v___x_2262_; lean_object* v_fst_2263_; 
v_a_2257_ = lean_ctor_get(v___x_2255_, 0);
lean_inc(v_a_2257_);
lean_dec_ref_known(v___x_2255_, 1);
v___x_2258_ = lean_box(0);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
lean_ctor_set(v___x_2259_, 1, v_a_2257_);
v_sz_2260_ = lean_array_size(v_tail_2254_);
v___x_2261_ = ((size_t)0ULL);
v___x_2262_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(v_x_2250_, v_tail_2254_, v_sz_2260_, v___x_2261_, v___x_2259_);
v_fst_2263_ = lean_ctor_get(v___x_2262_, 0);
if (lean_obj_tag(v_fst_2263_) == 0)
{
lean_object* v_snd_2264_; 
v_snd_2264_ = lean_ctor_get(v___x_2262_, 1);
lean_inc(v_snd_2264_);
lean_dec_ref(v___x_2262_);
return v_snd_2264_;
}
else
{
lean_object* v_val_2265_; 
lean_inc_ref(v_fst_2263_);
lean_dec_ref(v___x_2262_);
v_val_2265_ = lean_ctor_get(v_fst_2263_, 0);
lean_inc(v_val_2265_);
lean_dec_ref_known(v_fst_2263_, 1);
return v_val_2265_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0___boxed(lean_object* v_x_2266_, lean_object* v_t_2267_, lean_object* v_init_2268_){
_start:
{
lean_object* v_res_2269_; 
v_res_2269_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(v_x_2266_, v_t_2267_, v_init_2268_);
lean_dec_ref(v_t_2267_);
lean_dec(v_x_2266_);
return v_res_2269_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2270_ = lean_unsigned_to_nat(32u);
v___x_2271_ = lean_mk_empty_array_with_capacity(v___x_2270_);
v___x_2272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2272_, 0, v___x_2271_);
return v___x_2272_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1(void){
_start:
{
size_t v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v_cs_x27_2278_; 
v___x_2273_ = ((size_t)5ULL);
v___x_2274_ = lean_unsigned_to_nat(0u);
v___x_2275_ = lean_unsigned_to_nat(32u);
v___x_2276_ = lean_mk_empty_array_with_capacity(v___x_2275_);
v___x_2277_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0);
v_cs_x27_2278_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_cs_x27_2278_, 0, v___x_2277_);
lean_ctor_set(v_cs_x27_2278_, 1, v___x_2276_);
lean_ctor_set(v_cs_x27_2278_, 2, v___x_2274_);
lean_ctor_set(v_cs_x27_2278_, 3, v___x_2274_);
lean_ctor_set_usize(v_cs_x27_2278_, 4, v___x_2273_);
return v_cs_x27_2278_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3(void){
_start:
{
lean_object* v_todo_2281_; lean_object* v_cs_x27_2282_; lean_object* v___x_2283_; 
v_todo_2281_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__2));
v_cs_x27_2282_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1);
v___x_2283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2283_, 0, v_cs_x27_2282_);
lean_ctor_set(v___x_2283_, 1, v_todo_2281_);
return v___x_2283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(lean_object* v_x_2284_, lean_object* v_cs_2285_){
_start:
{
lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v_fst_2288_; lean_object* v_snd_2289_; lean_object* v___x_2291_; uint8_t v_isShared_2292_; uint8_t v_isSharedCheck_2296_; 
v___x_2286_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3);
v___x_2287_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(v_x_2284_, v_cs_2285_, v___x_2286_);
v_fst_2288_ = lean_ctor_get(v___x_2287_, 0);
v_snd_2289_ = lean_ctor_get(v___x_2287_, 1);
v_isSharedCheck_2296_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2296_ == 0)
{
v___x_2291_ = v___x_2287_;
v_isShared_2292_ = v_isSharedCheck_2296_;
goto v_resetjp_2290_;
}
else
{
lean_inc(v_snd_2289_);
lean_inc(v_fst_2288_);
lean_dec(v___x_2287_);
v___x_2291_ = lean_box(0);
v_isShared_2292_ = v_isSharedCheck_2296_;
goto v_resetjp_2290_;
}
v_resetjp_2290_:
{
lean_object* v___x_2294_; 
if (v_isShared_2292_ == 0)
{
v___x_2294_ = v___x_2291_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v_fst_2288_);
lean_ctor_set(v_reuseFailAlloc_2295_, 1, v_snd_2289_);
v___x_2294_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
return v___x_2294_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___boxed(lean_object* v_x_2297_, lean_object* v_cs_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2297_, v_cs_2298_);
lean_dec_ref(v_cs_2298_);
lean_dec(v_x_2297_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs(lean_object* v_x_2300_, lean_object* v_cs_2301_){
_start:
{
lean_object* v___x_2302_; 
v___x_2302_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2300_, v_cs_2301_);
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs___boxed(lean_object* v_x_2303_, lean_object* v_cs_2304_){
_start:
{
lean_object* v_res_2305_; 
v_res_2305_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs(v_x_2303_, v_cs_2304_);
lean_dec_ref(v_cs_2304_);
lean_dec(v_x_2303_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0(lean_object* v_a_2306_, lean_object* v_y_2307_, lean_object* v_fst_2308_, lean_object* v_s_2309_){
_start:
{
lean_object* v_structs_2310_; lean_object* v_typeIdOf_2311_; lean_object* v_exprToStructId_2312_; lean_object* v_exprToStructIdEntries_2313_; lean_object* v_forbiddenNatModules_2314_; lean_object* v_natStructs_2315_; lean_object* v_natTypeIdOf_2316_; lean_object* v_exprToNatStructId_2317_; lean_object* v___x_2318_; uint8_t v___x_2319_; 
v_structs_2310_ = lean_ctor_get(v_s_2309_, 0);
v_typeIdOf_2311_ = lean_ctor_get(v_s_2309_, 1);
v_exprToStructId_2312_ = lean_ctor_get(v_s_2309_, 2);
v_exprToStructIdEntries_2313_ = lean_ctor_get(v_s_2309_, 3);
v_forbiddenNatModules_2314_ = lean_ctor_get(v_s_2309_, 4);
v_natStructs_2315_ = lean_ctor_get(v_s_2309_, 5);
v_natTypeIdOf_2316_ = lean_ctor_get(v_s_2309_, 6);
v_exprToNatStructId_2317_ = lean_ctor_get(v_s_2309_, 7);
v___x_2318_ = lean_array_get_size(v_structs_2310_);
v___x_2319_ = lean_nat_dec_lt(v_a_2306_, v___x_2318_);
if (v___x_2319_ == 0)
{
lean_dec_ref(v_fst_2308_);
return v_s_2309_;
}
else
{
lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2381_; 
lean_inc_ref(v_exprToNatStructId_2317_);
lean_inc_ref(v_natTypeIdOf_2316_);
lean_inc_ref(v_natStructs_2315_);
lean_inc_ref(v_forbiddenNatModules_2314_);
lean_inc_ref(v_exprToStructIdEntries_2313_);
lean_inc_ref(v_exprToStructId_2312_);
lean_inc_ref(v_typeIdOf_2311_);
lean_inc_ref(v_structs_2310_);
v_isSharedCheck_2381_ = !lean_is_exclusive(v_s_2309_);
if (v_isSharedCheck_2381_ == 0)
{
lean_object* v_unused_2382_; lean_object* v_unused_2383_; lean_object* v_unused_2384_; lean_object* v_unused_2385_; lean_object* v_unused_2386_; lean_object* v_unused_2387_; lean_object* v_unused_2388_; lean_object* v_unused_2389_; 
v_unused_2382_ = lean_ctor_get(v_s_2309_, 7);
lean_dec(v_unused_2382_);
v_unused_2383_ = lean_ctor_get(v_s_2309_, 6);
lean_dec(v_unused_2383_);
v_unused_2384_ = lean_ctor_get(v_s_2309_, 5);
lean_dec(v_unused_2384_);
v_unused_2385_ = lean_ctor_get(v_s_2309_, 4);
lean_dec(v_unused_2385_);
v_unused_2386_ = lean_ctor_get(v_s_2309_, 3);
lean_dec(v_unused_2386_);
v_unused_2387_ = lean_ctor_get(v_s_2309_, 2);
lean_dec(v_unused_2387_);
v_unused_2388_ = lean_ctor_get(v_s_2309_, 1);
lean_dec(v_unused_2388_);
v_unused_2389_ = lean_ctor_get(v_s_2309_, 0);
lean_dec(v_unused_2389_);
v___x_2321_ = v_s_2309_;
v_isShared_2322_ = v_isSharedCheck_2381_;
goto v_resetjp_2320_;
}
else
{
lean_dec(v_s_2309_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2381_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v_v_2323_; lean_object* v_id_2324_; lean_object* v_ringId_x3f_2325_; lean_object* v_type_2326_; lean_object* v_u_2327_; lean_object* v_intModuleInst_2328_; lean_object* v_leInst_x3f_2329_; lean_object* v_ltInst_x3f_2330_; lean_object* v_lawfulOrderLTInst_x3f_2331_; lean_object* v_isPreorderInst_x3f_2332_; lean_object* v_orderedAddInst_x3f_2333_; lean_object* v_isLinearInst_x3f_2334_; lean_object* v_noNatDivInst_x3f_2335_; lean_object* v_ringInst_x3f_2336_; lean_object* v_commRingInst_x3f_2337_; lean_object* v_orderedRingInst_x3f_2338_; lean_object* v_fieldInst_x3f_2339_; lean_object* v_charInst_x3f_2340_; lean_object* v_zero_2341_; lean_object* v_ofNatZero_2342_; lean_object* v_one_x3f_2343_; lean_object* v_leFn_x3f_2344_; lean_object* v_ltFn_x3f_2345_; lean_object* v_addFn_2346_; lean_object* v_zsmulFn_2347_; lean_object* v_nsmulFn_2348_; lean_object* v_zsmulFn_x3f_2349_; lean_object* v_nsmulFn_x3f_2350_; lean_object* v_homomulFn_x3f_2351_; lean_object* v_subFn_2352_; lean_object* v_negFn_2353_; lean_object* v_vars_2354_; lean_object* v_varMap_2355_; lean_object* v_lowers_2356_; lean_object* v_uppers_2357_; lean_object* v_diseqs_2358_; lean_object* v_assignment_2359_; uint8_t v_caseSplits_2360_; lean_object* v_conflict_x3f_2361_; lean_object* v_diseqSplits_2362_; lean_object* v_elimEqs_2363_; lean_object* v_elimStack_2364_; lean_object* v_occurs_2365_; lean_object* v_ignored_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2380_; 
v_v_2323_ = lean_array_fget(v_structs_2310_, v_a_2306_);
v_id_2324_ = lean_ctor_get(v_v_2323_, 0);
v_ringId_x3f_2325_ = lean_ctor_get(v_v_2323_, 1);
v_type_2326_ = lean_ctor_get(v_v_2323_, 2);
v_u_2327_ = lean_ctor_get(v_v_2323_, 3);
v_intModuleInst_2328_ = lean_ctor_get(v_v_2323_, 4);
v_leInst_x3f_2329_ = lean_ctor_get(v_v_2323_, 5);
v_ltInst_x3f_2330_ = lean_ctor_get(v_v_2323_, 6);
v_lawfulOrderLTInst_x3f_2331_ = lean_ctor_get(v_v_2323_, 7);
v_isPreorderInst_x3f_2332_ = lean_ctor_get(v_v_2323_, 8);
v_orderedAddInst_x3f_2333_ = lean_ctor_get(v_v_2323_, 9);
v_isLinearInst_x3f_2334_ = lean_ctor_get(v_v_2323_, 10);
v_noNatDivInst_x3f_2335_ = lean_ctor_get(v_v_2323_, 11);
v_ringInst_x3f_2336_ = lean_ctor_get(v_v_2323_, 12);
v_commRingInst_x3f_2337_ = lean_ctor_get(v_v_2323_, 13);
v_orderedRingInst_x3f_2338_ = lean_ctor_get(v_v_2323_, 14);
v_fieldInst_x3f_2339_ = lean_ctor_get(v_v_2323_, 15);
v_charInst_x3f_2340_ = lean_ctor_get(v_v_2323_, 16);
v_zero_2341_ = lean_ctor_get(v_v_2323_, 17);
v_ofNatZero_2342_ = lean_ctor_get(v_v_2323_, 18);
v_one_x3f_2343_ = lean_ctor_get(v_v_2323_, 19);
v_leFn_x3f_2344_ = lean_ctor_get(v_v_2323_, 20);
v_ltFn_x3f_2345_ = lean_ctor_get(v_v_2323_, 21);
v_addFn_2346_ = lean_ctor_get(v_v_2323_, 22);
v_zsmulFn_2347_ = lean_ctor_get(v_v_2323_, 23);
v_nsmulFn_2348_ = lean_ctor_get(v_v_2323_, 24);
v_zsmulFn_x3f_2349_ = lean_ctor_get(v_v_2323_, 25);
v_nsmulFn_x3f_2350_ = lean_ctor_get(v_v_2323_, 26);
v_homomulFn_x3f_2351_ = lean_ctor_get(v_v_2323_, 27);
v_subFn_2352_ = lean_ctor_get(v_v_2323_, 28);
v_negFn_2353_ = lean_ctor_get(v_v_2323_, 29);
v_vars_2354_ = lean_ctor_get(v_v_2323_, 30);
v_varMap_2355_ = lean_ctor_get(v_v_2323_, 31);
v_lowers_2356_ = lean_ctor_get(v_v_2323_, 32);
v_uppers_2357_ = lean_ctor_get(v_v_2323_, 33);
v_diseqs_2358_ = lean_ctor_get(v_v_2323_, 34);
v_assignment_2359_ = lean_ctor_get(v_v_2323_, 35);
v_caseSplits_2360_ = lean_ctor_get_uint8(v_v_2323_, sizeof(void*)*42);
v_conflict_x3f_2361_ = lean_ctor_get(v_v_2323_, 36);
v_diseqSplits_2362_ = lean_ctor_get(v_v_2323_, 37);
v_elimEqs_2363_ = lean_ctor_get(v_v_2323_, 38);
v_elimStack_2364_ = lean_ctor_get(v_v_2323_, 39);
v_occurs_2365_ = lean_ctor_get(v_v_2323_, 40);
v_ignored_2366_ = lean_ctor_get(v_v_2323_, 41);
v_isSharedCheck_2380_ = !lean_is_exclusive(v_v_2323_);
if (v_isSharedCheck_2380_ == 0)
{
v___x_2368_ = v_v_2323_;
v_isShared_2369_ = v_isSharedCheck_2380_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_ignored_2366_);
lean_inc(v_occurs_2365_);
lean_inc(v_elimStack_2364_);
lean_inc(v_elimEqs_2363_);
lean_inc(v_diseqSplits_2362_);
lean_inc(v_conflict_x3f_2361_);
lean_inc(v_assignment_2359_);
lean_inc(v_diseqs_2358_);
lean_inc(v_uppers_2357_);
lean_inc(v_lowers_2356_);
lean_inc(v_varMap_2355_);
lean_inc(v_vars_2354_);
lean_inc(v_negFn_2353_);
lean_inc(v_subFn_2352_);
lean_inc(v_homomulFn_x3f_2351_);
lean_inc(v_nsmulFn_x3f_2350_);
lean_inc(v_zsmulFn_x3f_2349_);
lean_inc(v_nsmulFn_2348_);
lean_inc(v_zsmulFn_2347_);
lean_inc(v_addFn_2346_);
lean_inc(v_ltFn_x3f_2345_);
lean_inc(v_leFn_x3f_2344_);
lean_inc(v_one_x3f_2343_);
lean_inc(v_ofNatZero_2342_);
lean_inc(v_zero_2341_);
lean_inc(v_charInst_x3f_2340_);
lean_inc(v_fieldInst_x3f_2339_);
lean_inc(v_orderedRingInst_x3f_2338_);
lean_inc(v_commRingInst_x3f_2337_);
lean_inc(v_ringInst_x3f_2336_);
lean_inc(v_noNatDivInst_x3f_2335_);
lean_inc(v_isLinearInst_x3f_2334_);
lean_inc(v_orderedAddInst_x3f_2333_);
lean_inc(v_isPreorderInst_x3f_2332_);
lean_inc(v_lawfulOrderLTInst_x3f_2331_);
lean_inc(v_ltInst_x3f_2330_);
lean_inc(v_leInst_x3f_2329_);
lean_inc(v_intModuleInst_2328_);
lean_inc(v_u_2327_);
lean_inc(v_type_2326_);
lean_inc(v_ringId_x3f_2325_);
lean_inc(v_id_2324_);
lean_dec(v_v_2323_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2380_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v___x_2370_; lean_object* v_xs_x27_2371_; lean_object* v___x_2372_; lean_object* v___x_2374_; 
v___x_2370_ = lean_box(0);
v_xs_x27_2371_ = lean_array_fset(v_structs_2310_, v_a_2306_, v___x_2370_);
v___x_2372_ = l_Lean_PersistentArray_set___redArg(v_lowers_2356_, v_y_2307_, v_fst_2308_);
if (v_isShared_2369_ == 0)
{
lean_ctor_set(v___x_2368_, 32, v___x_2372_);
v___x_2374_ = v___x_2368_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v_id_2324_);
lean_ctor_set(v_reuseFailAlloc_2379_, 1, v_ringId_x3f_2325_);
lean_ctor_set(v_reuseFailAlloc_2379_, 2, v_type_2326_);
lean_ctor_set(v_reuseFailAlloc_2379_, 3, v_u_2327_);
lean_ctor_set(v_reuseFailAlloc_2379_, 4, v_intModuleInst_2328_);
lean_ctor_set(v_reuseFailAlloc_2379_, 5, v_leInst_x3f_2329_);
lean_ctor_set(v_reuseFailAlloc_2379_, 6, v_ltInst_x3f_2330_);
lean_ctor_set(v_reuseFailAlloc_2379_, 7, v_lawfulOrderLTInst_x3f_2331_);
lean_ctor_set(v_reuseFailAlloc_2379_, 8, v_isPreorderInst_x3f_2332_);
lean_ctor_set(v_reuseFailAlloc_2379_, 9, v_orderedAddInst_x3f_2333_);
lean_ctor_set(v_reuseFailAlloc_2379_, 10, v_isLinearInst_x3f_2334_);
lean_ctor_set(v_reuseFailAlloc_2379_, 11, v_noNatDivInst_x3f_2335_);
lean_ctor_set(v_reuseFailAlloc_2379_, 12, v_ringInst_x3f_2336_);
lean_ctor_set(v_reuseFailAlloc_2379_, 13, v_commRingInst_x3f_2337_);
lean_ctor_set(v_reuseFailAlloc_2379_, 14, v_orderedRingInst_x3f_2338_);
lean_ctor_set(v_reuseFailAlloc_2379_, 15, v_fieldInst_x3f_2339_);
lean_ctor_set(v_reuseFailAlloc_2379_, 16, v_charInst_x3f_2340_);
lean_ctor_set(v_reuseFailAlloc_2379_, 17, v_zero_2341_);
lean_ctor_set(v_reuseFailAlloc_2379_, 18, v_ofNatZero_2342_);
lean_ctor_set(v_reuseFailAlloc_2379_, 19, v_one_x3f_2343_);
lean_ctor_set(v_reuseFailAlloc_2379_, 20, v_leFn_x3f_2344_);
lean_ctor_set(v_reuseFailAlloc_2379_, 21, v_ltFn_x3f_2345_);
lean_ctor_set(v_reuseFailAlloc_2379_, 22, v_addFn_2346_);
lean_ctor_set(v_reuseFailAlloc_2379_, 23, v_zsmulFn_2347_);
lean_ctor_set(v_reuseFailAlloc_2379_, 24, v_nsmulFn_2348_);
lean_ctor_set(v_reuseFailAlloc_2379_, 25, v_zsmulFn_x3f_2349_);
lean_ctor_set(v_reuseFailAlloc_2379_, 26, v_nsmulFn_x3f_2350_);
lean_ctor_set(v_reuseFailAlloc_2379_, 27, v_homomulFn_x3f_2351_);
lean_ctor_set(v_reuseFailAlloc_2379_, 28, v_subFn_2352_);
lean_ctor_set(v_reuseFailAlloc_2379_, 29, v_negFn_2353_);
lean_ctor_set(v_reuseFailAlloc_2379_, 30, v_vars_2354_);
lean_ctor_set(v_reuseFailAlloc_2379_, 31, v_varMap_2355_);
lean_ctor_set(v_reuseFailAlloc_2379_, 32, v___x_2372_);
lean_ctor_set(v_reuseFailAlloc_2379_, 33, v_uppers_2357_);
lean_ctor_set(v_reuseFailAlloc_2379_, 34, v_diseqs_2358_);
lean_ctor_set(v_reuseFailAlloc_2379_, 35, v_assignment_2359_);
lean_ctor_set(v_reuseFailAlloc_2379_, 36, v_conflict_x3f_2361_);
lean_ctor_set(v_reuseFailAlloc_2379_, 37, v_diseqSplits_2362_);
lean_ctor_set(v_reuseFailAlloc_2379_, 38, v_elimEqs_2363_);
lean_ctor_set(v_reuseFailAlloc_2379_, 39, v_elimStack_2364_);
lean_ctor_set(v_reuseFailAlloc_2379_, 40, v_occurs_2365_);
lean_ctor_set(v_reuseFailAlloc_2379_, 41, v_ignored_2366_);
lean_ctor_set_uint8(v_reuseFailAlloc_2379_, sizeof(void*)*42, v_caseSplits_2360_);
v___x_2374_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
lean_object* v___x_2375_; lean_object* v___x_2377_; 
v___x_2375_ = lean_array_fset(v_xs_x27_2371_, v_a_2306_, v___x_2374_);
if (v_isShared_2322_ == 0)
{
lean_ctor_set(v___x_2321_, 0, v___x_2375_);
v___x_2377_ = v___x_2321_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v___x_2375_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v_typeIdOf_2311_);
lean_ctor_set(v_reuseFailAlloc_2378_, 2, v_exprToStructId_2312_);
lean_ctor_set(v_reuseFailAlloc_2378_, 3, v_exprToStructIdEntries_2313_);
lean_ctor_set(v_reuseFailAlloc_2378_, 4, v_forbiddenNatModules_2314_);
lean_ctor_set(v_reuseFailAlloc_2378_, 5, v_natStructs_2315_);
lean_ctor_set(v_reuseFailAlloc_2378_, 6, v_natTypeIdOf_2316_);
lean_ctor_set(v_reuseFailAlloc_2378_, 7, v_exprToNatStructId_2317_);
v___x_2377_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
return v___x_2377_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0___boxed(lean_object* v_a_2390_, lean_object* v_y_2391_, lean_object* v_fst_2392_, lean_object* v_s_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0(v_a_2390_, v_y_2391_, v_fst_2392_, v_s_2393_);
lean_dec(v_y_2391_);
lean_dec(v_a_2390_);
return v_res_2394_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0(void){
_start:
{
lean_object* v___x_2395_; 
v___x_2395_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_2395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(lean_object* v_a_2396_, lean_object* v_x_2397_, lean_object* v_c_2398_, lean_object* v_y_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_){
_start:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; 
v___x_2412_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
v___x_2413_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_, v_a_2410_);
if (lean_obj_tag(v___x_2413_) == 0)
{
lean_object* v_a_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2447_; 
v_a_2414_ = lean_ctor_get(v___x_2413_, 0);
v_isSharedCheck_2447_ = !lean_is_exclusive(v___x_2413_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2416_ = v___x_2413_;
v_isShared_2417_ = v_isSharedCheck_2447_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_a_2414_);
lean_dec(v___x_2413_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2447_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
uint8_t v___x_2418_; 
v___x_2418_ = lean_unbox(v_a_2414_);
lean_dec(v_a_2414_);
if (v___x_2418_ == 0)
{
lean_object* v___x_2419_; 
lean_del_object(v___x_2416_);
v___x_2419_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_, v_a_2410_);
if (lean_obj_tag(v___x_2419_) == 0)
{
lean_object* v_a_2420_; lean_object* v___y_2422_; lean_object* v_lowers_2430_; lean_object* v_size_2431_; uint8_t v___x_2432_; 
v_a_2420_ = lean_ctor_get(v___x_2419_, 0);
lean_inc(v_a_2420_);
lean_dec_ref_known(v___x_2419_, 1);
v_lowers_2430_ = lean_ctor_get(v_a_2420_, 32);
lean_inc_ref(v_lowers_2430_);
lean_dec(v_a_2420_);
v_size_2431_ = lean_ctor_get(v_lowers_2430_, 2);
v___x_2432_ = lean_nat_dec_lt(v_y_2399_, v_size_2431_);
if (v___x_2432_ == 0)
{
lean_object* v___x_2433_; 
lean_dec_ref(v_lowers_2430_);
v___x_2433_ = l_outOfBounds___redArg(v___x_2412_);
v___y_2422_ = v___x_2433_;
goto v___jp_2421_;
}
else
{
lean_object* v___x_2434_; 
v___x_2434_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2412_, v_lowers_2430_, v_y_2399_);
lean_dec_ref(v_lowers_2430_);
v___y_2422_ = v___x_2434_;
goto v___jp_2421_;
}
v___jp_2421_:
{
lean_object* v___x_2423_; lean_object* v_fst_2424_; lean_object* v_snd_2425_; lean_object* v___f_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; 
v___x_2423_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2397_, v___y_2422_);
lean_dec_ref(v___y_2422_);
v_fst_2424_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_fst_2424_);
v_snd_2425_ = lean_ctor_get(v___x_2423_, 1);
lean_inc(v_snd_2425_);
lean_dec_ref(v___x_2423_);
lean_inc(v_a_2400_);
v___f_2426_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2426_, 0, v_a_2400_);
lean_closure_set(v___f_2426_, 1, v_y_2399_);
lean_closure_set(v___f_2426_, 2, v_fst_2424_);
v___x_2427_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2428_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2427_, v___f_2426_, v_a_2401_);
if (lean_obj_tag(v___x_2428_) == 0)
{
lean_object* v___x_2429_; 
lean_dec_ref_known(v___x_2428_, 1);
v___x_2429_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_2396_, v_x_2397_, v_c_2398_, v_snd_2425_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_, v_a_2410_);
lean_dec(v_snd_2425_);
return v___x_2429_;
}
else
{
lean_dec(v_snd_2425_);
lean_dec_ref(v_c_2398_);
lean_dec(v_x_2397_);
lean_dec(v_a_2396_);
return v___x_2428_;
}
}
}
else
{
lean_object* v_a_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2442_; 
lean_dec(v_y_2399_);
lean_dec_ref(v_c_2398_);
lean_dec(v_x_2397_);
lean_dec(v_a_2396_);
v_a_2435_ = lean_ctor_get(v___x_2419_, 0);
v_isSharedCheck_2442_ = !lean_is_exclusive(v___x_2419_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2437_ = v___x_2419_;
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_a_2435_);
lean_dec(v___x_2419_);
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
else
{
lean_object* v___x_2443_; lean_object* v___x_2445_; 
lean_dec(v_y_2399_);
lean_dec_ref(v_c_2398_);
lean_dec(v_x_2397_);
lean_dec(v_a_2396_);
v___x_2443_ = lean_box(0);
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 0, v___x_2443_);
v___x_2445_ = v___x_2416_;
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
lean_dec(v_y_2399_);
lean_dec_ref(v_c_2398_);
lean_dec(v_x_2397_);
lean_dec(v_a_2396_);
v_a_2448_ = lean_ctor_get(v___x_2413_, 0);
v_isSharedCheck_2455_ = !lean_is_exclusive(v___x_2413_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2450_ = v___x_2413_;
v_isShared_2451_ = v_isSharedCheck_2455_;
goto v_resetjp_2449_;
}
else
{
lean_inc(v_a_2448_);
lean_dec(v___x_2413_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___boxed(lean_object* v_a_2456_, lean_object* v_x_2457_, lean_object* v_c_2458_, lean_object* v_y_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_){
_start:
{
lean_object* v_res_2472_; 
v_res_2472_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(v_a_2456_, v_x_2457_, v_c_2458_, v_y_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_, v_a_2464_, v_a_2465_, v_a_2466_, v_a_2467_, v_a_2468_, v_a_2469_, v_a_2470_);
lean_dec(v_a_2470_);
lean_dec_ref(v_a_2469_);
lean_dec(v_a_2468_);
lean_dec_ref(v_a_2467_);
lean_dec(v_a_2466_);
lean_dec_ref(v_a_2465_);
lean_dec(v_a_2464_);
lean_dec_ref(v_a_2463_);
lean_dec(v_a_2462_);
lean_dec(v_a_2461_);
lean_dec(v_a_2460_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(lean_object* v_a_2473_, lean_object* v_y_2474_, lean_object* v_fst_2475_, lean_object* v_s_2476_){
_start:
{
lean_object* v_structs_2477_; lean_object* v_typeIdOf_2478_; lean_object* v_exprToStructId_2479_; lean_object* v_exprToStructIdEntries_2480_; lean_object* v_forbiddenNatModules_2481_; lean_object* v_natStructs_2482_; lean_object* v_natTypeIdOf_2483_; lean_object* v_exprToNatStructId_2484_; lean_object* v___x_2485_; uint8_t v___x_2486_; 
v_structs_2477_ = lean_ctor_get(v_s_2476_, 0);
v_typeIdOf_2478_ = lean_ctor_get(v_s_2476_, 1);
v_exprToStructId_2479_ = lean_ctor_get(v_s_2476_, 2);
v_exprToStructIdEntries_2480_ = lean_ctor_get(v_s_2476_, 3);
v_forbiddenNatModules_2481_ = lean_ctor_get(v_s_2476_, 4);
v_natStructs_2482_ = lean_ctor_get(v_s_2476_, 5);
v_natTypeIdOf_2483_ = lean_ctor_get(v_s_2476_, 6);
v_exprToNatStructId_2484_ = lean_ctor_get(v_s_2476_, 7);
v___x_2485_ = lean_array_get_size(v_structs_2477_);
v___x_2486_ = lean_nat_dec_lt(v_a_2473_, v___x_2485_);
if (v___x_2486_ == 0)
{
lean_dec_ref(v_fst_2475_);
return v_s_2476_;
}
else
{
lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2548_; 
lean_inc_ref(v_exprToNatStructId_2484_);
lean_inc_ref(v_natTypeIdOf_2483_);
lean_inc_ref(v_natStructs_2482_);
lean_inc_ref(v_forbiddenNatModules_2481_);
lean_inc_ref(v_exprToStructIdEntries_2480_);
lean_inc_ref(v_exprToStructId_2479_);
lean_inc_ref(v_typeIdOf_2478_);
lean_inc_ref(v_structs_2477_);
v_isSharedCheck_2548_ = !lean_is_exclusive(v_s_2476_);
if (v_isSharedCheck_2548_ == 0)
{
lean_object* v_unused_2549_; lean_object* v_unused_2550_; lean_object* v_unused_2551_; lean_object* v_unused_2552_; lean_object* v_unused_2553_; lean_object* v_unused_2554_; lean_object* v_unused_2555_; lean_object* v_unused_2556_; 
v_unused_2549_ = lean_ctor_get(v_s_2476_, 7);
lean_dec(v_unused_2549_);
v_unused_2550_ = lean_ctor_get(v_s_2476_, 6);
lean_dec(v_unused_2550_);
v_unused_2551_ = lean_ctor_get(v_s_2476_, 5);
lean_dec(v_unused_2551_);
v_unused_2552_ = lean_ctor_get(v_s_2476_, 4);
lean_dec(v_unused_2552_);
v_unused_2553_ = lean_ctor_get(v_s_2476_, 3);
lean_dec(v_unused_2553_);
v_unused_2554_ = lean_ctor_get(v_s_2476_, 2);
lean_dec(v_unused_2554_);
v_unused_2555_ = lean_ctor_get(v_s_2476_, 1);
lean_dec(v_unused_2555_);
v_unused_2556_ = lean_ctor_get(v_s_2476_, 0);
lean_dec(v_unused_2556_);
v___x_2488_ = v_s_2476_;
v_isShared_2489_ = v_isSharedCheck_2548_;
goto v_resetjp_2487_;
}
else
{
lean_dec(v_s_2476_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2548_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v_v_2490_; lean_object* v_id_2491_; lean_object* v_ringId_x3f_2492_; lean_object* v_type_2493_; lean_object* v_u_2494_; lean_object* v_intModuleInst_2495_; lean_object* v_leInst_x3f_2496_; lean_object* v_ltInst_x3f_2497_; lean_object* v_lawfulOrderLTInst_x3f_2498_; lean_object* v_isPreorderInst_x3f_2499_; lean_object* v_orderedAddInst_x3f_2500_; lean_object* v_isLinearInst_x3f_2501_; lean_object* v_noNatDivInst_x3f_2502_; lean_object* v_ringInst_x3f_2503_; lean_object* v_commRingInst_x3f_2504_; lean_object* v_orderedRingInst_x3f_2505_; lean_object* v_fieldInst_x3f_2506_; lean_object* v_charInst_x3f_2507_; lean_object* v_zero_2508_; lean_object* v_ofNatZero_2509_; lean_object* v_one_x3f_2510_; lean_object* v_leFn_x3f_2511_; lean_object* v_ltFn_x3f_2512_; lean_object* v_addFn_2513_; lean_object* v_zsmulFn_2514_; lean_object* v_nsmulFn_2515_; lean_object* v_zsmulFn_x3f_2516_; lean_object* v_nsmulFn_x3f_2517_; lean_object* v_homomulFn_x3f_2518_; lean_object* v_subFn_2519_; lean_object* v_negFn_2520_; lean_object* v_vars_2521_; lean_object* v_varMap_2522_; lean_object* v_lowers_2523_; lean_object* v_uppers_2524_; lean_object* v_diseqs_2525_; lean_object* v_assignment_2526_; uint8_t v_caseSplits_2527_; lean_object* v_conflict_x3f_2528_; lean_object* v_diseqSplits_2529_; lean_object* v_elimEqs_2530_; lean_object* v_elimStack_2531_; lean_object* v_occurs_2532_; lean_object* v_ignored_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2547_; 
v_v_2490_ = lean_array_fget(v_structs_2477_, v_a_2473_);
v_id_2491_ = lean_ctor_get(v_v_2490_, 0);
v_ringId_x3f_2492_ = lean_ctor_get(v_v_2490_, 1);
v_type_2493_ = lean_ctor_get(v_v_2490_, 2);
v_u_2494_ = lean_ctor_get(v_v_2490_, 3);
v_intModuleInst_2495_ = lean_ctor_get(v_v_2490_, 4);
v_leInst_x3f_2496_ = lean_ctor_get(v_v_2490_, 5);
v_ltInst_x3f_2497_ = lean_ctor_get(v_v_2490_, 6);
v_lawfulOrderLTInst_x3f_2498_ = lean_ctor_get(v_v_2490_, 7);
v_isPreorderInst_x3f_2499_ = lean_ctor_get(v_v_2490_, 8);
v_orderedAddInst_x3f_2500_ = lean_ctor_get(v_v_2490_, 9);
v_isLinearInst_x3f_2501_ = lean_ctor_get(v_v_2490_, 10);
v_noNatDivInst_x3f_2502_ = lean_ctor_get(v_v_2490_, 11);
v_ringInst_x3f_2503_ = lean_ctor_get(v_v_2490_, 12);
v_commRingInst_x3f_2504_ = lean_ctor_get(v_v_2490_, 13);
v_orderedRingInst_x3f_2505_ = lean_ctor_get(v_v_2490_, 14);
v_fieldInst_x3f_2506_ = lean_ctor_get(v_v_2490_, 15);
v_charInst_x3f_2507_ = lean_ctor_get(v_v_2490_, 16);
v_zero_2508_ = lean_ctor_get(v_v_2490_, 17);
v_ofNatZero_2509_ = lean_ctor_get(v_v_2490_, 18);
v_one_x3f_2510_ = lean_ctor_get(v_v_2490_, 19);
v_leFn_x3f_2511_ = lean_ctor_get(v_v_2490_, 20);
v_ltFn_x3f_2512_ = lean_ctor_get(v_v_2490_, 21);
v_addFn_2513_ = lean_ctor_get(v_v_2490_, 22);
v_zsmulFn_2514_ = lean_ctor_get(v_v_2490_, 23);
v_nsmulFn_2515_ = lean_ctor_get(v_v_2490_, 24);
v_zsmulFn_x3f_2516_ = lean_ctor_get(v_v_2490_, 25);
v_nsmulFn_x3f_2517_ = lean_ctor_get(v_v_2490_, 26);
v_homomulFn_x3f_2518_ = lean_ctor_get(v_v_2490_, 27);
v_subFn_2519_ = lean_ctor_get(v_v_2490_, 28);
v_negFn_2520_ = lean_ctor_get(v_v_2490_, 29);
v_vars_2521_ = lean_ctor_get(v_v_2490_, 30);
v_varMap_2522_ = lean_ctor_get(v_v_2490_, 31);
v_lowers_2523_ = lean_ctor_get(v_v_2490_, 32);
v_uppers_2524_ = lean_ctor_get(v_v_2490_, 33);
v_diseqs_2525_ = lean_ctor_get(v_v_2490_, 34);
v_assignment_2526_ = lean_ctor_get(v_v_2490_, 35);
v_caseSplits_2527_ = lean_ctor_get_uint8(v_v_2490_, sizeof(void*)*42);
v_conflict_x3f_2528_ = lean_ctor_get(v_v_2490_, 36);
v_diseqSplits_2529_ = lean_ctor_get(v_v_2490_, 37);
v_elimEqs_2530_ = lean_ctor_get(v_v_2490_, 38);
v_elimStack_2531_ = lean_ctor_get(v_v_2490_, 39);
v_occurs_2532_ = lean_ctor_get(v_v_2490_, 40);
v_ignored_2533_ = lean_ctor_get(v_v_2490_, 41);
v_isSharedCheck_2547_ = !lean_is_exclusive(v_v_2490_);
if (v_isSharedCheck_2547_ == 0)
{
v___x_2535_ = v_v_2490_;
v_isShared_2536_ = v_isSharedCheck_2547_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_ignored_2533_);
lean_inc(v_occurs_2532_);
lean_inc(v_elimStack_2531_);
lean_inc(v_elimEqs_2530_);
lean_inc(v_diseqSplits_2529_);
lean_inc(v_conflict_x3f_2528_);
lean_inc(v_assignment_2526_);
lean_inc(v_diseqs_2525_);
lean_inc(v_uppers_2524_);
lean_inc(v_lowers_2523_);
lean_inc(v_varMap_2522_);
lean_inc(v_vars_2521_);
lean_inc(v_negFn_2520_);
lean_inc(v_subFn_2519_);
lean_inc(v_homomulFn_x3f_2518_);
lean_inc(v_nsmulFn_x3f_2517_);
lean_inc(v_zsmulFn_x3f_2516_);
lean_inc(v_nsmulFn_2515_);
lean_inc(v_zsmulFn_2514_);
lean_inc(v_addFn_2513_);
lean_inc(v_ltFn_x3f_2512_);
lean_inc(v_leFn_x3f_2511_);
lean_inc(v_one_x3f_2510_);
lean_inc(v_ofNatZero_2509_);
lean_inc(v_zero_2508_);
lean_inc(v_charInst_x3f_2507_);
lean_inc(v_fieldInst_x3f_2506_);
lean_inc(v_orderedRingInst_x3f_2505_);
lean_inc(v_commRingInst_x3f_2504_);
lean_inc(v_ringInst_x3f_2503_);
lean_inc(v_noNatDivInst_x3f_2502_);
lean_inc(v_isLinearInst_x3f_2501_);
lean_inc(v_orderedAddInst_x3f_2500_);
lean_inc(v_isPreorderInst_x3f_2499_);
lean_inc(v_lawfulOrderLTInst_x3f_2498_);
lean_inc(v_ltInst_x3f_2497_);
lean_inc(v_leInst_x3f_2496_);
lean_inc(v_intModuleInst_2495_);
lean_inc(v_u_2494_);
lean_inc(v_type_2493_);
lean_inc(v_ringId_x3f_2492_);
lean_inc(v_id_2491_);
lean_dec(v_v_2490_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2547_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
lean_object* v___x_2537_; lean_object* v_xs_x27_2538_; lean_object* v___x_2539_; lean_object* v___x_2541_; 
v___x_2537_ = lean_box(0);
v_xs_x27_2538_ = lean_array_fset(v_structs_2477_, v_a_2473_, v___x_2537_);
v___x_2539_ = l_Lean_PersistentArray_set___redArg(v_uppers_2524_, v_y_2474_, v_fst_2475_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 33, v___x_2539_);
v___x_2541_ = v___x_2535_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v_id_2491_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v_ringId_x3f_2492_);
lean_ctor_set(v_reuseFailAlloc_2546_, 2, v_type_2493_);
lean_ctor_set(v_reuseFailAlloc_2546_, 3, v_u_2494_);
lean_ctor_set(v_reuseFailAlloc_2546_, 4, v_intModuleInst_2495_);
lean_ctor_set(v_reuseFailAlloc_2546_, 5, v_leInst_x3f_2496_);
lean_ctor_set(v_reuseFailAlloc_2546_, 6, v_ltInst_x3f_2497_);
lean_ctor_set(v_reuseFailAlloc_2546_, 7, v_lawfulOrderLTInst_x3f_2498_);
lean_ctor_set(v_reuseFailAlloc_2546_, 8, v_isPreorderInst_x3f_2499_);
lean_ctor_set(v_reuseFailAlloc_2546_, 9, v_orderedAddInst_x3f_2500_);
lean_ctor_set(v_reuseFailAlloc_2546_, 10, v_isLinearInst_x3f_2501_);
lean_ctor_set(v_reuseFailAlloc_2546_, 11, v_noNatDivInst_x3f_2502_);
lean_ctor_set(v_reuseFailAlloc_2546_, 12, v_ringInst_x3f_2503_);
lean_ctor_set(v_reuseFailAlloc_2546_, 13, v_commRingInst_x3f_2504_);
lean_ctor_set(v_reuseFailAlloc_2546_, 14, v_orderedRingInst_x3f_2505_);
lean_ctor_set(v_reuseFailAlloc_2546_, 15, v_fieldInst_x3f_2506_);
lean_ctor_set(v_reuseFailAlloc_2546_, 16, v_charInst_x3f_2507_);
lean_ctor_set(v_reuseFailAlloc_2546_, 17, v_zero_2508_);
lean_ctor_set(v_reuseFailAlloc_2546_, 18, v_ofNatZero_2509_);
lean_ctor_set(v_reuseFailAlloc_2546_, 19, v_one_x3f_2510_);
lean_ctor_set(v_reuseFailAlloc_2546_, 20, v_leFn_x3f_2511_);
lean_ctor_set(v_reuseFailAlloc_2546_, 21, v_ltFn_x3f_2512_);
lean_ctor_set(v_reuseFailAlloc_2546_, 22, v_addFn_2513_);
lean_ctor_set(v_reuseFailAlloc_2546_, 23, v_zsmulFn_2514_);
lean_ctor_set(v_reuseFailAlloc_2546_, 24, v_nsmulFn_2515_);
lean_ctor_set(v_reuseFailAlloc_2546_, 25, v_zsmulFn_x3f_2516_);
lean_ctor_set(v_reuseFailAlloc_2546_, 26, v_nsmulFn_x3f_2517_);
lean_ctor_set(v_reuseFailAlloc_2546_, 27, v_homomulFn_x3f_2518_);
lean_ctor_set(v_reuseFailAlloc_2546_, 28, v_subFn_2519_);
lean_ctor_set(v_reuseFailAlloc_2546_, 29, v_negFn_2520_);
lean_ctor_set(v_reuseFailAlloc_2546_, 30, v_vars_2521_);
lean_ctor_set(v_reuseFailAlloc_2546_, 31, v_varMap_2522_);
lean_ctor_set(v_reuseFailAlloc_2546_, 32, v_lowers_2523_);
lean_ctor_set(v_reuseFailAlloc_2546_, 33, v___x_2539_);
lean_ctor_set(v_reuseFailAlloc_2546_, 34, v_diseqs_2525_);
lean_ctor_set(v_reuseFailAlloc_2546_, 35, v_assignment_2526_);
lean_ctor_set(v_reuseFailAlloc_2546_, 36, v_conflict_x3f_2528_);
lean_ctor_set(v_reuseFailAlloc_2546_, 37, v_diseqSplits_2529_);
lean_ctor_set(v_reuseFailAlloc_2546_, 38, v_elimEqs_2530_);
lean_ctor_set(v_reuseFailAlloc_2546_, 39, v_elimStack_2531_);
lean_ctor_set(v_reuseFailAlloc_2546_, 40, v_occurs_2532_);
lean_ctor_set(v_reuseFailAlloc_2546_, 41, v_ignored_2533_);
lean_ctor_set_uint8(v_reuseFailAlloc_2546_, sizeof(void*)*42, v_caseSplits_2527_);
v___x_2541_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
lean_object* v___x_2542_; lean_object* v___x_2544_; 
v___x_2542_ = lean_array_fset(v_xs_x27_2538_, v_a_2473_, v___x_2541_);
if (v_isShared_2489_ == 0)
{
lean_ctor_set(v___x_2488_, 0, v___x_2542_);
v___x_2544_ = v___x_2488_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v___x_2542_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v_typeIdOf_2478_);
lean_ctor_set(v_reuseFailAlloc_2545_, 2, v_exprToStructId_2479_);
lean_ctor_set(v_reuseFailAlloc_2545_, 3, v_exprToStructIdEntries_2480_);
lean_ctor_set(v_reuseFailAlloc_2545_, 4, v_forbiddenNatModules_2481_);
lean_ctor_set(v_reuseFailAlloc_2545_, 5, v_natStructs_2482_);
lean_ctor_set(v_reuseFailAlloc_2545_, 6, v_natTypeIdOf_2483_);
lean_ctor_set(v_reuseFailAlloc_2545_, 7, v_exprToNatStructId_2484_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed(lean_object* v_a_2557_, lean_object* v_y_2558_, lean_object* v_fst_2559_, lean_object* v_s_2560_){
_start:
{
lean_object* v_res_2561_; 
v_res_2561_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(v_a_2557_, v_y_2558_, v_fst_2559_, v_s_2560_);
lean_dec(v_y_2558_);
lean_dec(v_a_2557_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(lean_object* v_a_2562_, lean_object* v_x_2563_, lean_object* v_c_2564_, lean_object* v_y_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_){
_start:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; 
v___x_2578_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
v___x_2579_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
if (lean_obj_tag(v___x_2579_) == 0)
{
lean_object* v_a_2580_; lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2613_; 
v_a_2580_ = lean_ctor_get(v___x_2579_, 0);
v_isSharedCheck_2613_ = !lean_is_exclusive(v___x_2579_);
if (v_isSharedCheck_2613_ == 0)
{
v___x_2582_ = v___x_2579_;
v_isShared_2583_ = v_isSharedCheck_2613_;
goto v_resetjp_2581_;
}
else
{
lean_inc(v_a_2580_);
lean_dec(v___x_2579_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2613_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
uint8_t v___x_2584_; 
v___x_2584_ = lean_unbox(v_a_2580_);
lean_dec(v_a_2580_);
if (v___x_2584_ == 0)
{
lean_object* v___x_2585_; 
lean_del_object(v___x_2582_);
v___x_2585_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
if (lean_obj_tag(v___x_2585_) == 0)
{
lean_object* v_a_2586_; lean_object* v___y_2588_; lean_object* v_uppers_2596_; lean_object* v_size_2597_; uint8_t v___x_2598_; 
v_a_2586_ = lean_ctor_get(v___x_2585_, 0);
lean_inc(v_a_2586_);
lean_dec_ref_known(v___x_2585_, 1);
v_uppers_2596_ = lean_ctor_get(v_a_2586_, 33);
lean_inc_ref(v_uppers_2596_);
lean_dec(v_a_2586_);
v_size_2597_ = lean_ctor_get(v_uppers_2596_, 2);
v___x_2598_ = lean_nat_dec_lt(v_y_2565_, v_size_2597_);
if (v___x_2598_ == 0)
{
lean_object* v___x_2599_; 
lean_dec_ref(v_uppers_2596_);
v___x_2599_ = l_outOfBounds___redArg(v___x_2578_);
v___y_2588_ = v___x_2599_;
goto v___jp_2587_;
}
else
{
lean_object* v___x_2600_; 
v___x_2600_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2578_, v_uppers_2596_, v_y_2565_);
lean_dec_ref(v_uppers_2596_);
v___y_2588_ = v___x_2600_;
goto v___jp_2587_;
}
v___jp_2587_:
{
lean_object* v___x_2589_; lean_object* v_fst_2590_; lean_object* v_snd_2591_; lean_object* v___f_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2589_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2563_, v___y_2588_);
lean_dec_ref(v___y_2588_);
v_fst_2590_ = lean_ctor_get(v___x_2589_, 0);
lean_inc(v_fst_2590_);
v_snd_2591_ = lean_ctor_get(v___x_2589_, 1);
lean_inc(v_snd_2591_);
lean_dec_ref(v___x_2589_);
lean_inc(v_a_2566_);
v___f_2592_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2592_, 0, v_a_2566_);
lean_closure_set(v___f_2592_, 1, v_y_2565_);
lean_closure_set(v___f_2592_, 2, v_fst_2590_);
v___x_2593_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2594_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2593_, v___f_2592_, v_a_2567_);
if (lean_obj_tag(v___x_2594_) == 0)
{
lean_object* v___x_2595_; 
lean_dec_ref_known(v___x_2594_, 1);
v___x_2595_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_2562_, v_x_2563_, v_c_2564_, v_snd_2591_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
lean_dec(v_snd_2591_);
return v___x_2595_;
}
else
{
lean_dec(v_snd_2591_);
lean_dec_ref(v_c_2564_);
lean_dec(v_x_2563_);
lean_dec(v_a_2562_);
return v___x_2594_;
}
}
}
else
{
lean_object* v_a_2601_; lean_object* v___x_2603_; uint8_t v_isShared_2604_; uint8_t v_isSharedCheck_2608_; 
lean_dec(v_y_2565_);
lean_dec_ref(v_c_2564_);
lean_dec(v_x_2563_);
lean_dec(v_a_2562_);
v_a_2601_ = lean_ctor_get(v___x_2585_, 0);
v_isSharedCheck_2608_ = !lean_is_exclusive(v___x_2585_);
if (v_isSharedCheck_2608_ == 0)
{
v___x_2603_ = v___x_2585_;
v_isShared_2604_ = v_isSharedCheck_2608_;
goto v_resetjp_2602_;
}
else
{
lean_inc(v_a_2601_);
lean_dec(v___x_2585_);
v___x_2603_ = lean_box(0);
v_isShared_2604_ = v_isSharedCheck_2608_;
goto v_resetjp_2602_;
}
v_resetjp_2602_:
{
lean_object* v___x_2606_; 
if (v_isShared_2604_ == 0)
{
v___x_2606_ = v___x_2603_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v_a_2601_);
v___x_2606_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
return v___x_2606_;
}
}
}
}
else
{
lean_object* v___x_2609_; lean_object* v___x_2611_; 
lean_dec(v_y_2565_);
lean_dec_ref(v_c_2564_);
lean_dec(v_x_2563_);
lean_dec(v_a_2562_);
v___x_2609_ = lean_box(0);
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 0, v___x_2609_);
v___x_2611_ = v___x_2582_;
goto v_reusejp_2610_;
}
else
{
lean_object* v_reuseFailAlloc_2612_; 
v_reuseFailAlloc_2612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2612_, 0, v___x_2609_);
v___x_2611_ = v_reuseFailAlloc_2612_;
goto v_reusejp_2610_;
}
v_reusejp_2610_:
{
return v___x_2611_;
}
}
}
}
else
{
lean_object* v_a_2614_; lean_object* v___x_2616_; uint8_t v_isShared_2617_; uint8_t v_isSharedCheck_2621_; 
lean_dec(v_y_2565_);
lean_dec_ref(v_c_2564_);
lean_dec(v_x_2563_);
lean_dec(v_a_2562_);
v_a_2614_ = lean_ctor_get(v___x_2579_, 0);
v_isSharedCheck_2621_ = !lean_is_exclusive(v___x_2579_);
if (v_isSharedCheck_2621_ == 0)
{
v___x_2616_ = v___x_2579_;
v_isShared_2617_ = v_isSharedCheck_2621_;
goto v_resetjp_2615_;
}
else
{
lean_inc(v_a_2614_);
lean_dec(v___x_2579_);
v___x_2616_ = lean_box(0);
v_isShared_2617_ = v_isSharedCheck_2621_;
goto v_resetjp_2615_;
}
v_resetjp_2615_:
{
lean_object* v___x_2619_; 
if (v_isShared_2617_ == 0)
{
v___x_2619_ = v___x_2616_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2620_; 
v_reuseFailAlloc_2620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2620_, 0, v_a_2614_);
v___x_2619_ = v_reuseFailAlloc_2620_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
return v___x_2619_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___boxed(lean_object* v_a_2622_, lean_object* v_x_2623_, lean_object* v_c_2624_, lean_object* v_y_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(v_a_2622_, v_x_2623_, v_c_2624_, v_y_2625_, v_a_2626_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_);
lean_dec(v_a_2636_);
lean_dec_ref(v_a_2635_);
lean_dec(v_a_2634_);
lean_dec_ref(v_a_2633_);
lean_dec(v_a_2632_);
lean_dec_ref(v_a_2631_);
lean_dec(v_a_2630_);
lean_dec_ref(v_a_2629_);
lean_dec(v_a_2628_);
lean_dec(v_a_2627_);
lean_dec(v_a_2626_);
return v_res_2638_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0(lean_object* v___y_2639_, lean_object* v_a_2640_, lean_object* v_s_2641_){
_start:
{
lean_object* v_structs_2642_; lean_object* v_typeIdOf_2643_; lean_object* v_exprToStructId_2644_; lean_object* v_exprToStructIdEntries_2645_; lean_object* v_forbiddenNatModules_2646_; lean_object* v_natStructs_2647_; lean_object* v_natTypeIdOf_2648_; lean_object* v_exprToNatStructId_2649_; lean_object* v___x_2650_; uint8_t v___x_2651_; 
v_structs_2642_ = lean_ctor_get(v_s_2641_, 0);
v_typeIdOf_2643_ = lean_ctor_get(v_s_2641_, 1);
v_exprToStructId_2644_ = lean_ctor_get(v_s_2641_, 2);
v_exprToStructIdEntries_2645_ = lean_ctor_get(v_s_2641_, 3);
v_forbiddenNatModules_2646_ = lean_ctor_get(v_s_2641_, 4);
v_natStructs_2647_ = lean_ctor_get(v_s_2641_, 5);
v_natTypeIdOf_2648_ = lean_ctor_get(v_s_2641_, 6);
v_exprToNatStructId_2649_ = lean_ctor_get(v_s_2641_, 7);
v___x_2650_ = lean_array_get_size(v_structs_2642_);
v___x_2651_ = lean_nat_dec_lt(v___y_2639_, v___x_2650_);
if (v___x_2651_ == 0)
{
lean_dec_ref(v_a_2640_);
return v_s_2641_;
}
else
{
lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2713_; 
lean_inc_ref(v_exprToNatStructId_2649_);
lean_inc_ref(v_natTypeIdOf_2648_);
lean_inc_ref(v_natStructs_2647_);
lean_inc_ref(v_forbiddenNatModules_2646_);
lean_inc_ref(v_exprToStructIdEntries_2645_);
lean_inc_ref(v_exprToStructId_2644_);
lean_inc_ref(v_typeIdOf_2643_);
lean_inc_ref(v_structs_2642_);
v_isSharedCheck_2713_ = !lean_is_exclusive(v_s_2641_);
if (v_isSharedCheck_2713_ == 0)
{
lean_object* v_unused_2714_; lean_object* v_unused_2715_; lean_object* v_unused_2716_; lean_object* v_unused_2717_; lean_object* v_unused_2718_; lean_object* v_unused_2719_; lean_object* v_unused_2720_; lean_object* v_unused_2721_; 
v_unused_2714_ = lean_ctor_get(v_s_2641_, 7);
lean_dec(v_unused_2714_);
v_unused_2715_ = lean_ctor_get(v_s_2641_, 6);
lean_dec(v_unused_2715_);
v_unused_2716_ = lean_ctor_get(v_s_2641_, 5);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_s_2641_, 4);
lean_dec(v_unused_2717_);
v_unused_2718_ = lean_ctor_get(v_s_2641_, 3);
lean_dec(v_unused_2718_);
v_unused_2719_ = lean_ctor_get(v_s_2641_, 2);
lean_dec(v_unused_2719_);
v_unused_2720_ = lean_ctor_get(v_s_2641_, 1);
lean_dec(v_unused_2720_);
v_unused_2721_ = lean_ctor_get(v_s_2641_, 0);
lean_dec(v_unused_2721_);
v___x_2653_ = v_s_2641_;
v_isShared_2654_ = v_isSharedCheck_2713_;
goto v_resetjp_2652_;
}
else
{
lean_dec(v_s_2641_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2713_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
lean_object* v_v_2655_; lean_object* v_id_2656_; lean_object* v_ringId_x3f_2657_; lean_object* v_type_2658_; lean_object* v_u_2659_; lean_object* v_intModuleInst_2660_; lean_object* v_leInst_x3f_2661_; lean_object* v_ltInst_x3f_2662_; lean_object* v_lawfulOrderLTInst_x3f_2663_; lean_object* v_isPreorderInst_x3f_2664_; lean_object* v_orderedAddInst_x3f_2665_; lean_object* v_isLinearInst_x3f_2666_; lean_object* v_noNatDivInst_x3f_2667_; lean_object* v_ringInst_x3f_2668_; lean_object* v_commRingInst_x3f_2669_; lean_object* v_orderedRingInst_x3f_2670_; lean_object* v_fieldInst_x3f_2671_; lean_object* v_charInst_x3f_2672_; lean_object* v_zero_2673_; lean_object* v_ofNatZero_2674_; lean_object* v_one_x3f_2675_; lean_object* v_leFn_x3f_2676_; lean_object* v_ltFn_x3f_2677_; lean_object* v_addFn_2678_; lean_object* v_zsmulFn_2679_; lean_object* v_nsmulFn_2680_; lean_object* v_zsmulFn_x3f_2681_; lean_object* v_nsmulFn_x3f_2682_; lean_object* v_homomulFn_x3f_2683_; lean_object* v_subFn_2684_; lean_object* v_negFn_2685_; lean_object* v_vars_2686_; lean_object* v_varMap_2687_; lean_object* v_lowers_2688_; lean_object* v_uppers_2689_; lean_object* v_diseqs_2690_; lean_object* v_assignment_2691_; uint8_t v_caseSplits_2692_; lean_object* v_conflict_x3f_2693_; lean_object* v_diseqSplits_2694_; lean_object* v_elimEqs_2695_; lean_object* v_elimStack_2696_; lean_object* v_occurs_2697_; lean_object* v_ignored_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2712_; 
v_v_2655_ = lean_array_fget(v_structs_2642_, v___y_2639_);
v_id_2656_ = lean_ctor_get(v_v_2655_, 0);
v_ringId_x3f_2657_ = lean_ctor_get(v_v_2655_, 1);
v_type_2658_ = lean_ctor_get(v_v_2655_, 2);
v_u_2659_ = lean_ctor_get(v_v_2655_, 3);
v_intModuleInst_2660_ = lean_ctor_get(v_v_2655_, 4);
v_leInst_x3f_2661_ = lean_ctor_get(v_v_2655_, 5);
v_ltInst_x3f_2662_ = lean_ctor_get(v_v_2655_, 6);
v_lawfulOrderLTInst_x3f_2663_ = lean_ctor_get(v_v_2655_, 7);
v_isPreorderInst_x3f_2664_ = lean_ctor_get(v_v_2655_, 8);
v_orderedAddInst_x3f_2665_ = lean_ctor_get(v_v_2655_, 9);
v_isLinearInst_x3f_2666_ = lean_ctor_get(v_v_2655_, 10);
v_noNatDivInst_x3f_2667_ = lean_ctor_get(v_v_2655_, 11);
v_ringInst_x3f_2668_ = lean_ctor_get(v_v_2655_, 12);
v_commRingInst_x3f_2669_ = lean_ctor_get(v_v_2655_, 13);
v_orderedRingInst_x3f_2670_ = lean_ctor_get(v_v_2655_, 14);
v_fieldInst_x3f_2671_ = lean_ctor_get(v_v_2655_, 15);
v_charInst_x3f_2672_ = lean_ctor_get(v_v_2655_, 16);
v_zero_2673_ = lean_ctor_get(v_v_2655_, 17);
v_ofNatZero_2674_ = lean_ctor_get(v_v_2655_, 18);
v_one_x3f_2675_ = lean_ctor_get(v_v_2655_, 19);
v_leFn_x3f_2676_ = lean_ctor_get(v_v_2655_, 20);
v_ltFn_x3f_2677_ = lean_ctor_get(v_v_2655_, 21);
v_addFn_2678_ = lean_ctor_get(v_v_2655_, 22);
v_zsmulFn_2679_ = lean_ctor_get(v_v_2655_, 23);
v_nsmulFn_2680_ = lean_ctor_get(v_v_2655_, 24);
v_zsmulFn_x3f_2681_ = lean_ctor_get(v_v_2655_, 25);
v_nsmulFn_x3f_2682_ = lean_ctor_get(v_v_2655_, 26);
v_homomulFn_x3f_2683_ = lean_ctor_get(v_v_2655_, 27);
v_subFn_2684_ = lean_ctor_get(v_v_2655_, 28);
v_negFn_2685_ = lean_ctor_get(v_v_2655_, 29);
v_vars_2686_ = lean_ctor_get(v_v_2655_, 30);
v_varMap_2687_ = lean_ctor_get(v_v_2655_, 31);
v_lowers_2688_ = lean_ctor_get(v_v_2655_, 32);
v_uppers_2689_ = lean_ctor_get(v_v_2655_, 33);
v_diseqs_2690_ = lean_ctor_get(v_v_2655_, 34);
v_assignment_2691_ = lean_ctor_get(v_v_2655_, 35);
v_caseSplits_2692_ = lean_ctor_get_uint8(v_v_2655_, sizeof(void*)*42);
v_conflict_x3f_2693_ = lean_ctor_get(v_v_2655_, 36);
v_diseqSplits_2694_ = lean_ctor_get(v_v_2655_, 37);
v_elimEqs_2695_ = lean_ctor_get(v_v_2655_, 38);
v_elimStack_2696_ = lean_ctor_get(v_v_2655_, 39);
v_occurs_2697_ = lean_ctor_get(v_v_2655_, 40);
v_ignored_2698_ = lean_ctor_get(v_v_2655_, 41);
v_isSharedCheck_2712_ = !lean_is_exclusive(v_v_2655_);
if (v_isSharedCheck_2712_ == 0)
{
v___x_2700_ = v_v_2655_;
v_isShared_2701_ = v_isSharedCheck_2712_;
goto v_resetjp_2699_;
}
else
{
lean_inc(v_ignored_2698_);
lean_inc(v_occurs_2697_);
lean_inc(v_elimStack_2696_);
lean_inc(v_elimEqs_2695_);
lean_inc(v_diseqSplits_2694_);
lean_inc(v_conflict_x3f_2693_);
lean_inc(v_assignment_2691_);
lean_inc(v_diseqs_2690_);
lean_inc(v_uppers_2689_);
lean_inc(v_lowers_2688_);
lean_inc(v_varMap_2687_);
lean_inc(v_vars_2686_);
lean_inc(v_negFn_2685_);
lean_inc(v_subFn_2684_);
lean_inc(v_homomulFn_x3f_2683_);
lean_inc(v_nsmulFn_x3f_2682_);
lean_inc(v_zsmulFn_x3f_2681_);
lean_inc(v_nsmulFn_2680_);
lean_inc(v_zsmulFn_2679_);
lean_inc(v_addFn_2678_);
lean_inc(v_ltFn_x3f_2677_);
lean_inc(v_leFn_x3f_2676_);
lean_inc(v_one_x3f_2675_);
lean_inc(v_ofNatZero_2674_);
lean_inc(v_zero_2673_);
lean_inc(v_charInst_x3f_2672_);
lean_inc(v_fieldInst_x3f_2671_);
lean_inc(v_orderedRingInst_x3f_2670_);
lean_inc(v_commRingInst_x3f_2669_);
lean_inc(v_ringInst_x3f_2668_);
lean_inc(v_noNatDivInst_x3f_2667_);
lean_inc(v_isLinearInst_x3f_2666_);
lean_inc(v_orderedAddInst_x3f_2665_);
lean_inc(v_isPreorderInst_x3f_2664_);
lean_inc(v_lawfulOrderLTInst_x3f_2663_);
lean_inc(v_ltInst_x3f_2662_);
lean_inc(v_leInst_x3f_2661_);
lean_inc(v_intModuleInst_2660_);
lean_inc(v_u_2659_);
lean_inc(v_type_2658_);
lean_inc(v_ringId_x3f_2657_);
lean_inc(v_id_2656_);
lean_dec(v_v_2655_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2712_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v___x_2702_; lean_object* v_xs_x27_2703_; lean_object* v___x_2704_; lean_object* v___x_2706_; 
v___x_2702_ = lean_box(0);
v_xs_x27_2703_ = lean_array_fset(v_structs_2642_, v___y_2639_, v___x_2702_);
v___x_2704_ = l_Lean_PersistentArray_push___redArg(v_ignored_2698_, v_a_2640_);
if (v_isShared_2701_ == 0)
{
lean_ctor_set(v___x_2700_, 41, v___x_2704_);
v___x_2706_ = v___x_2700_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v_id_2656_);
lean_ctor_set(v_reuseFailAlloc_2711_, 1, v_ringId_x3f_2657_);
lean_ctor_set(v_reuseFailAlloc_2711_, 2, v_type_2658_);
lean_ctor_set(v_reuseFailAlloc_2711_, 3, v_u_2659_);
lean_ctor_set(v_reuseFailAlloc_2711_, 4, v_intModuleInst_2660_);
lean_ctor_set(v_reuseFailAlloc_2711_, 5, v_leInst_x3f_2661_);
lean_ctor_set(v_reuseFailAlloc_2711_, 6, v_ltInst_x3f_2662_);
lean_ctor_set(v_reuseFailAlloc_2711_, 7, v_lawfulOrderLTInst_x3f_2663_);
lean_ctor_set(v_reuseFailAlloc_2711_, 8, v_isPreorderInst_x3f_2664_);
lean_ctor_set(v_reuseFailAlloc_2711_, 9, v_orderedAddInst_x3f_2665_);
lean_ctor_set(v_reuseFailAlloc_2711_, 10, v_isLinearInst_x3f_2666_);
lean_ctor_set(v_reuseFailAlloc_2711_, 11, v_noNatDivInst_x3f_2667_);
lean_ctor_set(v_reuseFailAlloc_2711_, 12, v_ringInst_x3f_2668_);
lean_ctor_set(v_reuseFailAlloc_2711_, 13, v_commRingInst_x3f_2669_);
lean_ctor_set(v_reuseFailAlloc_2711_, 14, v_orderedRingInst_x3f_2670_);
lean_ctor_set(v_reuseFailAlloc_2711_, 15, v_fieldInst_x3f_2671_);
lean_ctor_set(v_reuseFailAlloc_2711_, 16, v_charInst_x3f_2672_);
lean_ctor_set(v_reuseFailAlloc_2711_, 17, v_zero_2673_);
lean_ctor_set(v_reuseFailAlloc_2711_, 18, v_ofNatZero_2674_);
lean_ctor_set(v_reuseFailAlloc_2711_, 19, v_one_x3f_2675_);
lean_ctor_set(v_reuseFailAlloc_2711_, 20, v_leFn_x3f_2676_);
lean_ctor_set(v_reuseFailAlloc_2711_, 21, v_ltFn_x3f_2677_);
lean_ctor_set(v_reuseFailAlloc_2711_, 22, v_addFn_2678_);
lean_ctor_set(v_reuseFailAlloc_2711_, 23, v_zsmulFn_2679_);
lean_ctor_set(v_reuseFailAlloc_2711_, 24, v_nsmulFn_2680_);
lean_ctor_set(v_reuseFailAlloc_2711_, 25, v_zsmulFn_x3f_2681_);
lean_ctor_set(v_reuseFailAlloc_2711_, 26, v_nsmulFn_x3f_2682_);
lean_ctor_set(v_reuseFailAlloc_2711_, 27, v_homomulFn_x3f_2683_);
lean_ctor_set(v_reuseFailAlloc_2711_, 28, v_subFn_2684_);
lean_ctor_set(v_reuseFailAlloc_2711_, 29, v_negFn_2685_);
lean_ctor_set(v_reuseFailAlloc_2711_, 30, v_vars_2686_);
lean_ctor_set(v_reuseFailAlloc_2711_, 31, v_varMap_2687_);
lean_ctor_set(v_reuseFailAlloc_2711_, 32, v_lowers_2688_);
lean_ctor_set(v_reuseFailAlloc_2711_, 33, v_uppers_2689_);
lean_ctor_set(v_reuseFailAlloc_2711_, 34, v_diseqs_2690_);
lean_ctor_set(v_reuseFailAlloc_2711_, 35, v_assignment_2691_);
lean_ctor_set(v_reuseFailAlloc_2711_, 36, v_conflict_x3f_2693_);
lean_ctor_set(v_reuseFailAlloc_2711_, 37, v_diseqSplits_2694_);
lean_ctor_set(v_reuseFailAlloc_2711_, 38, v_elimEqs_2695_);
lean_ctor_set(v_reuseFailAlloc_2711_, 39, v_elimStack_2696_);
lean_ctor_set(v_reuseFailAlloc_2711_, 40, v_occurs_2697_);
lean_ctor_set(v_reuseFailAlloc_2711_, 41, v___x_2704_);
lean_ctor_set_uint8(v_reuseFailAlloc_2711_, sizeof(void*)*42, v_caseSplits_2692_);
v___x_2706_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
lean_object* v___x_2707_; lean_object* v___x_2709_; 
v___x_2707_ = lean_array_fset(v_xs_x27_2703_, v___y_2639_, v___x_2706_);
if (v_isShared_2654_ == 0)
{
lean_ctor_set(v___x_2653_, 0, v___x_2707_);
v___x_2709_ = v___x_2653_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v___x_2707_);
lean_ctor_set(v_reuseFailAlloc_2710_, 1, v_typeIdOf_2643_);
lean_ctor_set(v_reuseFailAlloc_2710_, 2, v_exprToStructId_2644_);
lean_ctor_set(v_reuseFailAlloc_2710_, 3, v_exprToStructIdEntries_2645_);
lean_ctor_set(v_reuseFailAlloc_2710_, 4, v_forbiddenNatModules_2646_);
lean_ctor_set(v_reuseFailAlloc_2710_, 5, v_natStructs_2647_);
lean_ctor_set(v_reuseFailAlloc_2710_, 6, v_natTypeIdOf_2648_);
lean_ctor_set(v_reuseFailAlloc_2710_, 7, v_exprToNatStructId_2649_);
v___x_2709_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
return v___x_2709_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0___boxed(lean_object* v___y_2722_, lean_object* v_a_2723_, lean_object* v_s_2724_){
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0(v___y_2722_, v_a_2723_, v_s_2724_);
lean_dec(v___y_2722_);
return v_res_2725_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3(void){
_start:
{
lean_object* v_cls_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; 
v_cls_2733_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2));
v___x_2734_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_2735_ = l_Lean_Name_append(v___x_2734_, v_cls_2733_);
return v___x_2735_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(lean_object* v_c_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_){
_start:
{
lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___y_2755_; lean_object* v___y_2756_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v_toCold_2774_; lean_object* v_options_2775_; uint8_t v_hasTrace_2776_; 
v_toCold_2774_ = lean_ctor_get(v_a_2746_, 0);
v_options_2775_ = lean_ctor_get(v_toCold_2774_, 2);
v_hasTrace_2776_ = lean_ctor_get_uint8(v_options_2775_, sizeof(void*)*1);
if (v_hasTrace_2776_ == 0)
{
v___y_2750_ = v_a_2737_;
v___y_2751_ = v_a_2738_;
v___y_2752_ = v_a_2739_;
v___y_2753_ = v_a_2740_;
v___y_2754_ = v_a_2741_;
v___y_2755_ = v_a_2742_;
v___y_2756_ = v_a_2743_;
v___y_2757_ = v_a_2744_;
v___y_2758_ = v_a_2745_;
v___y_2759_ = v_a_2746_;
v___y_2760_ = v_a_2747_;
goto v___jp_2749_;
}
else
{
lean_object* v_inheritedTraceOptions_2777_; lean_object* v_cls_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; 
v_inheritedTraceOptions_2777_ = lean_ctor_get(v_toCold_2774_, 11);
v_cls_2778_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2));
v___x_2779_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3);
v___x_2780_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2777_, v_options_2775_, v___x_2779_);
if (v___x_2780_ == 0)
{
v___y_2750_ = v_a_2737_;
v___y_2751_ = v_a_2738_;
v___y_2752_ = v_a_2739_;
v___y_2753_ = v_a_2740_;
v___y_2754_ = v_a_2741_;
v___y_2755_ = v_a_2742_;
v___y_2756_ = v_a_2743_;
v___y_2757_ = v_a_2744_;
v___y_2758_ = v_a_2745_;
v___y_2759_ = v_a_2746_;
v___y_2760_ = v_a_2747_;
goto v___jp_2749_;
}
else
{
lean_object* v___x_2781_; 
v___x_2781_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_, v_a_2747_);
if (lean_obj_tag(v___x_2781_) == 0)
{
lean_object* v_a_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; 
v_a_2782_ = lean_ctor_get(v___x_2781_, 0);
lean_inc(v_a_2782_);
lean_dec_ref_known(v___x_2781_, 1);
v___x_2783_ = l_Lean_MessageData_ofExpr(v_a_2782_);
v___x_2784_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_2778_, v___x_2783_, v_a_2744_, v_a_2745_, v_a_2746_, v_a_2747_);
if (lean_obj_tag(v___x_2784_) == 0)
{
lean_dec_ref_known(v___x_2784_, 1);
v___y_2750_ = v_a_2737_;
v___y_2751_ = v_a_2738_;
v___y_2752_ = v_a_2739_;
v___y_2753_ = v_a_2740_;
v___y_2754_ = v_a_2741_;
v___y_2755_ = v_a_2742_;
v___y_2756_ = v_a_2743_;
v___y_2757_ = v_a_2744_;
v___y_2758_ = v_a_2745_;
v___y_2759_ = v_a_2746_;
v___y_2760_ = v_a_2747_;
goto v___jp_2749_;
}
else
{
return v___x_2784_;
}
}
else
{
lean_object* v_a_2785_; lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2792_; 
v_a_2785_ = lean_ctor_get(v___x_2781_, 0);
v_isSharedCheck_2792_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2792_ == 0)
{
v___x_2787_ = v___x_2781_;
v_isShared_2788_ = v_isSharedCheck_2792_;
goto v_resetjp_2786_;
}
else
{
lean_inc(v_a_2785_);
lean_dec(v___x_2781_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2792_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v___x_2790_; 
if (v_isShared_2788_ == 0)
{
v___x_2790_ = v___x_2787_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2791_; 
v_reuseFailAlloc_2791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2791_, 0, v_a_2785_);
v___x_2790_ = v_reuseFailAlloc_2791_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
return v___x_2790_;
}
}
}
}
}
v___jp_2749_:
{
lean_object* v___x_2761_; 
v___x_2761_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_2736_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_, v___y_2759_, v___y_2760_);
if (lean_obj_tag(v___x_2761_) == 0)
{
lean_object* v_a_2762_; lean_object* v___f_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; 
v_a_2762_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_a_2762_);
lean_dec_ref_known(v___x_2761_, 1);
lean_inc(v___y_2750_);
v___f_2763_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2763_, 0, v___y_2750_);
lean_closure_set(v___f_2763_, 1, v_a_2762_);
v___x_2764_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2765_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2764_, v___f_2763_, v___y_2751_);
return v___x_2765_;
}
else
{
lean_object* v_a_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2773_; 
v_a_2766_ = lean_ctor_get(v___x_2761_, 0);
v_isSharedCheck_2773_ = !lean_is_exclusive(v___x_2761_);
if (v_isSharedCheck_2773_ == 0)
{
v___x_2768_ = v___x_2761_;
v_isShared_2769_ = v_isSharedCheck_2773_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_a_2766_);
lean_dec(v___x_2761_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___boxed(lean_object* v_c_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_, lean_object* v_a_2797_, lean_object* v_a_2798_, lean_object* v_a_2799_, lean_object* v_a_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_c_2793_, v_a_2794_, v_a_2795_, v_a_2796_, v_a_2797_, v_a_2798_, v_a_2799_, v_a_2800_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_);
lean_dec(v_a_2804_);
lean_dec_ref(v_a_2803_);
lean_dec(v_a_2802_);
lean_dec_ref(v_a_2801_);
lean_dec(v_a_2800_);
lean_dec_ref(v_a_2799_);
lean_dec(v_a_2798_);
lean_dec_ref(v_a_2797_);
lean_dec(v_a_2796_);
lean_dec(v_a_2795_);
lean_dec(v_a_2794_);
lean_dec_ref(v_c_2793_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(lean_object* v_c_u2082_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_){
_start:
{
lean_object* v_p_2820_; lean_object* v_toCold_2821_; lean_object* v_currRecDepth_2822_; lean_object* v_ref_2823_; uint16_t v_optionFlags_2824_; uint8_t v_suppressElabErrors_2825_; uint8_t v_checkDeprecated_2826_; uint8_t v_isRecordingDeps_2827_; lean_object* v_maxRecDepth_2878_; lean_object* v___x_2879_; uint8_t v___x_2880_; 
v_p_2820_ = lean_ctor_get(v_c_u2082_2807_, 0);
v_toCold_2821_ = lean_ctor_get(v_a_2817_, 0);
lean_inc_ref(v_toCold_2821_);
v_currRecDepth_2822_ = lean_ctor_get(v_a_2817_, 1);
lean_inc(v_currRecDepth_2822_);
v_ref_2823_ = lean_ctor_get(v_a_2817_, 2);
lean_inc(v_ref_2823_);
v_optionFlags_2824_ = lean_ctor_get_uint16(v_a_2817_, sizeof(void*)*3);
v_suppressElabErrors_2825_ = lean_ctor_get_uint8(v_a_2817_, sizeof(void*)*3 + 2);
v_checkDeprecated_2826_ = lean_ctor_get_uint8(v_a_2817_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2827_ = lean_ctor_get_uint8(v_a_2817_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_2817_);
v_maxRecDepth_2878_ = lean_ctor_get(v_toCold_2821_, 3);
v___x_2879_ = lean_unsigned_to_nat(0u);
v___x_2880_ = lean_nat_dec_eq(v_maxRecDepth_2878_, v___x_2879_);
if (v___x_2880_ == 0)
{
uint8_t v___x_2881_; 
v___x_2881_ = lean_nat_dec_eq(v_currRecDepth_2822_, v_maxRecDepth_2878_);
if (v___x_2881_ == 0)
{
goto v___jp_2828_;
}
else
{
lean_object* v___x_2882_; 
lean_dec(v_currRecDepth_2822_);
lean_dec_ref(v_toCold_2821_);
lean_dec_ref(v_c_u2082_2807_);
v___x_2882_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_2823_);
return v___x_2882_;
}
}
else
{
goto v___jp_2828_;
}
v___jp_2828_:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; 
v___x_2829_ = lean_unsigned_to_nat(1u);
v___x_2830_ = lean_nat_add(v_currRecDepth_2822_, v___x_2829_);
lean_dec(v_currRecDepth_2822_);
v___x_2831_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2831_, 0, v_toCold_2821_);
lean_ctor_set(v___x_2831_, 1, v___x_2830_);
lean_ctor_set(v___x_2831_, 2, v_ref_2823_);
lean_ctor_set_uint16(v___x_2831_, sizeof(void*)*3, v_optionFlags_2824_);
lean_ctor_set_uint8(v___x_2831_, sizeof(void*)*3 + 2, v_suppressElabErrors_2825_);
lean_ctor_set_uint8(v___x_2831_, sizeof(void*)*3 + 3, v_checkDeprecated_2826_);
lean_ctor_set_uint8(v___x_2831_, sizeof(void*)*3 + 4, v_isRecordingDeps_2827_);
v___x_2832_ = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_2820_, v_a_2808_, v_a_2809_, v_a_2810_, v_a_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v___x_2831_, v_a_2818_);
if (lean_obj_tag(v___x_2832_) == 0)
{
lean_object* v_a_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2869_; 
v_a_2833_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2869_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2869_ == 0)
{
v___x_2835_ = v___x_2832_;
v_isShared_2836_ = v_isSharedCheck_2869_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_a_2833_);
lean_dec(v___x_2832_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2869_;
goto v_resetjp_2834_;
}
v_resetjp_2834_:
{
if (lean_obj_tag(v_a_2833_) == 0)
{
lean_object* v___x_2837_; lean_object* v___x_2839_; 
lean_dec_ref_known(v___x_2831_, 3);
v___x_2837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2837_, 0, v_c_u2082_2807_);
if (v_isShared_2836_ == 0)
{
lean_ctor_set(v___x_2835_, 0, v___x_2837_);
v___x_2839_ = v___x_2835_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v___x_2837_);
v___x_2839_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
return v___x_2839_;
}
}
else
{
lean_object* v_val_2841_; lean_object* v_snd_2842_; lean_object* v_snd_2843_; lean_object* v_fst_2844_; lean_object* v_fst_2845_; lean_object* v_p_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; 
lean_del_object(v___x_2835_);
v_val_2841_ = lean_ctor_get(v_a_2833_, 0);
lean_inc(v_val_2841_);
lean_dec_ref_known(v_a_2833_, 1);
v_snd_2842_ = lean_ctor_get(v_val_2841_, 1);
lean_inc(v_snd_2842_);
v_snd_2843_ = lean_ctor_get(v_snd_2842_, 1);
lean_inc(v_snd_2843_);
v_fst_2844_ = lean_ctor_get(v_val_2841_, 0);
lean_inc(v_fst_2844_);
lean_dec(v_val_2841_);
v_fst_2845_ = lean_ctor_get(v_snd_2842_, 0);
lean_inc(v_fst_2845_);
lean_dec(v_snd_2842_);
v_p_2846_ = lean_ctor_get(v_snd_2843_, 0);
v___x_2847_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2846_, v_fst_2845_);
lean_inc_ref(v_c_u2082_2807_);
v___x_2848_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v___x_2847_, v_fst_2845_, v_snd_2843_, v_fst_2844_, v_c_u2082_2807_, v_a_2808_, v_a_2809_, v_a_2810_, v_a_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v___x_2831_, v_a_2818_);
lean_dec(v_fst_2845_);
lean_dec(v___x_2847_);
if (lean_obj_tag(v___x_2848_) == 0)
{
lean_object* v_a_2849_; 
v_a_2849_ = lean_ctor_get(v___x_2848_, 0);
lean_inc(v_a_2849_);
lean_dec_ref_known(v___x_2848_, 1);
if (lean_obj_tag(v_a_2849_) == 0)
{
lean_object* v___x_2850_; 
v___x_2850_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_c_u2082_2807_, v_a_2808_, v_a_2809_, v_a_2810_, v_a_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v___x_2831_, v_a_2818_);
lean_dec_ref_known(v___x_2831_, 3);
lean_dec_ref(v_c_u2082_2807_);
if (lean_obj_tag(v___x_2850_) == 0)
{
lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2857_; 
v_isSharedCheck_2857_ = !lean_is_exclusive(v___x_2850_);
if (v_isSharedCheck_2857_ == 0)
{
lean_object* v_unused_2858_; 
v_unused_2858_ = lean_ctor_get(v___x_2850_, 0);
lean_dec(v_unused_2858_);
v___x_2852_ = v___x_2850_;
v_isShared_2853_ = v_isSharedCheck_2857_;
goto v_resetjp_2851_;
}
else
{
lean_dec(v___x_2850_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2857_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2855_; 
if (v_isShared_2853_ == 0)
{
lean_ctor_set(v___x_2852_, 0, v_a_2849_);
v___x_2855_ = v___x_2852_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v_a_2849_);
v___x_2855_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
return v___x_2855_;
}
}
}
else
{
lean_object* v_a_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2866_; 
v_a_2859_ = lean_ctor_get(v___x_2850_, 0);
v_isSharedCheck_2866_ = !lean_is_exclusive(v___x_2850_);
if (v_isSharedCheck_2866_ == 0)
{
v___x_2861_ = v___x_2850_;
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_a_2859_);
lean_dec(v___x_2850_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2866_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___x_2864_; 
if (v_isShared_2862_ == 0)
{
v___x_2864_ = v___x_2861_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v_a_2859_);
v___x_2864_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
return v___x_2864_;
}
}
}
}
else
{
lean_object* v_val_2867_; 
lean_dec_ref(v_c_u2082_2807_);
v_val_2867_ = lean_ctor_get(v_a_2849_, 0);
lean_inc(v_val_2867_);
lean_dec_ref_known(v_a_2849_, 1);
v_c_u2082_2807_ = v_val_2867_;
v_a_2817_ = v___x_2831_;
goto _start;
}
}
else
{
lean_dec_ref_known(v___x_2831_, 3);
lean_dec_ref(v_c_u2082_2807_);
return v___x_2848_;
}
}
}
}
else
{
lean_object* v_a_2870_; lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2877_; 
lean_dec_ref_known(v___x_2831_, 3);
lean_dec_ref(v_c_u2082_2807_);
v_a_2870_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2877_ == 0)
{
v___x_2872_ = v___x_2832_;
v_isShared_2873_ = v_isSharedCheck_2877_;
goto v_resetjp_2871_;
}
else
{
lean_inc(v_a_2870_);
lean_dec(v___x_2832_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2877_;
goto v_resetjp_2871_;
}
v_resetjp_2871_:
{
lean_object* v___x_2875_; 
if (v_isShared_2873_ == 0)
{
v___x_2875_ = v___x_2872_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v_a_2870_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f___boxed(lean_object* v_c_u2082_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(v_c_u2082_2883_, v_a_2884_, v_a_2885_, v_a_2886_, v_a_2887_, v_a_2888_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_);
lean_dec(v_a_2894_);
lean_dec(v_a_2892_);
lean_dec_ref(v_a_2891_);
lean_dec(v_a_2890_);
lean_dec_ref(v_a_2889_);
lean_dec(v_a_2888_);
lean_dec_ref(v_a_2887_);
lean_dec(v_a_2886_);
lean_dec(v_a_2885_);
lean_dec(v_a_2884_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(lean_object* v_val_2897_, lean_object* v_x_2898_, size_t v_x_2899_, size_t v_x_2900_){
_start:
{
if (lean_obj_tag(v_x_2898_) == 0)
{
lean_object* v_cs_2901_; size_t v_j_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; uint8_t v___x_2905_; 
v_cs_2901_ = lean_ctor_get(v_x_2898_, 0);
v_j_2902_ = lean_usize_shift_right(v_x_2899_, v_x_2900_);
v___x_2903_ = lean_usize_to_nat(v_j_2902_);
v___x_2904_ = lean_array_get_size(v_cs_2901_);
v___x_2905_ = lean_nat_dec_lt(v___x_2903_, v___x_2904_);
if (v___x_2905_ == 0)
{
lean_dec(v___x_2903_);
lean_dec_ref(v_val_2897_);
return v_x_2898_;
}
else
{
lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2923_; 
lean_inc_ref(v_cs_2901_);
v_isSharedCheck_2923_ = !lean_is_exclusive(v_x_2898_);
if (v_isSharedCheck_2923_ == 0)
{
lean_object* v_unused_2924_; 
v_unused_2924_ = lean_ctor_get(v_x_2898_, 0);
lean_dec(v_unused_2924_);
v___x_2907_ = v_x_2898_;
v_isShared_2908_ = v_isSharedCheck_2923_;
goto v_resetjp_2906_;
}
else
{
lean_dec(v_x_2898_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2923_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
size_t v___x_2909_; size_t v___x_2910_; size_t v___x_2911_; size_t v_i_2912_; size_t v___x_2913_; size_t v_shift_2914_; lean_object* v_v_2915_; lean_object* v___x_2916_; lean_object* v_xs_x27_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2921_; 
v___x_2909_ = ((size_t)1ULL);
v___x_2910_ = lean_usize_shift_left(v___x_2909_, v_x_2900_);
v___x_2911_ = lean_usize_sub(v___x_2910_, v___x_2909_);
v_i_2912_ = lean_usize_land(v_x_2899_, v___x_2911_);
v___x_2913_ = ((size_t)5ULL);
v_shift_2914_ = lean_usize_sub(v_x_2900_, v___x_2913_);
v_v_2915_ = lean_array_fget(v_cs_2901_, v___x_2903_);
v___x_2916_ = lean_box(0);
v_xs_x27_2917_ = lean_array_fset(v_cs_2901_, v___x_2903_, v___x_2916_);
v___x_2918_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2897_, v_v_2915_, v_i_2912_, v_shift_2914_);
v___x_2919_ = lean_array_fset(v_xs_x27_2917_, v___x_2903_, v___x_2918_);
lean_dec(v___x_2903_);
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 0, v___x_2919_);
v___x_2921_ = v___x_2907_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v___x_2919_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
return v___x_2921_;
}
}
}
}
else
{
lean_object* v_vs_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; uint8_t v___x_2928_; 
v_vs_2925_ = lean_ctor_get(v_x_2898_, 0);
v___x_2926_ = lean_usize_to_nat(v_x_2899_);
v___x_2927_ = lean_array_get_size(v_vs_2925_);
v___x_2928_ = lean_nat_dec_lt(v___x_2926_, v___x_2927_);
if (v___x_2928_ == 0)
{
lean_dec(v___x_2926_);
lean_dec_ref(v_val_2897_);
return v_x_2898_;
}
else
{
lean_object* v___x_2930_; uint8_t v_isShared_2931_; uint8_t v_isSharedCheck_2940_; 
lean_inc_ref(v_vs_2925_);
v_isSharedCheck_2940_ = !lean_is_exclusive(v_x_2898_);
if (v_isSharedCheck_2940_ == 0)
{
lean_object* v_unused_2941_; 
v_unused_2941_ = lean_ctor_get(v_x_2898_, 0);
lean_dec(v_unused_2941_);
v___x_2930_ = v_x_2898_;
v_isShared_2931_ = v_isSharedCheck_2940_;
goto v_resetjp_2929_;
}
else
{
lean_dec(v_x_2898_);
v___x_2930_ = lean_box(0);
v_isShared_2931_ = v_isSharedCheck_2940_;
goto v_resetjp_2929_;
}
v_resetjp_2929_:
{
lean_object* v_v_2932_; lean_object* v___x_2933_; lean_object* v_xs_x27_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2938_; 
v_v_2932_ = lean_array_fget(v_vs_2925_, v___x_2926_);
v___x_2933_ = lean_box(0);
v_xs_x27_2934_ = lean_array_fset(v_vs_2925_, v___x_2926_, v___x_2933_);
v___x_2935_ = l_Lean_PersistentArray_push___redArg(v_v_2932_, v_val_2897_);
v___x_2936_ = lean_array_fset(v_xs_x27_2934_, v___x_2926_, v___x_2935_);
lean_dec(v___x_2926_);
if (v_isShared_2931_ == 0)
{
lean_ctor_set(v___x_2930_, 0, v___x_2936_);
v___x_2938_ = v___x_2930_;
goto v_reusejp_2937_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v___x_2936_);
v___x_2938_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2937_;
}
v_reusejp_2937_:
{
return v___x_2938_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0___boxed(lean_object* v_val_2942_, lean_object* v_x_2943_, lean_object* v_x_2944_, lean_object* v_x_2945_){
_start:
{
size_t v_x_41339__boxed_2946_; size_t v_x_41340__boxed_2947_; lean_object* v_res_2948_; 
v_x_41339__boxed_2946_ = lean_unbox_usize(v_x_2944_);
lean_dec(v_x_2944_);
v_x_41340__boxed_2947_ = lean_unbox_usize(v_x_2945_);
lean_dec(v_x_2945_);
v_res_2948_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2942_, v_x_2943_, v_x_41339__boxed_2946_, v_x_41340__boxed_2947_);
return v_res_2948_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(lean_object* v_val_2949_, lean_object* v_t_2950_, lean_object* v_i_2951_){
_start:
{
lean_object* v_root_2952_; lean_object* v_tail_2953_; lean_object* v_size_2954_; size_t v_shift_2955_; lean_object* v_tailOff_2956_; lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_2980_; 
v_root_2952_ = lean_ctor_get(v_t_2950_, 0);
v_tail_2953_ = lean_ctor_get(v_t_2950_, 1);
v_size_2954_ = lean_ctor_get(v_t_2950_, 2);
v_shift_2955_ = lean_ctor_get_usize(v_t_2950_, 4);
v_tailOff_2956_ = lean_ctor_get(v_t_2950_, 3);
v_isSharedCheck_2980_ = !lean_is_exclusive(v_t_2950_);
if (v_isSharedCheck_2980_ == 0)
{
v___x_2958_ = v_t_2950_;
v_isShared_2959_ = v_isSharedCheck_2980_;
goto v_resetjp_2957_;
}
else
{
lean_inc(v_tailOff_2956_);
lean_inc(v_size_2954_);
lean_inc(v_tail_2953_);
lean_inc(v_root_2952_);
lean_dec(v_t_2950_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_2980_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
uint8_t v___x_2960_; 
v___x_2960_ = lean_nat_dec_le(v_tailOff_2956_, v_i_2951_);
if (v___x_2960_ == 0)
{
size_t v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2964_; 
v___x_2961_ = lean_usize_of_nat(v_i_2951_);
v___x_2962_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2949_, v_root_2952_, v___x_2961_, v_shift_2955_);
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 0, v___x_2962_);
v___x_2964_ = v___x_2958_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v___x_2962_);
lean_ctor_set(v_reuseFailAlloc_2965_, 1, v_tail_2953_);
lean_ctor_set(v_reuseFailAlloc_2965_, 2, v_size_2954_);
lean_ctor_set(v_reuseFailAlloc_2965_, 3, v_tailOff_2956_);
lean_ctor_set_usize(v_reuseFailAlloc_2965_, 4, v_shift_2955_);
v___x_2964_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
return v___x_2964_;
}
}
else
{
lean_object* v___x_2966_; lean_object* v___x_2967_; uint8_t v___x_2968_; 
v___x_2966_ = lean_nat_sub(v_i_2951_, v_tailOff_2956_);
v___x_2967_ = lean_array_get_size(v_tail_2953_);
v___x_2968_ = lean_nat_dec_lt(v___x_2966_, v___x_2967_);
if (v___x_2968_ == 0)
{
lean_object* v___x_2970_; 
lean_dec(v___x_2966_);
lean_dec_ref(v_val_2949_);
if (v_isShared_2959_ == 0)
{
v___x_2970_ = v___x_2958_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v_root_2952_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v_tail_2953_);
lean_ctor_set(v_reuseFailAlloc_2971_, 2, v_size_2954_);
lean_ctor_set(v_reuseFailAlloc_2971_, 3, v_tailOff_2956_);
lean_ctor_set_usize(v_reuseFailAlloc_2971_, 4, v_shift_2955_);
v___x_2970_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
return v___x_2970_;
}
}
else
{
lean_object* v_v_2972_; lean_object* v___x_2973_; lean_object* v_xs_x27_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2978_; 
v_v_2972_ = lean_array_fget(v_tail_2953_, v___x_2966_);
v___x_2973_ = lean_box(0);
v_xs_x27_2974_ = lean_array_fset(v_tail_2953_, v___x_2966_, v___x_2973_);
v___x_2975_ = l_Lean_PersistentArray_push___redArg(v_v_2972_, v_val_2949_);
v___x_2976_ = lean_array_fset(v_xs_x27_2974_, v___x_2966_, v___x_2975_);
lean_dec(v___x_2966_);
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 1, v___x_2976_);
v___x_2978_ = v___x_2958_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v_root_2952_);
lean_ctor_set(v_reuseFailAlloc_2979_, 1, v___x_2976_);
lean_ctor_set(v_reuseFailAlloc_2979_, 2, v_size_2954_);
lean_ctor_set(v_reuseFailAlloc_2979_, 3, v_tailOff_2956_);
lean_ctor_set_usize(v_reuseFailAlloc_2979_, 4, v_shift_2955_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0___boxed(lean_object* v_val_2981_, lean_object* v_t_2982_, lean_object* v_i_2983_){
_start:
{
lean_object* v_res_2984_; 
v_res_2984_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(v_val_2981_, v_t_2982_, v_i_2983_);
lean_dec(v_i_2983_);
return v_res_2984_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0(lean_object* v___y_2985_, lean_object* v_val_2986_, lean_object* v_v_2987_, lean_object* v_s_2988_){
_start:
{
lean_object* v_structs_2989_; lean_object* v_typeIdOf_2990_; lean_object* v_exprToStructId_2991_; lean_object* v_exprToStructIdEntries_2992_; lean_object* v_forbiddenNatModules_2993_; lean_object* v_natStructs_2994_; lean_object* v_natTypeIdOf_2995_; lean_object* v_exprToNatStructId_2996_; lean_object* v___x_2997_; uint8_t v___x_2998_; 
v_structs_2989_ = lean_ctor_get(v_s_2988_, 0);
v_typeIdOf_2990_ = lean_ctor_get(v_s_2988_, 1);
v_exprToStructId_2991_ = lean_ctor_get(v_s_2988_, 2);
v_exprToStructIdEntries_2992_ = lean_ctor_get(v_s_2988_, 3);
v_forbiddenNatModules_2993_ = lean_ctor_get(v_s_2988_, 4);
v_natStructs_2994_ = lean_ctor_get(v_s_2988_, 5);
v_natTypeIdOf_2995_ = lean_ctor_get(v_s_2988_, 6);
v_exprToNatStructId_2996_ = lean_ctor_get(v_s_2988_, 7);
v___x_2997_ = lean_array_get_size(v_structs_2989_);
v___x_2998_ = lean_nat_dec_lt(v___y_2985_, v___x_2997_);
if (v___x_2998_ == 0)
{
lean_dec_ref(v_val_2986_);
return v_s_2988_;
}
else
{
lean_object* v___x_3000_; uint8_t v_isShared_3001_; uint8_t v_isSharedCheck_3060_; 
lean_inc_ref(v_exprToNatStructId_2996_);
lean_inc_ref(v_natTypeIdOf_2995_);
lean_inc_ref(v_natStructs_2994_);
lean_inc_ref(v_forbiddenNatModules_2993_);
lean_inc_ref(v_exprToStructIdEntries_2992_);
lean_inc_ref(v_exprToStructId_2991_);
lean_inc_ref(v_typeIdOf_2990_);
lean_inc_ref(v_structs_2989_);
v_isSharedCheck_3060_ = !lean_is_exclusive(v_s_2988_);
if (v_isSharedCheck_3060_ == 0)
{
lean_object* v_unused_3061_; lean_object* v_unused_3062_; lean_object* v_unused_3063_; lean_object* v_unused_3064_; lean_object* v_unused_3065_; lean_object* v_unused_3066_; lean_object* v_unused_3067_; lean_object* v_unused_3068_; 
v_unused_3061_ = lean_ctor_get(v_s_2988_, 7);
lean_dec(v_unused_3061_);
v_unused_3062_ = lean_ctor_get(v_s_2988_, 6);
lean_dec(v_unused_3062_);
v_unused_3063_ = lean_ctor_get(v_s_2988_, 5);
lean_dec(v_unused_3063_);
v_unused_3064_ = lean_ctor_get(v_s_2988_, 4);
lean_dec(v_unused_3064_);
v_unused_3065_ = lean_ctor_get(v_s_2988_, 3);
lean_dec(v_unused_3065_);
v_unused_3066_ = lean_ctor_get(v_s_2988_, 2);
lean_dec(v_unused_3066_);
v_unused_3067_ = lean_ctor_get(v_s_2988_, 1);
lean_dec(v_unused_3067_);
v_unused_3068_ = lean_ctor_get(v_s_2988_, 0);
lean_dec(v_unused_3068_);
v___x_3000_ = v_s_2988_;
v_isShared_3001_ = v_isSharedCheck_3060_;
goto v_resetjp_2999_;
}
else
{
lean_dec(v_s_2988_);
v___x_3000_ = lean_box(0);
v_isShared_3001_ = v_isSharedCheck_3060_;
goto v_resetjp_2999_;
}
v_resetjp_2999_:
{
lean_object* v_v_3002_; lean_object* v_id_3003_; lean_object* v_ringId_x3f_3004_; lean_object* v_type_3005_; lean_object* v_u_3006_; lean_object* v_intModuleInst_3007_; lean_object* v_leInst_x3f_3008_; lean_object* v_ltInst_x3f_3009_; lean_object* v_lawfulOrderLTInst_x3f_3010_; lean_object* v_isPreorderInst_x3f_3011_; lean_object* v_orderedAddInst_x3f_3012_; lean_object* v_isLinearInst_x3f_3013_; lean_object* v_noNatDivInst_x3f_3014_; lean_object* v_ringInst_x3f_3015_; lean_object* v_commRingInst_x3f_3016_; lean_object* v_orderedRingInst_x3f_3017_; lean_object* v_fieldInst_x3f_3018_; lean_object* v_charInst_x3f_3019_; lean_object* v_zero_3020_; lean_object* v_ofNatZero_3021_; lean_object* v_one_x3f_3022_; lean_object* v_leFn_x3f_3023_; lean_object* v_ltFn_x3f_3024_; lean_object* v_addFn_3025_; lean_object* v_zsmulFn_3026_; lean_object* v_nsmulFn_3027_; lean_object* v_zsmulFn_x3f_3028_; lean_object* v_nsmulFn_x3f_3029_; lean_object* v_homomulFn_x3f_3030_; lean_object* v_subFn_3031_; lean_object* v_negFn_3032_; lean_object* v_vars_3033_; lean_object* v_varMap_3034_; lean_object* v_lowers_3035_; lean_object* v_uppers_3036_; lean_object* v_diseqs_3037_; lean_object* v_assignment_3038_; uint8_t v_caseSplits_3039_; lean_object* v_conflict_x3f_3040_; lean_object* v_diseqSplits_3041_; lean_object* v_elimEqs_3042_; lean_object* v_elimStack_3043_; lean_object* v_occurs_3044_; lean_object* v_ignored_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3059_; 
v_v_3002_ = lean_array_fget(v_structs_2989_, v___y_2985_);
v_id_3003_ = lean_ctor_get(v_v_3002_, 0);
v_ringId_x3f_3004_ = lean_ctor_get(v_v_3002_, 1);
v_type_3005_ = lean_ctor_get(v_v_3002_, 2);
v_u_3006_ = lean_ctor_get(v_v_3002_, 3);
v_intModuleInst_3007_ = lean_ctor_get(v_v_3002_, 4);
v_leInst_x3f_3008_ = lean_ctor_get(v_v_3002_, 5);
v_ltInst_x3f_3009_ = lean_ctor_get(v_v_3002_, 6);
v_lawfulOrderLTInst_x3f_3010_ = lean_ctor_get(v_v_3002_, 7);
v_isPreorderInst_x3f_3011_ = lean_ctor_get(v_v_3002_, 8);
v_orderedAddInst_x3f_3012_ = lean_ctor_get(v_v_3002_, 9);
v_isLinearInst_x3f_3013_ = lean_ctor_get(v_v_3002_, 10);
v_noNatDivInst_x3f_3014_ = lean_ctor_get(v_v_3002_, 11);
v_ringInst_x3f_3015_ = lean_ctor_get(v_v_3002_, 12);
v_commRingInst_x3f_3016_ = lean_ctor_get(v_v_3002_, 13);
v_orderedRingInst_x3f_3017_ = lean_ctor_get(v_v_3002_, 14);
v_fieldInst_x3f_3018_ = lean_ctor_get(v_v_3002_, 15);
v_charInst_x3f_3019_ = lean_ctor_get(v_v_3002_, 16);
v_zero_3020_ = lean_ctor_get(v_v_3002_, 17);
v_ofNatZero_3021_ = lean_ctor_get(v_v_3002_, 18);
v_one_x3f_3022_ = lean_ctor_get(v_v_3002_, 19);
v_leFn_x3f_3023_ = lean_ctor_get(v_v_3002_, 20);
v_ltFn_x3f_3024_ = lean_ctor_get(v_v_3002_, 21);
v_addFn_3025_ = lean_ctor_get(v_v_3002_, 22);
v_zsmulFn_3026_ = lean_ctor_get(v_v_3002_, 23);
v_nsmulFn_3027_ = lean_ctor_get(v_v_3002_, 24);
v_zsmulFn_x3f_3028_ = lean_ctor_get(v_v_3002_, 25);
v_nsmulFn_x3f_3029_ = lean_ctor_get(v_v_3002_, 26);
v_homomulFn_x3f_3030_ = lean_ctor_get(v_v_3002_, 27);
v_subFn_3031_ = lean_ctor_get(v_v_3002_, 28);
v_negFn_3032_ = lean_ctor_get(v_v_3002_, 29);
v_vars_3033_ = lean_ctor_get(v_v_3002_, 30);
v_varMap_3034_ = lean_ctor_get(v_v_3002_, 31);
v_lowers_3035_ = lean_ctor_get(v_v_3002_, 32);
v_uppers_3036_ = lean_ctor_get(v_v_3002_, 33);
v_diseqs_3037_ = lean_ctor_get(v_v_3002_, 34);
v_assignment_3038_ = lean_ctor_get(v_v_3002_, 35);
v_caseSplits_3039_ = lean_ctor_get_uint8(v_v_3002_, sizeof(void*)*42);
v_conflict_x3f_3040_ = lean_ctor_get(v_v_3002_, 36);
v_diseqSplits_3041_ = lean_ctor_get(v_v_3002_, 37);
v_elimEqs_3042_ = lean_ctor_get(v_v_3002_, 38);
v_elimStack_3043_ = lean_ctor_get(v_v_3002_, 39);
v_occurs_3044_ = lean_ctor_get(v_v_3002_, 40);
v_ignored_3045_ = lean_ctor_get(v_v_3002_, 41);
v_isSharedCheck_3059_ = !lean_is_exclusive(v_v_3002_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3047_ = v_v_3002_;
v_isShared_3048_ = v_isSharedCheck_3059_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_ignored_3045_);
lean_inc(v_occurs_3044_);
lean_inc(v_elimStack_3043_);
lean_inc(v_elimEqs_3042_);
lean_inc(v_diseqSplits_3041_);
lean_inc(v_conflict_x3f_3040_);
lean_inc(v_assignment_3038_);
lean_inc(v_diseqs_3037_);
lean_inc(v_uppers_3036_);
lean_inc(v_lowers_3035_);
lean_inc(v_varMap_3034_);
lean_inc(v_vars_3033_);
lean_inc(v_negFn_3032_);
lean_inc(v_subFn_3031_);
lean_inc(v_homomulFn_x3f_3030_);
lean_inc(v_nsmulFn_x3f_3029_);
lean_inc(v_zsmulFn_x3f_3028_);
lean_inc(v_nsmulFn_3027_);
lean_inc(v_zsmulFn_3026_);
lean_inc(v_addFn_3025_);
lean_inc(v_ltFn_x3f_3024_);
lean_inc(v_leFn_x3f_3023_);
lean_inc(v_one_x3f_3022_);
lean_inc(v_ofNatZero_3021_);
lean_inc(v_zero_3020_);
lean_inc(v_charInst_x3f_3019_);
lean_inc(v_fieldInst_x3f_3018_);
lean_inc(v_orderedRingInst_x3f_3017_);
lean_inc(v_commRingInst_x3f_3016_);
lean_inc(v_ringInst_x3f_3015_);
lean_inc(v_noNatDivInst_x3f_3014_);
lean_inc(v_isLinearInst_x3f_3013_);
lean_inc(v_orderedAddInst_x3f_3012_);
lean_inc(v_isPreorderInst_x3f_3011_);
lean_inc(v_lawfulOrderLTInst_x3f_3010_);
lean_inc(v_ltInst_x3f_3009_);
lean_inc(v_leInst_x3f_3008_);
lean_inc(v_intModuleInst_3007_);
lean_inc(v_u_3006_);
lean_inc(v_type_3005_);
lean_inc(v_ringId_x3f_3004_);
lean_inc(v_id_3003_);
lean_dec(v_v_3002_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3059_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v___x_3049_; lean_object* v_xs_x27_3050_; lean_object* v___x_3051_; lean_object* v___x_3053_; 
v___x_3049_ = lean_box(0);
v_xs_x27_3050_ = lean_array_fset(v_structs_2989_, v___y_2985_, v___x_3049_);
v___x_3051_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(v_val_2986_, v_diseqs_3037_, v_v_2987_);
if (v_isShared_3048_ == 0)
{
lean_ctor_set(v___x_3047_, 34, v___x_3051_);
v___x_3053_ = v___x_3047_;
goto v_reusejp_3052_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v_id_3003_);
lean_ctor_set(v_reuseFailAlloc_3058_, 1, v_ringId_x3f_3004_);
lean_ctor_set(v_reuseFailAlloc_3058_, 2, v_type_3005_);
lean_ctor_set(v_reuseFailAlloc_3058_, 3, v_u_3006_);
lean_ctor_set(v_reuseFailAlloc_3058_, 4, v_intModuleInst_3007_);
lean_ctor_set(v_reuseFailAlloc_3058_, 5, v_leInst_x3f_3008_);
lean_ctor_set(v_reuseFailAlloc_3058_, 6, v_ltInst_x3f_3009_);
lean_ctor_set(v_reuseFailAlloc_3058_, 7, v_lawfulOrderLTInst_x3f_3010_);
lean_ctor_set(v_reuseFailAlloc_3058_, 8, v_isPreorderInst_x3f_3011_);
lean_ctor_set(v_reuseFailAlloc_3058_, 9, v_orderedAddInst_x3f_3012_);
lean_ctor_set(v_reuseFailAlloc_3058_, 10, v_isLinearInst_x3f_3013_);
lean_ctor_set(v_reuseFailAlloc_3058_, 11, v_noNatDivInst_x3f_3014_);
lean_ctor_set(v_reuseFailAlloc_3058_, 12, v_ringInst_x3f_3015_);
lean_ctor_set(v_reuseFailAlloc_3058_, 13, v_commRingInst_x3f_3016_);
lean_ctor_set(v_reuseFailAlloc_3058_, 14, v_orderedRingInst_x3f_3017_);
lean_ctor_set(v_reuseFailAlloc_3058_, 15, v_fieldInst_x3f_3018_);
lean_ctor_set(v_reuseFailAlloc_3058_, 16, v_charInst_x3f_3019_);
lean_ctor_set(v_reuseFailAlloc_3058_, 17, v_zero_3020_);
lean_ctor_set(v_reuseFailAlloc_3058_, 18, v_ofNatZero_3021_);
lean_ctor_set(v_reuseFailAlloc_3058_, 19, v_one_x3f_3022_);
lean_ctor_set(v_reuseFailAlloc_3058_, 20, v_leFn_x3f_3023_);
lean_ctor_set(v_reuseFailAlloc_3058_, 21, v_ltFn_x3f_3024_);
lean_ctor_set(v_reuseFailAlloc_3058_, 22, v_addFn_3025_);
lean_ctor_set(v_reuseFailAlloc_3058_, 23, v_zsmulFn_3026_);
lean_ctor_set(v_reuseFailAlloc_3058_, 24, v_nsmulFn_3027_);
lean_ctor_set(v_reuseFailAlloc_3058_, 25, v_zsmulFn_x3f_3028_);
lean_ctor_set(v_reuseFailAlloc_3058_, 26, v_nsmulFn_x3f_3029_);
lean_ctor_set(v_reuseFailAlloc_3058_, 27, v_homomulFn_x3f_3030_);
lean_ctor_set(v_reuseFailAlloc_3058_, 28, v_subFn_3031_);
lean_ctor_set(v_reuseFailAlloc_3058_, 29, v_negFn_3032_);
lean_ctor_set(v_reuseFailAlloc_3058_, 30, v_vars_3033_);
lean_ctor_set(v_reuseFailAlloc_3058_, 31, v_varMap_3034_);
lean_ctor_set(v_reuseFailAlloc_3058_, 32, v_lowers_3035_);
lean_ctor_set(v_reuseFailAlloc_3058_, 33, v_uppers_3036_);
lean_ctor_set(v_reuseFailAlloc_3058_, 34, v___x_3051_);
lean_ctor_set(v_reuseFailAlloc_3058_, 35, v_assignment_3038_);
lean_ctor_set(v_reuseFailAlloc_3058_, 36, v_conflict_x3f_3040_);
lean_ctor_set(v_reuseFailAlloc_3058_, 37, v_diseqSplits_3041_);
lean_ctor_set(v_reuseFailAlloc_3058_, 38, v_elimEqs_3042_);
lean_ctor_set(v_reuseFailAlloc_3058_, 39, v_elimStack_3043_);
lean_ctor_set(v_reuseFailAlloc_3058_, 40, v_occurs_3044_);
lean_ctor_set(v_reuseFailAlloc_3058_, 41, v_ignored_3045_);
lean_ctor_set_uint8(v_reuseFailAlloc_3058_, sizeof(void*)*42, v_caseSplits_3039_);
v___x_3053_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3052_;
}
v_reusejp_3052_:
{
lean_object* v___x_3054_; lean_object* v___x_3056_; 
v___x_3054_ = lean_array_fset(v_xs_x27_3050_, v___y_2985_, v___x_3053_);
if (v_isShared_3001_ == 0)
{
lean_ctor_set(v___x_3000_, 0, v___x_3054_);
v___x_3056_ = v___x_3000_;
goto v_reusejp_3055_;
}
else
{
lean_object* v_reuseFailAlloc_3057_; 
v_reuseFailAlloc_3057_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3057_, 0, v___x_3054_);
lean_ctor_set(v_reuseFailAlloc_3057_, 1, v_typeIdOf_2990_);
lean_ctor_set(v_reuseFailAlloc_3057_, 2, v_exprToStructId_2991_);
lean_ctor_set(v_reuseFailAlloc_3057_, 3, v_exprToStructIdEntries_2992_);
lean_ctor_set(v_reuseFailAlloc_3057_, 4, v_forbiddenNatModules_2993_);
lean_ctor_set(v_reuseFailAlloc_3057_, 5, v_natStructs_2994_);
lean_ctor_set(v_reuseFailAlloc_3057_, 6, v_natTypeIdOf_2995_);
lean_ctor_set(v_reuseFailAlloc_3057_, 7, v_exprToNatStructId_2996_);
v___x_3056_ = v_reuseFailAlloc_3057_;
goto v_reusejp_3055_;
}
v_reusejp_3055_:
{
return v___x_3056_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0___boxed(lean_object* v___y_3069_, lean_object* v_val_3070_, lean_object* v_v_3071_, lean_object* v_s_3072_){
_start:
{
lean_object* v_res_3073_; 
v_res_3073_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0(v___y_3069_, v_val_3070_, v_v_3071_, v_s_3072_);
lean_dec(v_v_3071_);
lean_dec(v___y_3069_);
return v_res_3073_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2(void){
_start:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3079_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1));
v___x_3080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3081_ = l_Lean_Name_append(v___x_3080_, v___x_3079_);
return v___x_3081_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5(void){
_start:
{
lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; 
v___x_3088_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_3089_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3090_ = l_Lean_Name_append(v___x_3089_, v___x_3088_);
return v___x_3090_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7(void){
_start:
{
lean_object* v_cls_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v_cls_3095_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_3096_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3097_ = l_Lean_Name_append(v___x_3096_, v_cls_3095_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(lean_object* v_c_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3163_; lean_object* v___y_3164_; lean_object* v___y_3165_; lean_object* v___y_3166_; lean_object* v_toCold_3169_; lean_object* v_options_3170_; lean_object* v_inheritedTraceOptions_3171_; uint8_t v_hasTrace_3172_; lean_object* v___y_3174_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; 
v_toCold_3169_ = lean_ctor_get(v_a_3108_, 0);
v_options_3170_ = lean_ctor_get(v_toCold_3169_, 2);
v_inheritedTraceOptions_3171_ = lean_ctor_get(v_toCold_3169_, 11);
v_hasTrace_3172_ = lean_ctor_get_uint8(v_options_3170_, sizeof(void*)*1);
if (v_hasTrace_3172_ == 0)
{
v___y_3174_ = v_a_3099_;
v___y_3175_ = v_a_3100_;
v___y_3176_ = v_a_3101_;
v___y_3177_ = v_a_3102_;
v___y_3178_ = v_a_3103_;
v___y_3179_ = v_a_3104_;
v___y_3180_ = v_a_3105_;
v___y_3181_ = v_a_3106_;
v___y_3182_ = v_a_3107_;
v___y_3183_ = v_a_3108_;
v___y_3184_ = v_a_3109_;
goto v___jp_3173_;
}
else
{
lean_object* v_cls_3245_; lean_object* v___x_3246_; uint8_t v___x_3247_; 
v_cls_3245_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_3246_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7);
v___x_3247_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3171_, v_options_3170_, v___x_3246_);
if (v___x_3247_ == 0)
{
v___y_3174_ = v_a_3099_;
v___y_3175_ = v_a_3100_;
v___y_3176_ = v_a_3101_;
v___y_3177_ = v_a_3102_;
v___y_3178_ = v_a_3103_;
v___y_3179_ = v_a_3104_;
v___y_3180_ = v_a_3105_;
v___y_3181_ = v_a_3106_;
v___y_3182_ = v_a_3107_;
v___y_3183_ = v_a_3108_;
v___y_3184_ = v_a_3109_;
goto v___jp_3173_;
}
else
{
lean_object* v___x_3248_; 
v___x_3248_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_3098_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_);
if (lean_obj_tag(v___x_3248_) == 0)
{
lean_object* v_a_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; 
v_a_3249_ = lean_ctor_get(v___x_3248_, 0);
lean_inc(v_a_3249_);
lean_dec_ref_known(v___x_3248_, 1);
v___x_3250_ = l_Lean_MessageData_ofExpr(v_a_3249_);
v___x_3251_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_3245_, v___x_3250_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_);
if (lean_obj_tag(v___x_3251_) == 0)
{
lean_dec_ref_known(v___x_3251_, 1);
v___y_3174_ = v_a_3099_;
v___y_3175_ = v_a_3100_;
v___y_3176_ = v_a_3101_;
v___y_3177_ = v_a_3102_;
v___y_3178_ = v_a_3103_;
v___y_3179_ = v_a_3104_;
v___y_3180_ = v_a_3105_;
v___y_3181_ = v_a_3106_;
v___y_3182_ = v_a_3107_;
v___y_3183_ = v_a_3108_;
v___y_3184_ = v_a_3109_;
goto v___jp_3173_;
}
else
{
lean_dec_ref(v_c_3098_);
return v___x_3251_;
}
}
else
{
lean_object* v_a_3252_; lean_object* v___x_3254_; uint8_t v_isShared_3255_; uint8_t v_isSharedCheck_3259_; 
lean_dec_ref(v_c_3098_);
v_a_3252_ = lean_ctor_get(v___x_3248_, 0);
v_isSharedCheck_3259_ = !lean_is_exclusive(v___x_3248_);
if (v_isSharedCheck_3259_ == 0)
{
v___x_3254_ = v___x_3248_;
v_isShared_3255_ = v_isSharedCheck_3259_;
goto v_resetjp_3253_;
}
else
{
lean_inc(v_a_3252_);
lean_dec(v___x_3248_);
v___x_3254_ = lean_box(0);
v_isShared_3255_ = v_isSharedCheck_3259_;
goto v_resetjp_3253_;
}
v_resetjp_3253_:
{
lean_object* v___x_3257_; 
if (v_isShared_3255_ == 0)
{
v___x_3257_ = v___x_3254_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v_a_3252_);
v___x_3257_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
return v___x_3257_;
}
}
}
}
}
v___jp_3111_:
{
lean_object* v___f_3128_; lean_object* v___x_3129_; 
lean_inc(v___y_3117_);
v___f_3128_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3128_, 0, v___y_3117_);
lean_closure_set(v___f_3128_, 1, v___y_3113_);
lean_closure_set(v___f_3128_, 2, v___y_3112_);
v___x_3129_ = l_Lean_Grind_Linarith_Poly_updateOccs(v___y_3114_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_);
if (lean_obj_tag(v___x_3129_) == 0)
{
lean_object* v___x_3130_; lean_object* v___x_3131_; 
lean_dec_ref_known(v___x_3129_, 1);
v___x_3130_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_3131_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3130_, v___f_3128_, v___y_3118_);
if (lean_obj_tag(v___x_3131_) == 0)
{
lean_object* v___x_3132_; 
lean_dec_ref_known(v___x_3131_, 1);
v___x_3132_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_);
if (lean_obj_tag(v___x_3132_) == 0)
{
lean_object* v_a_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3145_; 
v_a_3133_ = lean_ctor_get(v___x_3132_, 0);
v_isSharedCheck_3145_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3145_ == 0)
{
v___x_3135_ = v___x_3132_;
v_isShared_3136_ = v_isSharedCheck_3145_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_a_3133_);
lean_dec(v___x_3132_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3145_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
uint8_t v___x_3137_; uint8_t v___x_3138_; uint8_t v___x_3139_; 
v___x_3137_ = 0;
v___x_3138_ = lean_unbox(v_a_3133_);
lean_dec(v_a_3133_);
v___x_3139_ = l_Lean_instBEqLBool_beq(v___x_3138_, v___x_3137_);
if (v___x_3139_ == 0)
{
lean_object* v___x_3140_; lean_object* v___x_3142_; 
lean_dec(v___y_3115_);
v___x_3140_ = lean_box(0);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 0, v___x_3140_);
v___x_3142_ = v___x_3135_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v___x_3140_);
v___x_3142_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
return v___x_3142_;
}
}
else
{
lean_object* v___x_3144_; 
lean_del_object(v___x_3135_);
v___x_3144_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v___y_3115_, v___y_3117_, v___y_3118_);
return v___x_3144_;
}
}
}
else
{
lean_object* v_a_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3153_; 
lean_dec(v___y_3115_);
v_a_3146_ = lean_ctor_get(v___x_3132_, 0);
v_isSharedCheck_3153_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3153_ == 0)
{
v___x_3148_ = v___x_3132_;
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_a_3146_);
lean_dec(v___x_3132_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v___x_3151_; 
if (v_isShared_3149_ == 0)
{
v___x_3151_ = v___x_3148_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_a_3146_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
}
}
else
{
lean_dec_ref(v___y_3116_);
lean_dec(v___y_3115_);
return v___x_3131_;
}
}
else
{
lean_dec_ref(v___f_3128_);
lean_dec_ref(v___y_3116_);
lean_dec(v___y_3115_);
return v___x_3129_;
}
}
v___jp_3154_:
{
lean_object* v___x_3167_; lean_object* v___x_3168_; 
v___x_3167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3167_, 0, v___y_3155_);
v___x_3168_ = l_Lean_Meta_Grind_Arith_Linear_setInconsistent(v___x_3167_, v___y_3156_, v___y_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_, v___y_3164_, v___y_3165_, v___y_3166_);
return v___x_3168_;
}
v___jp_3173_:
{
lean_object* v___x_3185_; 
lean_inc_ref(v___y_3183_);
v___x_3185_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(v_c_3098_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_);
if (lean_obj_tag(v___x_3185_) == 0)
{
lean_object* v_a_3186_; lean_object* v___x_3188_; uint8_t v_isShared_3189_; uint8_t v_isSharedCheck_3236_; 
v_a_3186_ = lean_ctor_get(v___x_3185_, 0);
v_isSharedCheck_3236_ = !lean_is_exclusive(v___x_3185_);
if (v_isSharedCheck_3236_ == 0)
{
v___x_3188_ = v___x_3185_;
v_isShared_3189_ = v_isSharedCheck_3236_;
goto v_resetjp_3187_;
}
else
{
lean_inc(v_a_3186_);
lean_dec(v___x_3185_);
v___x_3188_ = lean_box(0);
v_isShared_3189_ = v_isSharedCheck_3236_;
goto v_resetjp_3187_;
}
v_resetjp_3187_:
{
if (lean_obj_tag(v_a_3186_) == 0)
{
lean_object* v___x_3190_; lean_object* v___x_3192_; 
v___x_3190_ = lean_box(0);
if (v_isShared_3189_ == 0)
{
lean_ctor_set(v___x_3188_, 0, v___x_3190_);
v___x_3192_ = v___x_3188_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v___x_3190_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
return v___x_3192_;
}
}
else
{
lean_object* v_val_3194_; lean_object* v_p_3195_; 
lean_del_object(v___x_3188_);
v_val_3194_ = lean_ctor_get(v_a_3186_, 0);
lean_inc(v_val_3194_);
lean_dec_ref_known(v_a_3186_, 1);
v_p_3195_ = lean_ctor_get(v_val_3194_, 0);
if (lean_obj_tag(v_p_3195_) == 0)
{
lean_object* v_toCold_3196_; lean_object* v_options_3197_; uint8_t v_hasTrace_3198_; 
v_toCold_3196_ = lean_ctor_get(v___y_3183_, 0);
v_options_3197_ = lean_ctor_get(v_toCold_3196_, 2);
v_hasTrace_3198_ = lean_ctor_get_uint8(v_options_3197_, sizeof(void*)*1);
if (v_hasTrace_3198_ == 0)
{
v___y_3155_ = v_val_3194_;
v___y_3156_ = v___y_3174_;
v___y_3157_ = v___y_3175_;
v___y_3158_ = v___y_3176_;
v___y_3159_ = v___y_3177_;
v___y_3160_ = v___y_3178_;
v___y_3161_ = v___y_3179_;
v___y_3162_ = v___y_3180_;
v___y_3163_ = v___y_3181_;
v___y_3164_ = v___y_3182_;
v___y_3165_ = v___y_3183_;
v___y_3166_ = v___y_3184_;
goto v___jp_3154_;
}
else
{
lean_object* v_inheritedTraceOptions_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; uint8_t v___x_3202_; 
v_inheritedTraceOptions_3199_ = lean_ctor_get(v_toCold_3196_, 11);
v___x_3200_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1));
v___x_3201_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2);
v___x_3202_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3199_, v_options_3197_, v___x_3201_);
if (v___x_3202_ == 0)
{
v___y_3155_ = v_val_3194_;
v___y_3156_ = v___y_3174_;
v___y_3157_ = v___y_3175_;
v___y_3158_ = v___y_3176_;
v___y_3159_ = v___y_3177_;
v___y_3160_ = v___y_3178_;
v___y_3161_ = v___y_3179_;
v___y_3162_ = v___y_3180_;
v___y_3163_ = v___y_3181_;
v___y_3164_ = v___y_3182_;
v___y_3165_ = v___y_3183_;
v___y_3166_ = v___y_3184_;
goto v___jp_3154_;
}
else
{
lean_object* v___x_3203_; 
v___x_3203_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_val_3194_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_);
if (lean_obj_tag(v___x_3203_) == 0)
{
lean_object* v_a_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; 
v_a_3204_ = lean_ctor_get(v___x_3203_, 0);
lean_inc(v_a_3204_);
lean_dec_ref_known(v___x_3203_, 1);
v___x_3205_ = l_Lean_MessageData_ofExpr(v_a_3204_);
v___x_3206_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_3200_, v___x_3205_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_);
if (lean_obj_tag(v___x_3206_) == 0)
{
lean_dec_ref_known(v___x_3206_, 1);
v___y_3155_ = v_val_3194_;
v___y_3156_ = v___y_3174_;
v___y_3157_ = v___y_3175_;
v___y_3158_ = v___y_3176_;
v___y_3159_ = v___y_3177_;
v___y_3160_ = v___y_3178_;
v___y_3161_ = v___y_3179_;
v___y_3162_ = v___y_3180_;
v___y_3163_ = v___y_3181_;
v___y_3164_ = v___y_3182_;
v___y_3165_ = v___y_3183_;
v___y_3166_ = v___y_3184_;
goto v___jp_3154_;
}
else
{
lean_dec(v_val_3194_);
return v___x_3206_;
}
}
else
{
lean_object* v_a_3207_; lean_object* v___x_3209_; uint8_t v_isShared_3210_; uint8_t v_isSharedCheck_3214_; 
lean_dec(v_val_3194_);
v_a_3207_ = lean_ctor_get(v___x_3203_, 0);
v_isSharedCheck_3214_ = !lean_is_exclusive(v___x_3203_);
if (v_isSharedCheck_3214_ == 0)
{
v___x_3209_ = v___x_3203_;
v_isShared_3210_ = v_isSharedCheck_3214_;
goto v_resetjp_3208_;
}
else
{
lean_inc(v_a_3207_);
lean_dec(v___x_3203_);
v___x_3209_ = lean_box(0);
v_isShared_3210_ = v_isSharedCheck_3214_;
goto v_resetjp_3208_;
}
v_resetjp_3208_:
{
lean_object* v___x_3212_; 
if (v_isShared_3210_ == 0)
{
v___x_3212_ = v___x_3209_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v_a_3207_);
v___x_3212_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
return v___x_3212_;
}
}
}
}
}
}
else
{
lean_object* v_toCold_3215_; lean_object* v_options_3216_; uint8_t v_hasTrace_3217_; 
lean_inc_ref(v_p_3195_);
v_toCold_3215_ = lean_ctor_get(v___y_3183_, 0);
v_options_3216_ = lean_ctor_get(v_toCold_3215_, 2);
v_hasTrace_3217_ = lean_ctor_get_uint8(v_options_3216_, sizeof(void*)*1);
if (v_hasTrace_3217_ == 0)
{
lean_object* v_v_3218_; 
v_v_3218_ = lean_ctor_get(v_p_3195_, 1);
lean_inc_n(v_v_3218_, 2);
lean_inc(v_val_3194_);
v___y_3112_ = v_v_3218_;
v___y_3113_ = v_val_3194_;
v___y_3114_ = v_p_3195_;
v___y_3115_ = v_v_3218_;
v___y_3116_ = v_val_3194_;
v___y_3117_ = v___y_3174_;
v___y_3118_ = v___y_3175_;
v___y_3119_ = v___y_3176_;
v___y_3120_ = v___y_3177_;
v___y_3121_ = v___y_3178_;
v___y_3122_ = v___y_3179_;
v___y_3123_ = v___y_3180_;
v___y_3124_ = v___y_3181_;
v___y_3125_ = v___y_3182_;
v___y_3126_ = v___y_3183_;
v___y_3127_ = v___y_3184_;
goto v___jp_3111_;
}
else
{
lean_object* v_v_3219_; lean_object* v_inheritedTraceOptions_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; uint8_t v___x_3223_; 
v_v_3219_ = lean_ctor_get(v_p_3195_, 1);
lean_inc(v_v_3219_);
v_inheritedTraceOptions_3220_ = lean_ctor_get(v_toCold_3215_, 11);
v___x_3221_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_3222_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5);
v___x_3223_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3220_, v_options_3216_, v___x_3222_);
if (v___x_3223_ == 0)
{
lean_inc(v_val_3194_);
lean_inc(v_v_3219_);
v___y_3112_ = v_v_3219_;
v___y_3113_ = v_val_3194_;
v___y_3114_ = v_p_3195_;
v___y_3115_ = v_v_3219_;
v___y_3116_ = v_val_3194_;
v___y_3117_ = v___y_3174_;
v___y_3118_ = v___y_3175_;
v___y_3119_ = v___y_3176_;
v___y_3120_ = v___y_3177_;
v___y_3121_ = v___y_3178_;
v___y_3122_ = v___y_3179_;
v___y_3123_ = v___y_3180_;
v___y_3124_ = v___y_3181_;
v___y_3125_ = v___y_3182_;
v___y_3126_ = v___y_3183_;
v___y_3127_ = v___y_3184_;
goto v___jp_3111_;
}
else
{
lean_object* v___x_3224_; 
v___x_3224_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_val_3194_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_);
if (lean_obj_tag(v___x_3224_) == 0)
{
lean_object* v_a_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; 
v_a_3225_ = lean_ctor_get(v___x_3224_, 0);
lean_inc(v_a_3225_);
lean_dec_ref_known(v___x_3224_, 1);
v___x_3226_ = l_Lean_MessageData_ofExpr(v_a_3225_);
v___x_3227_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_3221_, v___x_3226_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_);
if (lean_obj_tag(v___x_3227_) == 0)
{
lean_dec_ref_known(v___x_3227_, 1);
lean_inc(v_val_3194_);
lean_inc(v_v_3219_);
v___y_3112_ = v_v_3219_;
v___y_3113_ = v_val_3194_;
v___y_3114_ = v_p_3195_;
v___y_3115_ = v_v_3219_;
v___y_3116_ = v_val_3194_;
v___y_3117_ = v___y_3174_;
v___y_3118_ = v___y_3175_;
v___y_3119_ = v___y_3176_;
v___y_3120_ = v___y_3177_;
v___y_3121_ = v___y_3178_;
v___y_3122_ = v___y_3179_;
v___y_3123_ = v___y_3180_;
v___y_3124_ = v___y_3181_;
v___y_3125_ = v___y_3182_;
v___y_3126_ = v___y_3183_;
v___y_3127_ = v___y_3184_;
goto v___jp_3111_;
}
else
{
lean_dec(v_v_3219_);
lean_dec_ref_known(v_p_3195_, 3);
lean_dec(v_val_3194_);
return v___x_3227_;
}
}
else
{
lean_object* v_a_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3235_; 
lean_dec(v_v_3219_);
lean_dec_ref_known(v_p_3195_, 3);
lean_dec(v_val_3194_);
v_a_3228_ = lean_ctor_get(v___x_3224_, 0);
v_isSharedCheck_3235_ = !lean_is_exclusive(v___x_3224_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3230_ = v___x_3224_;
v_isShared_3231_ = v_isSharedCheck_3235_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_a_3228_);
lean_dec(v___x_3224_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3235_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v___x_3233_; 
if (v_isShared_3231_ == 0)
{
v___x_3233_ = v___x_3230_;
goto v_reusejp_3232_;
}
else
{
lean_object* v_reuseFailAlloc_3234_; 
v_reuseFailAlloc_3234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3234_, 0, v_a_3228_);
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
}
}
}
}
}
else
{
lean_object* v_a_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3244_; 
v_a_3237_ = lean_ctor_get(v___x_3185_, 0);
v_isSharedCheck_3244_ = !lean_is_exclusive(v___x_3185_);
if (v_isSharedCheck_3244_ == 0)
{
v___x_3239_ = v___x_3185_;
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_a_3237_);
lean_dec(v___x_3185_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___boxed(lean_object* v_c_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_){
_start:
{
lean_object* v_res_3273_; 
v_res_3273_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v_c_3260_, v_a_3261_, v_a_3262_, v_a_3263_, v_a_3264_, v_a_3265_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_);
lean_dec(v_a_3271_);
lean_dec_ref(v_a_3270_);
lean_dec(v_a_3269_);
lean_dec_ref(v_a_3268_);
lean_dec(v_a_3267_);
lean_dec_ref(v_a_3266_);
lean_dec(v_a_3265_);
lean_dec_ref(v_a_3264_);
lean_dec(v_a_3263_);
lean_dec(v_a_3262_);
lean_dec(v_a_3261_);
return v_res_3273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_3274_, lean_object* v_as_3275_, size_t v_sz_3276_, size_t v_i_3277_, lean_object* v_b_3278_){
_start:
{
uint8_t v___x_3279_; 
v___x_3279_ = lean_usize_dec_lt(v_i_3277_, v_sz_3276_);
if (v___x_3279_ == 0)
{
return v_b_3278_;
}
else
{
lean_object* v_snd_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3321_; 
v_snd_3280_ = lean_ctor_get(v_b_3278_, 1);
v_isSharedCheck_3321_ = !lean_is_exclusive(v_b_3278_);
if (v_isSharedCheck_3321_ == 0)
{
lean_object* v_unused_3322_; 
v_unused_3322_ = lean_ctor_get(v_b_3278_, 0);
lean_dec(v_unused_3322_);
v___x_3282_ = v_b_3278_;
v_isShared_3283_ = v_isSharedCheck_3321_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_snd_3280_);
lean_dec(v_b_3278_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3321_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v_fst_3284_; lean_object* v_snd_3285_; lean_object* v___x_3287_; uint8_t v_isShared_3288_; uint8_t v_isSharedCheck_3320_; 
v_fst_3284_ = lean_ctor_get(v_snd_3280_, 0);
v_snd_3285_ = lean_ctor_get(v_snd_3280_, 1);
v_isSharedCheck_3320_ = !lean_is_exclusive(v_snd_3280_);
if (v_isSharedCheck_3320_ == 0)
{
v___x_3287_ = v_snd_3280_;
v_isShared_3288_ = v_isSharedCheck_3320_;
goto v_resetjp_3286_;
}
else
{
lean_inc(v_snd_3285_);
lean_inc(v_fst_3284_);
lean_dec(v_snd_3280_);
v___x_3287_ = lean_box(0);
v_isShared_3288_ = v_isSharedCheck_3320_;
goto v_resetjp_3286_;
}
v_resetjp_3286_:
{
lean_object* v_a_3289_; lean_object* v_p_3290_; lean_object* v___x_3291_; lean_object* v_a_3293_; lean_object* v_b_3300_; lean_object* v___x_3301_; uint8_t v___x_3302_; 
v_a_3289_ = lean_array_uget(v_as_3275_, v_i_3277_);
v_p_3290_ = lean_ctor_get(v_a_3289_, 0);
v___x_3291_ = lean_box(0);
v_b_3300_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3290_, v_x_3274_);
v___x_3301_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3302_ = lean_int_dec_eq(v_b_3300_, v___x_3301_);
if (v___x_3302_ == 0)
{
lean_object* v___x_3304_; 
lean_inc(v_a_3289_);
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 1, v_a_3289_);
lean_ctor_set(v___x_3282_, 0, v_b_3300_);
v___x_3304_ = v___x_3282_;
goto v_reusejp_3303_;
}
else
{
lean_object* v_reuseFailAlloc_3315_; 
v_reuseFailAlloc_3315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3315_, 0, v_b_3300_);
lean_ctor_set(v_reuseFailAlloc_3315_, 1, v_a_3289_);
v___x_3304_ = v_reuseFailAlloc_3315_;
goto v_reusejp_3303_;
}
v_reusejp_3303_:
{
lean_object* v___x_3306_; uint8_t v_isShared_3307_; uint8_t v_isSharedCheck_3312_; 
v_isSharedCheck_3312_ = !lean_is_exclusive(v_a_3289_);
if (v_isSharedCheck_3312_ == 0)
{
lean_object* v_unused_3313_; lean_object* v_unused_3314_; 
v_unused_3313_ = lean_ctor_get(v_a_3289_, 1);
lean_dec(v_unused_3313_);
v_unused_3314_ = lean_ctor_get(v_a_3289_, 0);
lean_dec(v_unused_3314_);
v___x_3306_ = v_a_3289_;
v_isShared_3307_ = v_isSharedCheck_3312_;
goto v_resetjp_3305_;
}
else
{
lean_dec(v_a_3289_);
v___x_3306_ = lean_box(0);
v_isShared_3307_ = v_isSharedCheck_3312_;
goto v_resetjp_3305_;
}
v_resetjp_3305_:
{
lean_object* v_todo_3308_; lean_object* v___x_3310_; 
v_todo_3308_ = lean_array_push(v_snd_3285_, v___x_3304_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 1, v_todo_3308_);
lean_ctor_set(v___x_3306_, 0, v_fst_3284_);
v___x_3310_ = v___x_3306_;
goto v_reusejp_3309_;
}
else
{
lean_object* v_reuseFailAlloc_3311_; 
v_reuseFailAlloc_3311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3311_, 0, v_fst_3284_);
lean_ctor_set(v_reuseFailAlloc_3311_, 1, v_todo_3308_);
v___x_3310_ = v_reuseFailAlloc_3311_;
goto v_reusejp_3309_;
}
v_reusejp_3309_:
{
v_a_3293_ = v___x_3310_;
goto v___jp_3292_;
}
}
}
}
else
{
lean_object* v_cs_x27_3316_; lean_object* v___x_3318_; 
lean_dec(v_b_3300_);
v_cs_x27_3316_ = l_Lean_PersistentArray_push___redArg(v_fst_3284_, v_a_3289_);
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 1, v_snd_3285_);
lean_ctor_set(v___x_3282_, 0, v_cs_x27_3316_);
v___x_3318_ = v___x_3282_;
goto v_reusejp_3317_;
}
else
{
lean_object* v_reuseFailAlloc_3319_; 
v_reuseFailAlloc_3319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3319_, 0, v_cs_x27_3316_);
lean_ctor_set(v_reuseFailAlloc_3319_, 1, v_snd_3285_);
v___x_3318_ = v_reuseFailAlloc_3319_;
goto v_reusejp_3317_;
}
v_reusejp_3317_:
{
v_a_3293_ = v___x_3318_;
goto v___jp_3292_;
}
}
v___jp_3292_:
{
lean_object* v___x_3295_; 
if (v_isShared_3288_ == 0)
{
lean_ctor_set(v___x_3287_, 1, v_a_3293_);
lean_ctor_set(v___x_3287_, 0, v___x_3291_);
v___x_3295_ = v___x_3287_;
goto v_reusejp_3294_;
}
else
{
lean_object* v_reuseFailAlloc_3299_; 
v_reuseFailAlloc_3299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3299_, 0, v___x_3291_);
lean_ctor_set(v_reuseFailAlloc_3299_, 1, v_a_3293_);
v___x_3295_ = v_reuseFailAlloc_3299_;
goto v_reusejp_3294_;
}
v_reusejp_3294_:
{
size_t v___x_3296_; size_t v___x_3297_; 
v___x_3296_ = ((size_t)1ULL);
v___x_3297_ = lean_usize_add(v_i_3277_, v___x_3296_);
v_i_3277_ = v___x_3297_;
v_b_3278_ = v___x_3295_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_x_3323_, lean_object* v_as_3324_, lean_object* v_sz_3325_, lean_object* v_i_3326_, lean_object* v_b_3327_){
_start:
{
size_t v_sz_boxed_3328_; size_t v_i_boxed_3329_; lean_object* v_res_3330_; 
v_sz_boxed_3328_ = lean_unbox_usize(v_sz_3325_);
lean_dec(v_sz_3325_);
v_i_boxed_3329_ = lean_unbox_usize(v_i_3326_);
lean_dec(v_i_3326_);
v_res_3330_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(v_x_3323_, v_as_3324_, v_sz_boxed_3328_, v_i_boxed_3329_, v_b_3327_);
lean_dec_ref(v_as_3324_);
lean_dec(v_x_3323_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(lean_object* v_x_3331_, lean_object* v_as_3332_, size_t v_sz_3333_, size_t v_i_3334_, lean_object* v_b_3335_){
_start:
{
uint8_t v___x_3336_; 
v___x_3336_ = lean_usize_dec_lt(v_i_3334_, v_sz_3333_);
if (v___x_3336_ == 0)
{
return v_b_3335_;
}
else
{
lean_object* v_snd_3337_; lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3378_; 
v_snd_3337_ = lean_ctor_get(v_b_3335_, 1);
v_isSharedCheck_3378_ = !lean_is_exclusive(v_b_3335_);
if (v_isSharedCheck_3378_ == 0)
{
lean_object* v_unused_3379_; 
v_unused_3379_ = lean_ctor_get(v_b_3335_, 0);
lean_dec(v_unused_3379_);
v___x_3339_ = v_b_3335_;
v_isShared_3340_ = v_isSharedCheck_3378_;
goto v_resetjp_3338_;
}
else
{
lean_inc(v_snd_3337_);
lean_dec(v_b_3335_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3378_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v_fst_3341_; lean_object* v_snd_3342_; lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3377_; 
v_fst_3341_ = lean_ctor_get(v_snd_3337_, 0);
v_snd_3342_ = lean_ctor_get(v_snd_3337_, 1);
v_isSharedCheck_3377_ = !lean_is_exclusive(v_snd_3337_);
if (v_isSharedCheck_3377_ == 0)
{
v___x_3344_ = v_snd_3337_;
v_isShared_3345_ = v_isSharedCheck_3377_;
goto v_resetjp_3343_;
}
else
{
lean_inc(v_snd_3342_);
lean_inc(v_fst_3341_);
lean_dec(v_snd_3337_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3377_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v_a_3346_; lean_object* v_p_3347_; lean_object* v___x_3348_; lean_object* v_a_3350_; lean_object* v_b_3357_; lean_object* v___x_3358_; uint8_t v___x_3359_; 
v_a_3346_ = lean_array_uget(v_as_3332_, v_i_3334_);
v_p_3347_ = lean_ctor_get(v_a_3346_, 0);
v___x_3348_ = lean_box(0);
v_b_3357_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3347_, v_x_3331_);
v___x_3358_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3359_ = lean_int_dec_eq(v_b_3357_, v___x_3358_);
if (v___x_3359_ == 0)
{
lean_object* v___x_3361_; 
lean_inc(v_a_3346_);
if (v_isShared_3340_ == 0)
{
lean_ctor_set(v___x_3339_, 1, v_a_3346_);
lean_ctor_set(v___x_3339_, 0, v_b_3357_);
v___x_3361_ = v___x_3339_;
goto v_reusejp_3360_;
}
else
{
lean_object* v_reuseFailAlloc_3372_; 
v_reuseFailAlloc_3372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3372_, 0, v_b_3357_);
lean_ctor_set(v_reuseFailAlloc_3372_, 1, v_a_3346_);
v___x_3361_ = v_reuseFailAlloc_3372_;
goto v_reusejp_3360_;
}
v_reusejp_3360_:
{
lean_object* v___x_3363_; uint8_t v_isShared_3364_; uint8_t v_isSharedCheck_3369_; 
v_isSharedCheck_3369_ = !lean_is_exclusive(v_a_3346_);
if (v_isSharedCheck_3369_ == 0)
{
lean_object* v_unused_3370_; lean_object* v_unused_3371_; 
v_unused_3370_ = lean_ctor_get(v_a_3346_, 1);
lean_dec(v_unused_3370_);
v_unused_3371_ = lean_ctor_get(v_a_3346_, 0);
lean_dec(v_unused_3371_);
v___x_3363_ = v_a_3346_;
v_isShared_3364_ = v_isSharedCheck_3369_;
goto v_resetjp_3362_;
}
else
{
lean_dec(v_a_3346_);
v___x_3363_ = lean_box(0);
v_isShared_3364_ = v_isSharedCheck_3369_;
goto v_resetjp_3362_;
}
v_resetjp_3362_:
{
lean_object* v_todo_3365_; lean_object* v___x_3367_; 
v_todo_3365_ = lean_array_push(v_snd_3342_, v___x_3361_);
if (v_isShared_3364_ == 0)
{
lean_ctor_set(v___x_3363_, 1, v_todo_3365_);
lean_ctor_set(v___x_3363_, 0, v_fst_3341_);
v___x_3367_ = v___x_3363_;
goto v_reusejp_3366_;
}
else
{
lean_object* v_reuseFailAlloc_3368_; 
v_reuseFailAlloc_3368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3368_, 0, v_fst_3341_);
lean_ctor_set(v_reuseFailAlloc_3368_, 1, v_todo_3365_);
v___x_3367_ = v_reuseFailAlloc_3368_;
goto v_reusejp_3366_;
}
v_reusejp_3366_:
{
v_a_3350_ = v___x_3367_;
goto v___jp_3349_;
}
}
}
}
else
{
lean_object* v_cs_x27_3373_; lean_object* v___x_3375_; 
lean_dec(v_b_3357_);
v_cs_x27_3373_ = l_Lean_PersistentArray_push___redArg(v_fst_3341_, v_a_3346_);
if (v_isShared_3340_ == 0)
{
lean_ctor_set(v___x_3339_, 1, v_snd_3342_);
lean_ctor_set(v___x_3339_, 0, v_cs_x27_3373_);
v___x_3375_ = v___x_3339_;
goto v_reusejp_3374_;
}
else
{
lean_object* v_reuseFailAlloc_3376_; 
v_reuseFailAlloc_3376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3376_, 0, v_cs_x27_3373_);
lean_ctor_set(v_reuseFailAlloc_3376_, 1, v_snd_3342_);
v___x_3375_ = v_reuseFailAlloc_3376_;
goto v_reusejp_3374_;
}
v_reusejp_3374_:
{
v_a_3350_ = v___x_3375_;
goto v___jp_3349_;
}
}
v___jp_3349_:
{
lean_object* v___x_3352_; 
if (v_isShared_3345_ == 0)
{
lean_ctor_set(v___x_3344_, 1, v_a_3350_);
lean_ctor_set(v___x_3344_, 0, v___x_3348_);
v___x_3352_ = v___x_3344_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v___x_3348_);
lean_ctor_set(v_reuseFailAlloc_3356_, 1, v_a_3350_);
v___x_3352_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
size_t v___x_3353_; size_t v___x_3354_; lean_object* v___x_3355_; 
v___x_3353_ = ((size_t)1ULL);
v___x_3354_ = lean_usize_add(v_i_3334_, v___x_3353_);
v___x_3355_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(v_x_3331_, v_as_3332_, v_sz_3333_, v___x_3354_, v___x_3352_);
return v___x_3355_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2___boxed(lean_object* v_x_3380_, lean_object* v_as_3381_, lean_object* v_sz_3382_, lean_object* v_i_3383_, lean_object* v_b_3384_){
_start:
{
size_t v_sz_boxed_3385_; size_t v_i_boxed_3386_; lean_object* v_res_3387_; 
v_sz_boxed_3385_ = lean_unbox_usize(v_sz_3382_);
lean_dec(v_sz_3382_);
v_i_boxed_3386_ = lean_unbox_usize(v_i_3383_);
lean_dec(v_i_3383_);
v_res_3387_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(v_x_3380_, v_as_3381_, v_sz_boxed_3385_, v_i_boxed_3386_, v_b_3384_);
lean_dec_ref(v_as_3381_);
lean_dec(v_x_3380_);
return v_res_3387_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_x_3388_, lean_object* v_as_3389_, size_t v_sz_3390_, size_t v_i_3391_, lean_object* v_b_3392_){
_start:
{
uint8_t v___x_3393_; 
v___x_3393_ = lean_usize_dec_lt(v_i_3391_, v_sz_3390_);
if (v___x_3393_ == 0)
{
return v_b_3392_;
}
else
{
lean_object* v_snd_3394_; lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3435_; 
v_snd_3394_ = lean_ctor_get(v_b_3392_, 1);
v_isSharedCheck_3435_ = !lean_is_exclusive(v_b_3392_);
if (v_isSharedCheck_3435_ == 0)
{
lean_object* v_unused_3436_; 
v_unused_3436_ = lean_ctor_get(v_b_3392_, 0);
lean_dec(v_unused_3436_);
v___x_3396_ = v_b_3392_;
v_isShared_3397_ = v_isSharedCheck_3435_;
goto v_resetjp_3395_;
}
else
{
lean_inc(v_snd_3394_);
lean_dec(v_b_3392_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3435_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v_fst_3398_; lean_object* v_snd_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3434_; 
v_fst_3398_ = lean_ctor_get(v_snd_3394_, 0);
v_snd_3399_ = lean_ctor_get(v_snd_3394_, 1);
v_isSharedCheck_3434_ = !lean_is_exclusive(v_snd_3394_);
if (v_isSharedCheck_3434_ == 0)
{
v___x_3401_ = v_snd_3394_;
v_isShared_3402_ = v_isSharedCheck_3434_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_snd_3399_);
lean_inc(v_fst_3398_);
lean_dec(v_snd_3394_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3434_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v_a_3403_; lean_object* v_p_3404_; lean_object* v___x_3405_; lean_object* v_a_3407_; lean_object* v_b_3414_; lean_object* v___x_3415_; uint8_t v___x_3416_; 
v_a_3403_ = lean_array_uget(v_as_3389_, v_i_3391_);
v_p_3404_ = lean_ctor_get(v_a_3403_, 0);
v___x_3405_ = lean_box(0);
v_b_3414_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3404_, v_x_3388_);
v___x_3415_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3416_ = lean_int_dec_eq(v_b_3414_, v___x_3415_);
if (v___x_3416_ == 0)
{
lean_object* v___x_3418_; 
lean_inc(v_a_3403_);
if (v_isShared_3397_ == 0)
{
lean_ctor_set(v___x_3396_, 1, v_a_3403_);
lean_ctor_set(v___x_3396_, 0, v_b_3414_);
v___x_3418_ = v___x_3396_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v_b_3414_);
lean_ctor_set(v_reuseFailAlloc_3429_, 1, v_a_3403_);
v___x_3418_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
lean_object* v___x_3420_; uint8_t v_isShared_3421_; uint8_t v_isSharedCheck_3426_; 
v_isSharedCheck_3426_ = !lean_is_exclusive(v_a_3403_);
if (v_isSharedCheck_3426_ == 0)
{
lean_object* v_unused_3427_; lean_object* v_unused_3428_; 
v_unused_3427_ = lean_ctor_get(v_a_3403_, 1);
lean_dec(v_unused_3427_);
v_unused_3428_ = lean_ctor_get(v_a_3403_, 0);
lean_dec(v_unused_3428_);
v___x_3420_ = v_a_3403_;
v_isShared_3421_ = v_isSharedCheck_3426_;
goto v_resetjp_3419_;
}
else
{
lean_dec(v_a_3403_);
v___x_3420_ = lean_box(0);
v_isShared_3421_ = v_isSharedCheck_3426_;
goto v_resetjp_3419_;
}
v_resetjp_3419_:
{
lean_object* v_todo_3422_; lean_object* v___x_3424_; 
v_todo_3422_ = lean_array_push(v_snd_3399_, v___x_3418_);
if (v_isShared_3421_ == 0)
{
lean_ctor_set(v___x_3420_, 1, v_todo_3422_);
lean_ctor_set(v___x_3420_, 0, v_fst_3398_);
v___x_3424_ = v___x_3420_;
goto v_reusejp_3423_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v_fst_3398_);
lean_ctor_set(v_reuseFailAlloc_3425_, 1, v_todo_3422_);
v___x_3424_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3423_;
}
v_reusejp_3423_:
{
v_a_3407_ = v___x_3424_;
goto v___jp_3406_;
}
}
}
}
else
{
lean_object* v_cs_x27_3430_; lean_object* v___x_3432_; 
lean_dec(v_b_3414_);
v_cs_x27_3430_ = l_Lean_PersistentArray_push___redArg(v_fst_3398_, v_a_3403_);
if (v_isShared_3397_ == 0)
{
lean_ctor_set(v___x_3396_, 1, v_snd_3399_);
lean_ctor_set(v___x_3396_, 0, v_cs_x27_3430_);
v___x_3432_ = v___x_3396_;
goto v_reusejp_3431_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v_cs_x27_3430_);
lean_ctor_set(v_reuseFailAlloc_3433_, 1, v_snd_3399_);
v___x_3432_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3431_;
}
v_reusejp_3431_:
{
v_a_3407_ = v___x_3432_;
goto v___jp_3406_;
}
}
v___jp_3406_:
{
lean_object* v___x_3409_; 
if (v_isShared_3402_ == 0)
{
lean_ctor_set(v___x_3401_, 1, v_a_3407_);
lean_ctor_set(v___x_3401_, 0, v___x_3405_);
v___x_3409_ = v___x_3401_;
goto v_reusejp_3408_;
}
else
{
lean_object* v_reuseFailAlloc_3413_; 
v_reuseFailAlloc_3413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3413_, 0, v___x_3405_);
lean_ctor_set(v_reuseFailAlloc_3413_, 1, v_a_3407_);
v___x_3409_ = v_reuseFailAlloc_3413_;
goto v_reusejp_3408_;
}
v_reusejp_3408_:
{
size_t v___x_3410_; size_t v___x_3411_; 
v___x_3410_ = ((size_t)1ULL);
v___x_3411_ = lean_usize_add(v_i_3391_, v___x_3410_);
v_i_3391_ = v___x_3411_;
v_b_3392_ = v___x_3409_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_x_3437_, lean_object* v_as_3438_, lean_object* v_sz_3439_, lean_object* v_i_3440_, lean_object* v_b_3441_){
_start:
{
size_t v_sz_boxed_3442_; size_t v_i_boxed_3443_; lean_object* v_res_3444_; 
v_sz_boxed_3442_ = lean_unbox_usize(v_sz_3439_);
lean_dec(v_sz_3439_);
v_i_boxed_3443_ = lean_unbox_usize(v_i_3440_);
lean_dec(v_i_3440_);
v_res_3444_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_3437_, v_as_3438_, v_sz_boxed_3442_, v_i_boxed_3443_, v_b_3441_);
lean_dec_ref(v_as_3438_);
lean_dec(v_x_3437_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_3445_, lean_object* v_as_3446_, size_t v_sz_3447_, size_t v_i_3448_, lean_object* v_b_3449_){
_start:
{
uint8_t v___x_3450_; 
v___x_3450_ = lean_usize_dec_lt(v_i_3448_, v_sz_3447_);
if (v___x_3450_ == 0)
{
return v_b_3449_;
}
else
{
lean_object* v_snd_3451_; lean_object* v___x_3453_; uint8_t v_isShared_3454_; uint8_t v_isSharedCheck_3492_; 
v_snd_3451_ = lean_ctor_get(v_b_3449_, 1);
v_isSharedCheck_3492_ = !lean_is_exclusive(v_b_3449_);
if (v_isSharedCheck_3492_ == 0)
{
lean_object* v_unused_3493_; 
v_unused_3493_ = lean_ctor_get(v_b_3449_, 0);
lean_dec(v_unused_3493_);
v___x_3453_ = v_b_3449_;
v_isShared_3454_ = v_isSharedCheck_3492_;
goto v_resetjp_3452_;
}
else
{
lean_inc(v_snd_3451_);
lean_dec(v_b_3449_);
v___x_3453_ = lean_box(0);
v_isShared_3454_ = v_isSharedCheck_3492_;
goto v_resetjp_3452_;
}
v_resetjp_3452_:
{
lean_object* v_fst_3455_; lean_object* v_snd_3456_; lean_object* v___x_3458_; uint8_t v_isShared_3459_; uint8_t v_isSharedCheck_3491_; 
v_fst_3455_ = lean_ctor_get(v_snd_3451_, 0);
v_snd_3456_ = lean_ctor_get(v_snd_3451_, 1);
v_isSharedCheck_3491_ = !lean_is_exclusive(v_snd_3451_);
if (v_isSharedCheck_3491_ == 0)
{
v___x_3458_ = v_snd_3451_;
v_isShared_3459_ = v_isSharedCheck_3491_;
goto v_resetjp_3457_;
}
else
{
lean_inc(v_snd_3456_);
lean_inc(v_fst_3455_);
lean_dec(v_snd_3451_);
v___x_3458_ = lean_box(0);
v_isShared_3459_ = v_isSharedCheck_3491_;
goto v_resetjp_3457_;
}
v_resetjp_3457_:
{
lean_object* v_a_3460_; lean_object* v_p_3461_; lean_object* v___x_3462_; lean_object* v_a_3464_; lean_object* v_b_3471_; lean_object* v___x_3472_; uint8_t v___x_3473_; 
v_a_3460_ = lean_array_uget(v_as_3446_, v_i_3448_);
v_p_3461_ = lean_ctor_get(v_a_3460_, 0);
v___x_3462_ = lean_box(0);
v_b_3471_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_3461_, v_x_3445_);
v___x_3472_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3473_ = lean_int_dec_eq(v_b_3471_, v___x_3472_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3475_; 
lean_inc(v_a_3460_);
if (v_isShared_3454_ == 0)
{
lean_ctor_set(v___x_3453_, 1, v_a_3460_);
lean_ctor_set(v___x_3453_, 0, v_b_3471_);
v___x_3475_ = v___x_3453_;
goto v_reusejp_3474_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v_b_3471_);
lean_ctor_set(v_reuseFailAlloc_3486_, 1, v_a_3460_);
v___x_3475_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3474_;
}
v_reusejp_3474_:
{
lean_object* v___x_3477_; uint8_t v_isShared_3478_; uint8_t v_isSharedCheck_3483_; 
v_isSharedCheck_3483_ = !lean_is_exclusive(v_a_3460_);
if (v_isSharedCheck_3483_ == 0)
{
lean_object* v_unused_3484_; lean_object* v_unused_3485_; 
v_unused_3484_ = lean_ctor_get(v_a_3460_, 1);
lean_dec(v_unused_3484_);
v_unused_3485_ = lean_ctor_get(v_a_3460_, 0);
lean_dec(v_unused_3485_);
v___x_3477_ = v_a_3460_;
v_isShared_3478_ = v_isSharedCheck_3483_;
goto v_resetjp_3476_;
}
else
{
lean_dec(v_a_3460_);
v___x_3477_ = lean_box(0);
v_isShared_3478_ = v_isSharedCheck_3483_;
goto v_resetjp_3476_;
}
v_resetjp_3476_:
{
lean_object* v_todo_3479_; lean_object* v___x_3481_; 
v_todo_3479_ = lean_array_push(v_snd_3456_, v___x_3475_);
if (v_isShared_3478_ == 0)
{
lean_ctor_set(v___x_3477_, 1, v_todo_3479_);
lean_ctor_set(v___x_3477_, 0, v_fst_3455_);
v___x_3481_ = v___x_3477_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_fst_3455_);
lean_ctor_set(v_reuseFailAlloc_3482_, 1, v_todo_3479_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
v_a_3464_ = v___x_3481_;
goto v___jp_3463_;
}
}
}
}
else
{
lean_object* v_cs_x27_3487_; lean_object* v___x_3489_; 
lean_dec(v_b_3471_);
v_cs_x27_3487_ = l_Lean_PersistentArray_push___redArg(v_fst_3455_, v_a_3460_);
if (v_isShared_3454_ == 0)
{
lean_ctor_set(v___x_3453_, 1, v_snd_3456_);
lean_ctor_set(v___x_3453_, 0, v_cs_x27_3487_);
v___x_3489_ = v___x_3453_;
goto v_reusejp_3488_;
}
else
{
lean_object* v_reuseFailAlloc_3490_; 
v_reuseFailAlloc_3490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3490_, 0, v_cs_x27_3487_);
lean_ctor_set(v_reuseFailAlloc_3490_, 1, v_snd_3456_);
v___x_3489_ = v_reuseFailAlloc_3490_;
goto v_reusejp_3488_;
}
v_reusejp_3488_:
{
v_a_3464_ = v___x_3489_;
goto v___jp_3463_;
}
}
v___jp_3463_:
{
lean_object* v___x_3466_; 
if (v_isShared_3459_ == 0)
{
lean_ctor_set(v___x_3458_, 1, v_a_3464_);
lean_ctor_set(v___x_3458_, 0, v___x_3462_);
v___x_3466_ = v___x_3458_;
goto v_reusejp_3465_;
}
else
{
lean_object* v_reuseFailAlloc_3470_; 
v_reuseFailAlloc_3470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3470_, 0, v___x_3462_);
lean_ctor_set(v_reuseFailAlloc_3470_, 1, v_a_3464_);
v___x_3466_ = v_reuseFailAlloc_3470_;
goto v_reusejp_3465_;
}
v_reusejp_3465_:
{
size_t v___x_3467_; size_t v___x_3468_; lean_object* v___x_3469_; 
v___x_3467_ = ((size_t)1ULL);
v___x_3468_ = lean_usize_add(v_i_3448_, v___x_3467_);
v___x_3469_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_3445_, v_as_3446_, v_sz_3447_, v___x_3468_, v___x_3466_);
return v___x_3469_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_3494_, lean_object* v_as_3495_, lean_object* v_sz_3496_, lean_object* v_i_3497_, lean_object* v_b_3498_){
_start:
{
size_t v_sz_boxed_3499_; size_t v_i_boxed_3500_; lean_object* v_res_3501_; 
v_sz_boxed_3499_ = lean_unbox_usize(v_sz_3496_);
lean_dec(v_sz_3496_);
v_i_boxed_3500_ = lean_unbox_usize(v_i_3497_);
lean_dec(v_i_3497_);
v_res_3501_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(v_x_3494_, v_as_3495_, v_sz_boxed_3499_, v_i_boxed_3500_, v_b_3498_);
lean_dec_ref(v_as_3495_);
lean_dec(v_x_3494_);
return v_res_3501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(lean_object* v_init_3502_, lean_object* v_x_3503_, lean_object* v_n_3504_, lean_object* v_b_3505_){
_start:
{
if (lean_obj_tag(v_n_3504_) == 0)
{
lean_object* v_cs_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; size_t v_sz_3509_; size_t v___x_3510_; lean_object* v___x_3511_; lean_object* v_fst_3512_; 
v_cs_3506_ = lean_ctor_get(v_n_3504_, 0);
v___x_3507_ = lean_box(0);
v___x_3508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3508_, 0, v___x_3507_);
lean_ctor_set(v___x_3508_, 1, v_b_3505_);
v_sz_3509_ = lean_array_size(v_cs_3506_);
v___x_3510_ = ((size_t)0ULL);
v___x_3511_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(v_init_3502_, v_x_3503_, v_cs_3506_, v_sz_3509_, v___x_3510_, v___x_3508_);
v_fst_3512_ = lean_ctor_get(v___x_3511_, 0);
if (lean_obj_tag(v_fst_3512_) == 0)
{
lean_object* v_snd_3513_; lean_object* v___x_3514_; 
v_snd_3513_ = lean_ctor_get(v___x_3511_, 1);
lean_inc(v_snd_3513_);
lean_dec_ref(v___x_3511_);
v___x_3514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3514_, 0, v_snd_3513_);
return v___x_3514_;
}
else
{
lean_object* v_val_3515_; 
lean_inc_ref(v_fst_3512_);
lean_dec_ref(v___x_3511_);
v_val_3515_ = lean_ctor_get(v_fst_3512_, 0);
lean_inc(v_val_3515_);
lean_dec_ref_known(v_fst_3512_, 1);
return v_val_3515_;
}
}
else
{
lean_object* v_vs_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; size_t v_sz_3519_; size_t v___x_3520_; lean_object* v___x_3521_; lean_object* v_fst_3522_; 
v_vs_3516_ = lean_ctor_get(v_n_3504_, 0);
v___x_3517_ = lean_box(0);
v___x_3518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
lean_ctor_set(v___x_3518_, 1, v_b_3505_);
v_sz_3519_ = lean_array_size(v_vs_3516_);
v___x_3520_ = ((size_t)0ULL);
v___x_3521_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(v_x_3503_, v_vs_3516_, v_sz_3519_, v___x_3520_, v___x_3518_);
v_fst_3522_ = lean_ctor_get(v___x_3521_, 0);
if (lean_obj_tag(v_fst_3522_) == 0)
{
lean_object* v_snd_3523_; lean_object* v___x_3524_; 
v_snd_3523_ = lean_ctor_get(v___x_3521_, 1);
lean_inc(v_snd_3523_);
lean_dec_ref(v___x_3521_);
v___x_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3524_, 0, v_snd_3523_);
return v___x_3524_;
}
else
{
lean_object* v_val_3525_; 
lean_inc_ref(v_fst_3522_);
lean_dec_ref(v___x_3521_);
v_val_3525_ = lean_ctor_get(v_fst_3522_, 0);
lean_inc(v_val_3525_);
lean_dec_ref_known(v_fst_3522_, 1);
return v_val_3525_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(lean_object* v_init_3526_, lean_object* v_x_3527_, lean_object* v_as_3528_, size_t v_sz_3529_, size_t v_i_3530_, lean_object* v_b_3531_){
_start:
{
uint8_t v___x_3532_; 
v___x_3532_ = lean_usize_dec_lt(v_i_3530_, v_sz_3529_);
if (v___x_3532_ == 0)
{
return v_b_3531_;
}
else
{
lean_object* v_snd_3533_; lean_object* v___x_3535_; uint8_t v_isShared_3536_; uint8_t v_isSharedCheck_3551_; 
v_snd_3533_ = lean_ctor_get(v_b_3531_, 1);
v_isSharedCheck_3551_ = !lean_is_exclusive(v_b_3531_);
if (v_isSharedCheck_3551_ == 0)
{
lean_object* v_unused_3552_; 
v_unused_3552_ = lean_ctor_get(v_b_3531_, 0);
lean_dec(v_unused_3552_);
v___x_3535_ = v_b_3531_;
v_isShared_3536_ = v_isSharedCheck_3551_;
goto v_resetjp_3534_;
}
else
{
lean_inc(v_snd_3533_);
lean_dec(v_b_3531_);
v___x_3535_ = lean_box(0);
v_isShared_3536_ = v_isSharedCheck_3551_;
goto v_resetjp_3534_;
}
v_resetjp_3534_:
{
lean_object* v_a_3537_; lean_object* v___x_3538_; 
v_a_3537_ = lean_array_uget_borrowed(v_as_3528_, v_i_3530_);
lean_inc(v_snd_3533_);
v___x_3538_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_3526_, v_x_3527_, v_a_3537_, v_snd_3533_);
if (lean_obj_tag(v___x_3538_) == 0)
{
lean_object* v___x_3539_; lean_object* v___x_3541_; 
v___x_3539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3538_);
if (v_isShared_3536_ == 0)
{
lean_ctor_set(v___x_3535_, 0, v___x_3539_);
v___x_3541_ = v___x_3535_;
goto v_reusejp_3540_;
}
else
{
lean_object* v_reuseFailAlloc_3542_; 
v_reuseFailAlloc_3542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3542_, 0, v___x_3539_);
lean_ctor_set(v_reuseFailAlloc_3542_, 1, v_snd_3533_);
v___x_3541_ = v_reuseFailAlloc_3542_;
goto v_reusejp_3540_;
}
v_reusejp_3540_:
{
return v___x_3541_;
}
}
else
{
lean_object* v_a_3543_; lean_object* v___x_3544_; lean_object* v___x_3546_; 
lean_dec(v_snd_3533_);
v_a_3543_ = lean_ctor_get(v___x_3538_, 0);
lean_inc(v_a_3543_);
lean_dec_ref_known(v___x_3538_, 1);
v___x_3544_ = lean_box(0);
if (v_isShared_3536_ == 0)
{
lean_ctor_set(v___x_3535_, 1, v_a_3543_);
lean_ctor_set(v___x_3535_, 0, v___x_3544_);
v___x_3546_ = v___x_3535_;
goto v_reusejp_3545_;
}
else
{
lean_object* v_reuseFailAlloc_3550_; 
v_reuseFailAlloc_3550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3550_, 0, v___x_3544_);
lean_ctor_set(v_reuseFailAlloc_3550_, 1, v_a_3543_);
v___x_3546_ = v_reuseFailAlloc_3550_;
goto v_reusejp_3545_;
}
v_reusejp_3545_:
{
size_t v___x_3547_; size_t v___x_3548_; 
v___x_3547_ = ((size_t)1ULL);
v___x_3548_ = lean_usize_add(v_i_3530_, v___x_3547_);
v_i_3530_ = v___x_3548_;
v_b_3531_ = v___x_3546_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_init_3553_, lean_object* v_x_3554_, lean_object* v_as_3555_, lean_object* v_sz_3556_, lean_object* v_i_3557_, lean_object* v_b_3558_){
_start:
{
size_t v_sz_boxed_3559_; size_t v_i_boxed_3560_; lean_object* v_res_3561_; 
v_sz_boxed_3559_ = lean_unbox_usize(v_sz_3556_);
lean_dec(v_sz_3556_);
v_i_boxed_3560_ = lean_unbox_usize(v_i_3557_);
lean_dec(v_i_3557_);
v_res_3561_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(v_init_3553_, v_x_3554_, v_as_3555_, v_sz_boxed_3559_, v_i_boxed_3560_, v_b_3558_);
lean_dec_ref(v_as_3555_);
lean_dec(v_x_3554_);
lean_dec_ref(v_init_3553_);
return v_res_3561_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1___boxed(lean_object* v_init_3562_, lean_object* v_x_3563_, lean_object* v_n_3564_, lean_object* v_b_3565_){
_start:
{
lean_object* v_res_3566_; 
v_res_3566_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_3562_, v_x_3563_, v_n_3564_, v_b_3565_);
lean_dec_ref(v_n_3564_);
lean_dec(v_x_3563_);
lean_dec_ref(v_init_3562_);
return v_res_3566_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(lean_object* v_x_3567_, lean_object* v_t_3568_, lean_object* v_init_3569_){
_start:
{
lean_object* v_root_3570_; lean_object* v_tail_3571_; lean_object* v___x_3572_; 
v_root_3570_ = lean_ctor_get(v_t_3568_, 0);
v_tail_3571_ = lean_ctor_get(v_t_3568_, 1);
lean_inc_ref(v_init_3569_);
v___x_3572_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_3569_, v_x_3567_, v_root_3570_, v_init_3569_);
lean_dec_ref(v_init_3569_);
if (lean_obj_tag(v___x_3572_) == 0)
{
lean_object* v_a_3573_; 
v_a_3573_ = lean_ctor_get(v___x_3572_, 0);
lean_inc(v_a_3573_);
lean_dec_ref_known(v___x_3572_, 1);
return v_a_3573_;
}
else
{
lean_object* v_a_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; size_t v_sz_3577_; size_t v___x_3578_; lean_object* v___x_3579_; lean_object* v_fst_3580_; 
v_a_3574_ = lean_ctor_get(v___x_3572_, 0);
lean_inc(v_a_3574_);
lean_dec_ref_known(v___x_3572_, 1);
v___x_3575_ = lean_box(0);
v___x_3576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3576_, 0, v___x_3575_);
lean_ctor_set(v___x_3576_, 1, v_a_3574_);
v_sz_3577_ = lean_array_size(v_tail_3571_);
v___x_3578_ = ((size_t)0ULL);
v___x_3579_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(v_x_3567_, v_tail_3571_, v_sz_3577_, v___x_3578_, v___x_3576_);
v_fst_3580_ = lean_ctor_get(v___x_3579_, 0);
if (lean_obj_tag(v_fst_3580_) == 0)
{
lean_object* v_snd_3581_; 
v_snd_3581_ = lean_ctor_get(v___x_3579_, 1);
lean_inc(v_snd_3581_);
lean_dec_ref(v___x_3579_);
return v_snd_3581_;
}
else
{
lean_object* v_val_3582_; 
lean_inc_ref(v_fst_3580_);
lean_dec_ref(v___x_3579_);
v_val_3582_ = lean_ctor_get(v_fst_3580_, 0);
lean_inc(v_val_3582_);
lean_dec_ref_known(v_fst_3580_, 1);
return v_val_3582_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0___boxed(lean_object* v_x_3583_, lean_object* v_t_3584_, lean_object* v_init_3585_){
_start:
{
lean_object* v_res_3586_; 
v_res_3586_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(v_x_3583_, v_t_3584_, v_init_3585_);
lean_dec_ref(v_t_3584_);
lean_dec(v_x_3583_);
return v_res_3586_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; 
v___x_3587_ = lean_unsigned_to_nat(32u);
v___x_3588_ = lean_mk_empty_array_with_capacity(v___x_3587_);
v___x_3589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3589_, 0, v___x_3588_);
return v___x_3589_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1(void){
_start:
{
size_t v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v_cs_x27_3595_; 
v___x_3590_ = ((size_t)5ULL);
v___x_3591_ = lean_unsigned_to_nat(0u);
v___x_3592_ = lean_unsigned_to_nat(32u);
v___x_3593_ = lean_mk_empty_array_with_capacity(v___x_3592_);
v___x_3594_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0);
v_cs_x27_3595_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_cs_x27_3595_, 0, v___x_3594_);
lean_ctor_set(v_cs_x27_3595_, 1, v___x_3593_);
lean_ctor_set(v_cs_x27_3595_, 2, v___x_3591_);
lean_ctor_set(v_cs_x27_3595_, 3, v___x_3591_);
lean_ctor_set_usize(v_cs_x27_3595_, 4, v___x_3590_);
return v_cs_x27_3595_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3(void){
_start:
{
lean_object* v_todo_3598_; lean_object* v_cs_x27_3599_; lean_object* v___x_3600_; 
v_todo_3598_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__2));
v_cs_x27_3599_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1);
v___x_3600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3600_, 0, v_cs_x27_3599_);
lean_ctor_set(v___x_3600_, 1, v_todo_3598_);
return v___x_3600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(lean_object* v_x_3601_, lean_object* v_cs_3602_){
_start:
{
lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v_fst_3605_; lean_object* v_snd_3606_; lean_object* v___x_3608_; uint8_t v_isShared_3609_; uint8_t v_isSharedCheck_3613_; 
v___x_3603_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3);
v___x_3604_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(v_x_3601_, v_cs_3602_, v___x_3603_);
v_fst_3605_ = lean_ctor_get(v___x_3604_, 0);
v_snd_3606_ = lean_ctor_get(v___x_3604_, 1);
v_isSharedCheck_3613_ = !lean_is_exclusive(v___x_3604_);
if (v_isSharedCheck_3613_ == 0)
{
v___x_3608_ = v___x_3604_;
v_isShared_3609_ = v_isSharedCheck_3613_;
goto v_resetjp_3607_;
}
else
{
lean_inc(v_snd_3606_);
lean_inc(v_fst_3605_);
lean_dec(v___x_3604_);
v___x_3608_ = lean_box(0);
v_isShared_3609_ = v_isSharedCheck_3613_;
goto v_resetjp_3607_;
}
v_resetjp_3607_:
{
lean_object* v___x_3611_; 
if (v_isShared_3609_ == 0)
{
v___x_3611_ = v___x_3608_;
goto v_reusejp_3610_;
}
else
{
lean_object* v_reuseFailAlloc_3612_; 
v_reuseFailAlloc_3612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3612_, 0, v_fst_3605_);
lean_ctor_set(v_reuseFailAlloc_3612_, 1, v_snd_3606_);
v___x_3611_ = v_reuseFailAlloc_3612_;
goto v_reusejp_3610_;
}
v_reusejp_3610_:
{
return v___x_3611_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___boxed(lean_object* v_x_3614_, lean_object* v_cs_3615_){
_start:
{
lean_object* v_res_3616_; 
v_res_3616_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3614_, v_cs_3615_);
lean_dec_ref(v_cs_3615_);
lean_dec(v_x_3614_);
return v_res_3616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs(lean_object* v_x_3617_, lean_object* v_cs_3618_){
_start:
{
lean_object* v___x_3619_; 
v___x_3619_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3617_, v_cs_3618_);
return v___x_3619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs___boxed(lean_object* v_x_3620_, lean_object* v_cs_3621_){
_start:
{
lean_object* v_res_3622_; 
v_res_3622_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs(v_x_3620_, v_cs_3621_);
lean_dec_ref(v_cs_3621_);
lean_dec(v_x_3620_);
return v_res_3622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0(lean_object* v_a_3623_, lean_object* v_y_3624_, lean_object* v_fst_3625_, lean_object* v_s_3626_){
_start:
{
lean_object* v_structs_3627_; lean_object* v_typeIdOf_3628_; lean_object* v_exprToStructId_3629_; lean_object* v_exprToStructIdEntries_3630_; lean_object* v_forbiddenNatModules_3631_; lean_object* v_natStructs_3632_; lean_object* v_natTypeIdOf_3633_; lean_object* v_exprToNatStructId_3634_; lean_object* v___x_3635_; uint8_t v___x_3636_; 
v_structs_3627_ = lean_ctor_get(v_s_3626_, 0);
v_typeIdOf_3628_ = lean_ctor_get(v_s_3626_, 1);
v_exprToStructId_3629_ = lean_ctor_get(v_s_3626_, 2);
v_exprToStructIdEntries_3630_ = lean_ctor_get(v_s_3626_, 3);
v_forbiddenNatModules_3631_ = lean_ctor_get(v_s_3626_, 4);
v_natStructs_3632_ = lean_ctor_get(v_s_3626_, 5);
v_natTypeIdOf_3633_ = lean_ctor_get(v_s_3626_, 6);
v_exprToNatStructId_3634_ = lean_ctor_get(v_s_3626_, 7);
v___x_3635_ = lean_array_get_size(v_structs_3627_);
v___x_3636_ = lean_nat_dec_lt(v_a_3623_, v___x_3635_);
if (v___x_3636_ == 0)
{
lean_dec_ref(v_fst_3625_);
return v_s_3626_;
}
else
{
lean_object* v___x_3638_; uint8_t v_isShared_3639_; uint8_t v_isSharedCheck_3698_; 
lean_inc_ref(v_exprToNatStructId_3634_);
lean_inc_ref(v_natTypeIdOf_3633_);
lean_inc_ref(v_natStructs_3632_);
lean_inc_ref(v_forbiddenNatModules_3631_);
lean_inc_ref(v_exprToStructIdEntries_3630_);
lean_inc_ref(v_exprToStructId_3629_);
lean_inc_ref(v_typeIdOf_3628_);
lean_inc_ref(v_structs_3627_);
v_isSharedCheck_3698_ = !lean_is_exclusive(v_s_3626_);
if (v_isSharedCheck_3698_ == 0)
{
lean_object* v_unused_3699_; lean_object* v_unused_3700_; lean_object* v_unused_3701_; lean_object* v_unused_3702_; lean_object* v_unused_3703_; lean_object* v_unused_3704_; lean_object* v_unused_3705_; lean_object* v_unused_3706_; 
v_unused_3699_ = lean_ctor_get(v_s_3626_, 7);
lean_dec(v_unused_3699_);
v_unused_3700_ = lean_ctor_get(v_s_3626_, 6);
lean_dec(v_unused_3700_);
v_unused_3701_ = lean_ctor_get(v_s_3626_, 5);
lean_dec(v_unused_3701_);
v_unused_3702_ = lean_ctor_get(v_s_3626_, 4);
lean_dec(v_unused_3702_);
v_unused_3703_ = lean_ctor_get(v_s_3626_, 3);
lean_dec(v_unused_3703_);
v_unused_3704_ = lean_ctor_get(v_s_3626_, 2);
lean_dec(v_unused_3704_);
v_unused_3705_ = lean_ctor_get(v_s_3626_, 1);
lean_dec(v_unused_3705_);
v_unused_3706_ = lean_ctor_get(v_s_3626_, 0);
lean_dec(v_unused_3706_);
v___x_3638_ = v_s_3626_;
v_isShared_3639_ = v_isSharedCheck_3698_;
goto v_resetjp_3637_;
}
else
{
lean_dec(v_s_3626_);
v___x_3638_ = lean_box(0);
v_isShared_3639_ = v_isSharedCheck_3698_;
goto v_resetjp_3637_;
}
v_resetjp_3637_:
{
lean_object* v_v_3640_; lean_object* v_id_3641_; lean_object* v_ringId_x3f_3642_; lean_object* v_type_3643_; lean_object* v_u_3644_; lean_object* v_intModuleInst_3645_; lean_object* v_leInst_x3f_3646_; lean_object* v_ltInst_x3f_3647_; lean_object* v_lawfulOrderLTInst_x3f_3648_; lean_object* v_isPreorderInst_x3f_3649_; lean_object* v_orderedAddInst_x3f_3650_; lean_object* v_isLinearInst_x3f_3651_; lean_object* v_noNatDivInst_x3f_3652_; lean_object* v_ringInst_x3f_3653_; lean_object* v_commRingInst_x3f_3654_; lean_object* v_orderedRingInst_x3f_3655_; lean_object* v_fieldInst_x3f_3656_; lean_object* v_charInst_x3f_3657_; lean_object* v_zero_3658_; lean_object* v_ofNatZero_3659_; lean_object* v_one_x3f_3660_; lean_object* v_leFn_x3f_3661_; lean_object* v_ltFn_x3f_3662_; lean_object* v_addFn_3663_; lean_object* v_zsmulFn_3664_; lean_object* v_nsmulFn_3665_; lean_object* v_zsmulFn_x3f_3666_; lean_object* v_nsmulFn_x3f_3667_; lean_object* v_homomulFn_x3f_3668_; lean_object* v_subFn_3669_; lean_object* v_negFn_3670_; lean_object* v_vars_3671_; lean_object* v_varMap_3672_; lean_object* v_lowers_3673_; lean_object* v_uppers_3674_; lean_object* v_diseqs_3675_; lean_object* v_assignment_3676_; uint8_t v_caseSplits_3677_; lean_object* v_conflict_x3f_3678_; lean_object* v_diseqSplits_3679_; lean_object* v_elimEqs_3680_; lean_object* v_elimStack_3681_; lean_object* v_occurs_3682_; lean_object* v_ignored_3683_; lean_object* v___x_3685_; uint8_t v_isShared_3686_; uint8_t v_isSharedCheck_3697_; 
v_v_3640_ = lean_array_fget(v_structs_3627_, v_a_3623_);
v_id_3641_ = lean_ctor_get(v_v_3640_, 0);
v_ringId_x3f_3642_ = lean_ctor_get(v_v_3640_, 1);
v_type_3643_ = lean_ctor_get(v_v_3640_, 2);
v_u_3644_ = lean_ctor_get(v_v_3640_, 3);
v_intModuleInst_3645_ = lean_ctor_get(v_v_3640_, 4);
v_leInst_x3f_3646_ = lean_ctor_get(v_v_3640_, 5);
v_ltInst_x3f_3647_ = lean_ctor_get(v_v_3640_, 6);
v_lawfulOrderLTInst_x3f_3648_ = lean_ctor_get(v_v_3640_, 7);
v_isPreorderInst_x3f_3649_ = lean_ctor_get(v_v_3640_, 8);
v_orderedAddInst_x3f_3650_ = lean_ctor_get(v_v_3640_, 9);
v_isLinearInst_x3f_3651_ = lean_ctor_get(v_v_3640_, 10);
v_noNatDivInst_x3f_3652_ = lean_ctor_get(v_v_3640_, 11);
v_ringInst_x3f_3653_ = lean_ctor_get(v_v_3640_, 12);
v_commRingInst_x3f_3654_ = lean_ctor_get(v_v_3640_, 13);
v_orderedRingInst_x3f_3655_ = lean_ctor_get(v_v_3640_, 14);
v_fieldInst_x3f_3656_ = lean_ctor_get(v_v_3640_, 15);
v_charInst_x3f_3657_ = lean_ctor_get(v_v_3640_, 16);
v_zero_3658_ = lean_ctor_get(v_v_3640_, 17);
v_ofNatZero_3659_ = lean_ctor_get(v_v_3640_, 18);
v_one_x3f_3660_ = lean_ctor_get(v_v_3640_, 19);
v_leFn_x3f_3661_ = lean_ctor_get(v_v_3640_, 20);
v_ltFn_x3f_3662_ = lean_ctor_get(v_v_3640_, 21);
v_addFn_3663_ = lean_ctor_get(v_v_3640_, 22);
v_zsmulFn_3664_ = lean_ctor_get(v_v_3640_, 23);
v_nsmulFn_3665_ = lean_ctor_get(v_v_3640_, 24);
v_zsmulFn_x3f_3666_ = lean_ctor_get(v_v_3640_, 25);
v_nsmulFn_x3f_3667_ = lean_ctor_get(v_v_3640_, 26);
v_homomulFn_x3f_3668_ = lean_ctor_get(v_v_3640_, 27);
v_subFn_3669_ = lean_ctor_get(v_v_3640_, 28);
v_negFn_3670_ = lean_ctor_get(v_v_3640_, 29);
v_vars_3671_ = lean_ctor_get(v_v_3640_, 30);
v_varMap_3672_ = lean_ctor_get(v_v_3640_, 31);
v_lowers_3673_ = lean_ctor_get(v_v_3640_, 32);
v_uppers_3674_ = lean_ctor_get(v_v_3640_, 33);
v_diseqs_3675_ = lean_ctor_get(v_v_3640_, 34);
v_assignment_3676_ = lean_ctor_get(v_v_3640_, 35);
v_caseSplits_3677_ = lean_ctor_get_uint8(v_v_3640_, sizeof(void*)*42);
v_conflict_x3f_3678_ = lean_ctor_get(v_v_3640_, 36);
v_diseqSplits_3679_ = lean_ctor_get(v_v_3640_, 37);
v_elimEqs_3680_ = lean_ctor_get(v_v_3640_, 38);
v_elimStack_3681_ = lean_ctor_get(v_v_3640_, 39);
v_occurs_3682_ = lean_ctor_get(v_v_3640_, 40);
v_ignored_3683_ = lean_ctor_get(v_v_3640_, 41);
v_isSharedCheck_3697_ = !lean_is_exclusive(v_v_3640_);
if (v_isSharedCheck_3697_ == 0)
{
v___x_3685_ = v_v_3640_;
v_isShared_3686_ = v_isSharedCheck_3697_;
goto v_resetjp_3684_;
}
else
{
lean_inc(v_ignored_3683_);
lean_inc(v_occurs_3682_);
lean_inc(v_elimStack_3681_);
lean_inc(v_elimEqs_3680_);
lean_inc(v_diseqSplits_3679_);
lean_inc(v_conflict_x3f_3678_);
lean_inc(v_assignment_3676_);
lean_inc(v_diseqs_3675_);
lean_inc(v_uppers_3674_);
lean_inc(v_lowers_3673_);
lean_inc(v_varMap_3672_);
lean_inc(v_vars_3671_);
lean_inc(v_negFn_3670_);
lean_inc(v_subFn_3669_);
lean_inc(v_homomulFn_x3f_3668_);
lean_inc(v_nsmulFn_x3f_3667_);
lean_inc(v_zsmulFn_x3f_3666_);
lean_inc(v_nsmulFn_3665_);
lean_inc(v_zsmulFn_3664_);
lean_inc(v_addFn_3663_);
lean_inc(v_ltFn_x3f_3662_);
lean_inc(v_leFn_x3f_3661_);
lean_inc(v_one_x3f_3660_);
lean_inc(v_ofNatZero_3659_);
lean_inc(v_zero_3658_);
lean_inc(v_charInst_x3f_3657_);
lean_inc(v_fieldInst_x3f_3656_);
lean_inc(v_orderedRingInst_x3f_3655_);
lean_inc(v_commRingInst_x3f_3654_);
lean_inc(v_ringInst_x3f_3653_);
lean_inc(v_noNatDivInst_x3f_3652_);
lean_inc(v_isLinearInst_x3f_3651_);
lean_inc(v_orderedAddInst_x3f_3650_);
lean_inc(v_isPreorderInst_x3f_3649_);
lean_inc(v_lawfulOrderLTInst_x3f_3648_);
lean_inc(v_ltInst_x3f_3647_);
lean_inc(v_leInst_x3f_3646_);
lean_inc(v_intModuleInst_3645_);
lean_inc(v_u_3644_);
lean_inc(v_type_3643_);
lean_inc(v_ringId_x3f_3642_);
lean_inc(v_id_3641_);
lean_dec(v_v_3640_);
v___x_3685_ = lean_box(0);
v_isShared_3686_ = v_isSharedCheck_3697_;
goto v_resetjp_3684_;
}
v_resetjp_3684_:
{
lean_object* v___x_3687_; lean_object* v_xs_x27_3688_; lean_object* v___x_3689_; lean_object* v___x_3691_; 
v___x_3687_ = lean_box(0);
v_xs_x27_3688_ = lean_array_fset(v_structs_3627_, v_a_3623_, v___x_3687_);
v___x_3689_ = l_Lean_PersistentArray_set___redArg(v_diseqs_3675_, v_y_3624_, v_fst_3625_);
if (v_isShared_3686_ == 0)
{
lean_ctor_set(v___x_3685_, 34, v___x_3689_);
v___x_3691_ = v___x_3685_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3696_; 
v_reuseFailAlloc_3696_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3696_, 0, v_id_3641_);
lean_ctor_set(v_reuseFailAlloc_3696_, 1, v_ringId_x3f_3642_);
lean_ctor_set(v_reuseFailAlloc_3696_, 2, v_type_3643_);
lean_ctor_set(v_reuseFailAlloc_3696_, 3, v_u_3644_);
lean_ctor_set(v_reuseFailAlloc_3696_, 4, v_intModuleInst_3645_);
lean_ctor_set(v_reuseFailAlloc_3696_, 5, v_leInst_x3f_3646_);
lean_ctor_set(v_reuseFailAlloc_3696_, 6, v_ltInst_x3f_3647_);
lean_ctor_set(v_reuseFailAlloc_3696_, 7, v_lawfulOrderLTInst_x3f_3648_);
lean_ctor_set(v_reuseFailAlloc_3696_, 8, v_isPreorderInst_x3f_3649_);
lean_ctor_set(v_reuseFailAlloc_3696_, 9, v_orderedAddInst_x3f_3650_);
lean_ctor_set(v_reuseFailAlloc_3696_, 10, v_isLinearInst_x3f_3651_);
lean_ctor_set(v_reuseFailAlloc_3696_, 11, v_noNatDivInst_x3f_3652_);
lean_ctor_set(v_reuseFailAlloc_3696_, 12, v_ringInst_x3f_3653_);
lean_ctor_set(v_reuseFailAlloc_3696_, 13, v_commRingInst_x3f_3654_);
lean_ctor_set(v_reuseFailAlloc_3696_, 14, v_orderedRingInst_x3f_3655_);
lean_ctor_set(v_reuseFailAlloc_3696_, 15, v_fieldInst_x3f_3656_);
lean_ctor_set(v_reuseFailAlloc_3696_, 16, v_charInst_x3f_3657_);
lean_ctor_set(v_reuseFailAlloc_3696_, 17, v_zero_3658_);
lean_ctor_set(v_reuseFailAlloc_3696_, 18, v_ofNatZero_3659_);
lean_ctor_set(v_reuseFailAlloc_3696_, 19, v_one_x3f_3660_);
lean_ctor_set(v_reuseFailAlloc_3696_, 20, v_leFn_x3f_3661_);
lean_ctor_set(v_reuseFailAlloc_3696_, 21, v_ltFn_x3f_3662_);
lean_ctor_set(v_reuseFailAlloc_3696_, 22, v_addFn_3663_);
lean_ctor_set(v_reuseFailAlloc_3696_, 23, v_zsmulFn_3664_);
lean_ctor_set(v_reuseFailAlloc_3696_, 24, v_nsmulFn_3665_);
lean_ctor_set(v_reuseFailAlloc_3696_, 25, v_zsmulFn_x3f_3666_);
lean_ctor_set(v_reuseFailAlloc_3696_, 26, v_nsmulFn_x3f_3667_);
lean_ctor_set(v_reuseFailAlloc_3696_, 27, v_homomulFn_x3f_3668_);
lean_ctor_set(v_reuseFailAlloc_3696_, 28, v_subFn_3669_);
lean_ctor_set(v_reuseFailAlloc_3696_, 29, v_negFn_3670_);
lean_ctor_set(v_reuseFailAlloc_3696_, 30, v_vars_3671_);
lean_ctor_set(v_reuseFailAlloc_3696_, 31, v_varMap_3672_);
lean_ctor_set(v_reuseFailAlloc_3696_, 32, v_lowers_3673_);
lean_ctor_set(v_reuseFailAlloc_3696_, 33, v_uppers_3674_);
lean_ctor_set(v_reuseFailAlloc_3696_, 34, v___x_3689_);
lean_ctor_set(v_reuseFailAlloc_3696_, 35, v_assignment_3676_);
lean_ctor_set(v_reuseFailAlloc_3696_, 36, v_conflict_x3f_3678_);
lean_ctor_set(v_reuseFailAlloc_3696_, 37, v_diseqSplits_3679_);
lean_ctor_set(v_reuseFailAlloc_3696_, 38, v_elimEqs_3680_);
lean_ctor_set(v_reuseFailAlloc_3696_, 39, v_elimStack_3681_);
lean_ctor_set(v_reuseFailAlloc_3696_, 40, v_occurs_3682_);
lean_ctor_set(v_reuseFailAlloc_3696_, 41, v_ignored_3683_);
lean_ctor_set_uint8(v_reuseFailAlloc_3696_, sizeof(void*)*42, v_caseSplits_3677_);
v___x_3691_ = v_reuseFailAlloc_3696_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
lean_object* v___x_3692_; lean_object* v___x_3694_; 
v___x_3692_ = lean_array_fset(v_xs_x27_3688_, v_a_3623_, v___x_3691_);
if (v_isShared_3639_ == 0)
{
lean_ctor_set(v___x_3638_, 0, v___x_3692_);
v___x_3694_ = v___x_3638_;
goto v_reusejp_3693_;
}
else
{
lean_object* v_reuseFailAlloc_3695_; 
v_reuseFailAlloc_3695_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3695_, 0, v___x_3692_);
lean_ctor_set(v_reuseFailAlloc_3695_, 1, v_typeIdOf_3628_);
lean_ctor_set(v_reuseFailAlloc_3695_, 2, v_exprToStructId_3629_);
lean_ctor_set(v_reuseFailAlloc_3695_, 3, v_exprToStructIdEntries_3630_);
lean_ctor_set(v_reuseFailAlloc_3695_, 4, v_forbiddenNatModules_3631_);
lean_ctor_set(v_reuseFailAlloc_3695_, 5, v_natStructs_3632_);
lean_ctor_set(v_reuseFailAlloc_3695_, 6, v_natTypeIdOf_3633_);
lean_ctor_set(v_reuseFailAlloc_3695_, 7, v_exprToNatStructId_3634_);
v___x_3694_ = v_reuseFailAlloc_3695_;
goto v_reusejp_3693_;
}
v_reusejp_3693_:
{
return v___x_3694_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0___boxed(lean_object* v_a_3707_, lean_object* v_y_3708_, lean_object* v_fst_3709_, lean_object* v_s_3710_){
_start:
{
lean_object* v_res_3711_; 
v_res_3711_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0(v_a_3707_, v_y_3708_, v_fst_3709_, v_s_3710_);
lean_dec(v_y_3708_);
lean_dec(v_a_3707_);
return v_res_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(lean_object* v_a_3712_, lean_object* v_x_3713_, lean_object* v_c_3714_, lean_object* v_as_3715_, size_t v_sz_3716_, size_t v_i_3717_, lean_object* v_b_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_){
_start:
{
lean_object* v_a_3732_; uint8_t v___x_3736_; 
v___x_3736_ = lean_usize_dec_lt(v_i_3717_, v_sz_3716_);
if (v___x_3736_ == 0)
{
lean_object* v___x_3737_; 
lean_dec_ref(v_c_3714_);
v___x_3737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3737_, 0, v_b_3718_);
return v___x_3737_;
}
else
{
lean_object* v_a_3738_; lean_object* v_fst_3739_; lean_object* v_snd_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; 
lean_dec_ref(v_b_3718_);
v_a_3738_ = lean_array_uget_borrowed(v_as_3715_, v_i_3717_);
v_fst_3739_ = lean_ctor_get(v_a_3738_, 0);
v_snd_3740_ = lean_ctor_get(v_a_3738_, 1);
v___x_3741_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
lean_inc(v_snd_3740_);
lean_inc(v_fst_3739_);
lean_inc_ref(v_c_3714_);
v___x_3742_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v_a_3712_, v_x_3713_, v_c_3714_, v_fst_3739_, v_snd_3740_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_);
if (lean_obj_tag(v___x_3742_) == 0)
{
lean_object* v_a_3743_; 
v_a_3743_ = lean_ctor_get(v___x_3742_, 0);
lean_inc(v_a_3743_);
lean_dec_ref_known(v___x_3742_, 1);
if (lean_obj_tag(v_a_3743_) == 0)
{
lean_object* v___x_3744_; 
v___x_3744_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_snd_3740_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_);
if (lean_obj_tag(v___x_3744_) == 0)
{
lean_dec_ref_known(v___x_3744_, 1);
v_a_3732_ = v___x_3741_;
goto v___jp_3731_;
}
else
{
lean_object* v_a_3745_; lean_object* v___x_3747_; uint8_t v_isShared_3748_; uint8_t v_isSharedCheck_3752_; 
lean_dec_ref(v_c_3714_);
v_a_3745_ = lean_ctor_get(v___x_3744_, 0);
v_isSharedCheck_3752_ = !lean_is_exclusive(v___x_3744_);
if (v_isSharedCheck_3752_ == 0)
{
v___x_3747_ = v___x_3744_;
v_isShared_3748_ = v_isSharedCheck_3752_;
goto v_resetjp_3746_;
}
else
{
lean_inc(v_a_3745_);
lean_dec(v___x_3744_);
v___x_3747_ = lean_box(0);
v_isShared_3748_ = v_isSharedCheck_3752_;
goto v_resetjp_3746_;
}
v_resetjp_3746_:
{
lean_object* v___x_3750_; 
if (v_isShared_3748_ == 0)
{
v___x_3750_ = v___x_3747_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v_a_3745_);
v___x_3750_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
return v___x_3750_;
}
}
}
}
else
{
lean_object* v_val_3753_; lean_object* v___x_3754_; 
v_val_3753_ = lean_ctor_get(v_a_3743_, 0);
lean_inc(v_val_3753_);
lean_dec_ref_known(v_a_3743_, 1);
v___x_3754_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v_val_3753_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_);
if (lean_obj_tag(v___x_3754_) == 0)
{
lean_object* v___x_3755_; 
lean_dec_ref_known(v___x_3754_, 1);
v___x_3755_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_);
if (lean_obj_tag(v___x_3755_) == 0)
{
lean_object* v_a_3756_; lean_object* v___x_3758_; uint8_t v_isShared_3759_; uint8_t v_isSharedCheck_3765_; 
v_a_3756_ = lean_ctor_get(v___x_3755_, 0);
v_isSharedCheck_3765_ = !lean_is_exclusive(v___x_3755_);
if (v_isSharedCheck_3765_ == 0)
{
v___x_3758_ = v___x_3755_;
v_isShared_3759_ = v_isSharedCheck_3765_;
goto v_resetjp_3757_;
}
else
{
lean_inc(v_a_3756_);
lean_dec(v___x_3755_);
v___x_3758_ = lean_box(0);
v_isShared_3759_ = v_isSharedCheck_3765_;
goto v_resetjp_3757_;
}
v_resetjp_3757_:
{
uint8_t v___x_3760_; 
v___x_3760_ = lean_unbox(v_a_3756_);
lean_dec(v_a_3756_);
if (v___x_3760_ == 0)
{
lean_del_object(v___x_3758_);
v_a_3732_ = v___x_3741_;
goto v___jp_3731_;
}
else
{
lean_object* v___x_3761_; lean_object* v___x_3763_; 
lean_dec_ref(v_c_3714_);
v___x_3761_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2));
if (v_isShared_3759_ == 0)
{
lean_ctor_set(v___x_3758_, 0, v___x_3761_);
v___x_3763_ = v___x_3758_;
goto v_reusejp_3762_;
}
else
{
lean_object* v_reuseFailAlloc_3764_; 
v_reuseFailAlloc_3764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3764_, 0, v___x_3761_);
v___x_3763_ = v_reuseFailAlloc_3764_;
goto v_reusejp_3762_;
}
v_reusejp_3762_:
{
return v___x_3763_;
}
}
}
}
else
{
lean_object* v_a_3766_; lean_object* v___x_3768_; uint8_t v_isShared_3769_; uint8_t v_isSharedCheck_3773_; 
lean_dec_ref(v_c_3714_);
v_a_3766_ = lean_ctor_get(v___x_3755_, 0);
v_isSharedCheck_3773_ = !lean_is_exclusive(v___x_3755_);
if (v_isSharedCheck_3773_ == 0)
{
v___x_3768_ = v___x_3755_;
v_isShared_3769_ = v_isSharedCheck_3773_;
goto v_resetjp_3767_;
}
else
{
lean_inc(v_a_3766_);
lean_dec(v___x_3755_);
v___x_3768_ = lean_box(0);
v_isShared_3769_ = v_isSharedCheck_3773_;
goto v_resetjp_3767_;
}
v_resetjp_3767_:
{
lean_object* v___x_3771_; 
if (v_isShared_3769_ == 0)
{
v___x_3771_ = v___x_3768_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v_a_3766_);
v___x_3771_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
return v___x_3771_;
}
}
}
}
else
{
lean_object* v_a_3774_; lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3781_; 
lean_dec_ref(v_c_3714_);
v_a_3774_ = lean_ctor_get(v___x_3754_, 0);
v_isSharedCheck_3781_ = !lean_is_exclusive(v___x_3754_);
if (v_isSharedCheck_3781_ == 0)
{
v___x_3776_ = v___x_3754_;
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
else
{
lean_inc(v_a_3774_);
lean_dec(v___x_3754_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v___x_3779_; 
if (v_isShared_3777_ == 0)
{
v___x_3779_ = v___x_3776_;
goto v_reusejp_3778_;
}
else
{
lean_object* v_reuseFailAlloc_3780_; 
v_reuseFailAlloc_3780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3780_, 0, v_a_3774_);
v___x_3779_ = v_reuseFailAlloc_3780_;
goto v_reusejp_3778_;
}
v_reusejp_3778_:
{
return v___x_3779_;
}
}
}
}
}
else
{
lean_object* v_a_3782_; lean_object* v___x_3784_; uint8_t v_isShared_3785_; uint8_t v_isSharedCheck_3789_; 
lean_dec_ref(v_c_3714_);
v_a_3782_ = lean_ctor_get(v___x_3742_, 0);
v_isSharedCheck_3789_ = !lean_is_exclusive(v___x_3742_);
if (v_isSharedCheck_3789_ == 0)
{
v___x_3784_ = v___x_3742_;
v_isShared_3785_ = v_isSharedCheck_3789_;
goto v_resetjp_3783_;
}
else
{
lean_inc(v_a_3782_);
lean_dec(v___x_3742_);
v___x_3784_ = lean_box(0);
v_isShared_3785_ = v_isSharedCheck_3789_;
goto v_resetjp_3783_;
}
v_resetjp_3783_:
{
lean_object* v___x_3787_; 
if (v_isShared_3785_ == 0)
{
v___x_3787_ = v___x_3784_;
goto v_reusejp_3786_;
}
else
{
lean_object* v_reuseFailAlloc_3788_; 
v_reuseFailAlloc_3788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3788_, 0, v_a_3782_);
v___x_3787_ = v_reuseFailAlloc_3788_;
goto v_reusejp_3786_;
}
v_reusejp_3786_:
{
return v___x_3787_;
}
}
}
}
v___jp_3731_:
{
size_t v___x_3733_; size_t v___x_3734_; 
v___x_3733_ = ((size_t)1ULL);
v___x_3734_ = lean_usize_add(v_i_3717_, v___x_3733_);
lean_inc_ref(v_a_3732_);
v_i_3717_ = v___x_3734_;
v_b_3718_ = v_a_3732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0___boxed(lean_object** _args){
lean_object* v_a_3790_ = _args[0];
lean_object* v_x_3791_ = _args[1];
lean_object* v_c_3792_ = _args[2];
lean_object* v_as_3793_ = _args[3];
lean_object* v_sz_3794_ = _args[4];
lean_object* v_i_3795_ = _args[5];
lean_object* v_b_3796_ = _args[6];
lean_object* v___y_3797_ = _args[7];
lean_object* v___y_3798_ = _args[8];
lean_object* v___y_3799_ = _args[9];
lean_object* v___y_3800_ = _args[10];
lean_object* v___y_3801_ = _args[11];
lean_object* v___y_3802_ = _args[12];
lean_object* v___y_3803_ = _args[13];
lean_object* v___y_3804_ = _args[14];
lean_object* v___y_3805_ = _args[15];
lean_object* v___y_3806_ = _args[16];
lean_object* v___y_3807_ = _args[17];
lean_object* v___y_3808_ = _args[18];
_start:
{
size_t v_sz_boxed_3809_; size_t v_i_boxed_3810_; lean_object* v_res_3811_; 
v_sz_boxed_3809_ = lean_unbox_usize(v_sz_3794_);
lean_dec(v_sz_3794_);
v_i_boxed_3810_ = lean_unbox_usize(v_i_3795_);
lean_dec(v_i_3795_);
v_res_3811_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(v_a_3790_, v_x_3791_, v_c_3792_, v_as_3793_, v_sz_boxed_3809_, v_i_boxed_3810_, v_b_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_, v___y_3807_);
lean_dec(v___y_3807_);
lean_dec_ref(v___y_3806_);
lean_dec(v___y_3805_);
lean_dec_ref(v___y_3804_);
lean_dec(v___y_3803_);
lean_dec_ref(v___y_3802_);
lean_dec(v___y_3801_);
lean_dec_ref(v___y_3800_);
lean_dec(v___y_3799_);
lean_dec(v___y_3798_);
lean_dec(v___y_3797_);
lean_dec_ref(v_as_3793_);
lean_dec(v_x_3791_);
lean_dec(v_a_3790_);
return v_res_3811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(lean_object* v_a_3812_, lean_object* v_x_3813_, lean_object* v_c_3814_, lean_object* v_y_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_, lean_object* v_a_3819_, lean_object* v_a_3820_, lean_object* v_a_3821_, lean_object* v_a_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_){
_start:
{
lean_object* v___x_3828_; lean_object* v___x_3829_; 
v___x_3828_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
v___x_3829_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_, v_a_3826_);
if (lean_obj_tag(v___x_3829_) == 0)
{
lean_object* v_a_3830_; lean_object* v___x_3832_; uint8_t v_isShared_3833_; uint8_t v_isSharedCheck_3888_; 
v_a_3830_ = lean_ctor_get(v___x_3829_, 0);
v_isSharedCheck_3888_ = !lean_is_exclusive(v___x_3829_);
if (v_isSharedCheck_3888_ == 0)
{
v___x_3832_ = v___x_3829_;
v_isShared_3833_ = v_isSharedCheck_3888_;
goto v_resetjp_3831_;
}
else
{
lean_inc(v_a_3830_);
lean_dec(v___x_3829_);
v___x_3832_ = lean_box(0);
v_isShared_3833_ = v_isSharedCheck_3888_;
goto v_resetjp_3831_;
}
v_resetjp_3831_:
{
uint8_t v___x_3834_; 
v___x_3834_ = lean_unbox(v_a_3830_);
lean_dec(v_a_3830_);
if (v___x_3834_ == 0)
{
lean_object* v___x_3835_; 
lean_del_object(v___x_3832_);
v___x_3835_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_, v_a_3826_);
if (lean_obj_tag(v___x_3835_) == 0)
{
lean_object* v_a_3836_; lean_object* v___y_3838_; lean_object* v_diseqs_3871_; lean_object* v_size_3872_; uint8_t v___x_3873_; 
v_a_3836_ = lean_ctor_get(v___x_3835_, 0);
lean_inc(v_a_3836_);
lean_dec_ref_known(v___x_3835_, 1);
v_diseqs_3871_ = lean_ctor_get(v_a_3836_, 34);
lean_inc_ref(v_diseqs_3871_);
lean_dec(v_a_3836_);
v_size_3872_ = lean_ctor_get(v_diseqs_3871_, 2);
v___x_3873_ = lean_nat_dec_lt(v_y_3815_, v_size_3872_);
if (v___x_3873_ == 0)
{
lean_object* v___x_3874_; 
lean_dec_ref(v_diseqs_3871_);
v___x_3874_ = l_outOfBounds___redArg(v___x_3828_);
v___y_3838_ = v___x_3874_;
goto v___jp_3837_;
}
else
{
lean_object* v___x_3875_; 
v___x_3875_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3828_, v_diseqs_3871_, v_y_3815_);
lean_dec_ref(v_diseqs_3871_);
v___y_3838_ = v___x_3875_;
goto v___jp_3837_;
}
v___jp_3837_:
{
lean_object* v___x_3839_; lean_object* v_fst_3840_; lean_object* v_snd_3841_; lean_object* v___f_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; 
v___x_3839_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3813_, v___y_3838_);
lean_dec_ref(v___y_3838_);
v_fst_3840_ = lean_ctor_get(v___x_3839_, 0);
lean_inc(v_fst_3840_);
v_snd_3841_ = lean_ctor_get(v___x_3839_, 1);
lean_inc(v_snd_3841_);
lean_dec_ref(v___x_3839_);
lean_inc(v_a_3816_);
v___f_3842_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3842_, 0, v_a_3816_);
lean_closure_set(v___f_3842_, 1, v_y_3815_);
lean_closure_set(v___f_3842_, 2, v_fst_3840_);
v___x_3843_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_3844_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3843_, v___f_3842_, v_a_3817_);
if (lean_obj_tag(v___x_3844_) == 0)
{
lean_object* v___x_3845_; lean_object* v___x_3846_; size_t v_sz_3847_; size_t v___x_3848_; lean_object* v___x_3849_; 
lean_dec_ref_known(v___x_3844_, 1);
v___x_3845_ = lean_box(0);
v___x_3846_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
v_sz_3847_ = lean_array_size(v_snd_3841_);
v___x_3848_ = ((size_t)0ULL);
v___x_3849_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(v_a_3812_, v_x_3813_, v_c_3814_, v_snd_3841_, v_sz_3847_, v___x_3848_, v___x_3846_, v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_, v_a_3826_);
lean_dec(v_snd_3841_);
if (lean_obj_tag(v___x_3849_) == 0)
{
lean_object* v_a_3850_; lean_object* v___x_3852_; uint8_t v_isShared_3853_; uint8_t v_isSharedCheck_3862_; 
v_a_3850_ = lean_ctor_get(v___x_3849_, 0);
v_isSharedCheck_3862_ = !lean_is_exclusive(v___x_3849_);
if (v_isSharedCheck_3862_ == 0)
{
v___x_3852_ = v___x_3849_;
v_isShared_3853_ = v_isSharedCheck_3862_;
goto v_resetjp_3851_;
}
else
{
lean_inc(v_a_3850_);
lean_dec(v___x_3849_);
v___x_3852_ = lean_box(0);
v_isShared_3853_ = v_isSharedCheck_3862_;
goto v_resetjp_3851_;
}
v_resetjp_3851_:
{
lean_object* v_fst_3854_; 
v_fst_3854_ = lean_ctor_get(v_a_3850_, 0);
lean_inc(v_fst_3854_);
lean_dec(v_a_3850_);
if (lean_obj_tag(v_fst_3854_) == 0)
{
lean_object* v___x_3856_; 
if (v_isShared_3853_ == 0)
{
lean_ctor_set(v___x_3852_, 0, v___x_3845_);
v___x_3856_ = v___x_3852_;
goto v_reusejp_3855_;
}
else
{
lean_object* v_reuseFailAlloc_3857_; 
v_reuseFailAlloc_3857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3857_, 0, v___x_3845_);
v___x_3856_ = v_reuseFailAlloc_3857_;
goto v_reusejp_3855_;
}
v_reusejp_3855_:
{
return v___x_3856_;
}
}
else
{
lean_object* v_val_3858_; lean_object* v___x_3860_; 
v_val_3858_ = lean_ctor_get(v_fst_3854_, 0);
lean_inc(v_val_3858_);
lean_dec_ref_known(v_fst_3854_, 1);
if (v_isShared_3853_ == 0)
{
lean_ctor_set(v___x_3852_, 0, v_val_3858_);
v___x_3860_ = v___x_3852_;
goto v_reusejp_3859_;
}
else
{
lean_object* v_reuseFailAlloc_3861_; 
v_reuseFailAlloc_3861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3861_, 0, v_val_3858_);
v___x_3860_ = v_reuseFailAlloc_3861_;
goto v_reusejp_3859_;
}
v_reusejp_3859_:
{
return v___x_3860_;
}
}
}
}
else
{
lean_object* v_a_3863_; lean_object* v___x_3865_; uint8_t v_isShared_3866_; uint8_t v_isSharedCheck_3870_; 
v_a_3863_ = lean_ctor_get(v___x_3849_, 0);
v_isSharedCheck_3870_ = !lean_is_exclusive(v___x_3849_);
if (v_isSharedCheck_3870_ == 0)
{
v___x_3865_ = v___x_3849_;
v_isShared_3866_ = v_isSharedCheck_3870_;
goto v_resetjp_3864_;
}
else
{
lean_inc(v_a_3863_);
lean_dec(v___x_3849_);
v___x_3865_ = lean_box(0);
v_isShared_3866_ = v_isSharedCheck_3870_;
goto v_resetjp_3864_;
}
v_resetjp_3864_:
{
lean_object* v___x_3868_; 
if (v_isShared_3866_ == 0)
{
v___x_3868_ = v___x_3865_;
goto v_reusejp_3867_;
}
else
{
lean_object* v_reuseFailAlloc_3869_; 
v_reuseFailAlloc_3869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3869_, 0, v_a_3863_);
v___x_3868_ = v_reuseFailAlloc_3869_;
goto v_reusejp_3867_;
}
v_reusejp_3867_:
{
return v___x_3868_;
}
}
}
}
else
{
lean_dec(v_snd_3841_);
lean_dec_ref(v_c_3814_);
return v___x_3844_;
}
}
}
else
{
lean_object* v_a_3876_; lean_object* v___x_3878_; uint8_t v_isShared_3879_; uint8_t v_isSharedCheck_3883_; 
lean_dec(v_y_3815_);
lean_dec_ref(v_c_3814_);
v_a_3876_ = lean_ctor_get(v___x_3835_, 0);
v_isSharedCheck_3883_ = !lean_is_exclusive(v___x_3835_);
if (v_isSharedCheck_3883_ == 0)
{
v___x_3878_ = v___x_3835_;
v_isShared_3879_ = v_isSharedCheck_3883_;
goto v_resetjp_3877_;
}
else
{
lean_inc(v_a_3876_);
lean_dec(v___x_3835_);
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
lean_object* v___x_3884_; lean_object* v___x_3886_; 
lean_dec(v_y_3815_);
lean_dec_ref(v_c_3814_);
v___x_3884_ = lean_box(0);
if (v_isShared_3833_ == 0)
{
lean_ctor_set(v___x_3832_, 0, v___x_3884_);
v___x_3886_ = v___x_3832_;
goto v_reusejp_3885_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v___x_3884_);
v___x_3886_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3885_;
}
v_reusejp_3885_:
{
return v___x_3886_;
}
}
}
}
else
{
lean_object* v_a_3889_; lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_3896_; 
lean_dec(v_y_3815_);
lean_dec_ref(v_c_3814_);
v_a_3889_ = lean_ctor_get(v___x_3829_, 0);
v_isSharedCheck_3896_ = !lean_is_exclusive(v___x_3829_);
if (v_isSharedCheck_3896_ == 0)
{
v___x_3891_ = v___x_3829_;
v_isShared_3892_ = v_isSharedCheck_3896_;
goto v_resetjp_3890_;
}
else
{
lean_inc(v_a_3889_);
lean_dec(v___x_3829_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___boxed(lean_object* v_a_3897_, lean_object* v_x_3898_, lean_object* v_c_3899_, lean_object* v_y_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_, lean_object* v_a_3907_, lean_object* v_a_3908_, lean_object* v_a_3909_, lean_object* v_a_3910_, lean_object* v_a_3911_, lean_object* v_a_3912_){
_start:
{
lean_object* v_res_3913_; 
v_res_3913_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(v_a_3897_, v_x_3898_, v_c_3899_, v_y_3900_, v_a_3901_, v_a_3902_, v_a_3903_, v_a_3904_, v_a_3905_, v_a_3906_, v_a_3907_, v_a_3908_, v_a_3909_, v_a_3910_, v_a_3911_);
lean_dec(v_a_3911_);
lean_dec_ref(v_a_3910_);
lean_dec(v_a_3909_);
lean_dec_ref(v_a_3908_);
lean_dec(v_a_3907_);
lean_dec_ref(v_a_3906_);
lean_dec(v_a_3905_);
lean_dec_ref(v_a_3904_);
lean_dec(v_a_3903_);
lean_dec(v_a_3902_);
lean_dec(v_a_3901_);
lean_dec(v_x_3898_);
lean_dec(v_a_3897_);
return v_res_3913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(lean_object* v_a_3914_, lean_object* v_x_3915_, lean_object* v_c_3916_, lean_object* v_y_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_, lean_object* v_a_3923_, lean_object* v_a_3924_, lean_object* v_a_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_){
_start:
{
lean_object* v___x_3930_; 
lean_inc(v_y_3917_);
lean_inc_ref(v_c_3916_);
lean_inc(v_x_3915_);
lean_inc(v_a_3914_);
v___x_3930_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(v_a_3914_, v_x_3915_, v_c_3916_, v_y_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_, v_a_3925_, v_a_3926_, v_a_3927_, v_a_3928_);
if (lean_obj_tag(v___x_3930_) == 0)
{
lean_object* v___x_3931_; 
lean_dec_ref_known(v___x_3930_, 1);
lean_inc(v_y_3917_);
lean_inc_ref(v_c_3916_);
lean_inc(v_x_3915_);
lean_inc(v_a_3914_);
v___x_3931_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(v_a_3914_, v_x_3915_, v_c_3916_, v_y_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_, v_a_3925_, v_a_3926_, v_a_3927_, v_a_3928_);
if (lean_obj_tag(v___x_3931_) == 0)
{
lean_object* v___x_3932_; lean_object* v___x_3933_; 
lean_dec_ref_known(v___x_3931_, 1);
v___x_3932_ = lean_nat_to_int(v_a_3914_);
v___x_3933_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(v___x_3932_, v_x_3915_, v_c_3916_, v_y_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_, v_a_3925_, v_a_3926_, v_a_3927_, v_a_3928_);
lean_dec(v_x_3915_);
lean_dec(v___x_3932_);
return v___x_3933_;
}
else
{
lean_dec(v_y_3917_);
lean_dec_ref(v_c_3916_);
lean_dec(v_x_3915_);
lean_dec(v_a_3914_);
return v___x_3931_;
}
}
else
{
lean_dec(v_y_3917_);
lean_dec_ref(v_c_3916_);
lean_dec(v_x_3915_);
lean_dec(v_a_3914_);
return v___x_3930_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt___boxed(lean_object* v_a_3934_, lean_object* v_x_3935_, lean_object* v_c_3936_, lean_object* v_y_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_, lean_object* v_a_3947_, lean_object* v_a_3948_, lean_object* v_a_3949_){
_start:
{
lean_object* v_res_3950_; 
v_res_3950_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_3934_, v_x_3935_, v_c_3936_, v_y_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_, v_a_3946_, v_a_3947_, v_a_3948_);
lean_dec(v_a_3948_);
lean_dec_ref(v_a_3947_);
lean_dec(v_a_3946_);
lean_dec_ref(v_a_3945_);
lean_dec(v_a_3944_);
lean_dec_ref(v_a_3943_);
lean_dec(v_a_3942_);
lean_dec_ref(v_a_3941_);
lean_dec(v_a_3940_);
lean_dec(v_a_3939_);
lean_dec(v_a_3938_);
return v_res_3950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(lean_object* v_a_3951_, lean_object* v_x_3952_, lean_object* v_s_3953_){
_start:
{
lean_object* v_structs_3954_; lean_object* v_typeIdOf_3955_; lean_object* v_exprToStructId_3956_; lean_object* v_exprToStructIdEntries_3957_; lean_object* v_forbiddenNatModules_3958_; lean_object* v_natStructs_3959_; lean_object* v_natTypeIdOf_3960_; lean_object* v_exprToNatStructId_3961_; lean_object* v___x_3962_; uint8_t v___x_3963_; 
v_structs_3954_ = lean_ctor_get(v_s_3953_, 0);
v_typeIdOf_3955_ = lean_ctor_get(v_s_3953_, 1);
v_exprToStructId_3956_ = lean_ctor_get(v_s_3953_, 2);
v_exprToStructIdEntries_3957_ = lean_ctor_get(v_s_3953_, 3);
v_forbiddenNatModules_3958_ = lean_ctor_get(v_s_3953_, 4);
v_natStructs_3959_ = lean_ctor_get(v_s_3953_, 5);
v_natTypeIdOf_3960_ = lean_ctor_get(v_s_3953_, 6);
v_exprToNatStructId_3961_ = lean_ctor_get(v_s_3953_, 7);
v___x_3962_ = lean_array_get_size(v_structs_3954_);
v___x_3963_ = lean_nat_dec_lt(v_a_3951_, v___x_3962_);
if (v___x_3963_ == 0)
{
return v_s_3953_;
}
else
{
lean_object* v___x_3965_; uint8_t v_isShared_3966_; uint8_t v_isSharedCheck_4026_; 
lean_inc_ref(v_exprToNatStructId_3961_);
lean_inc_ref(v_natTypeIdOf_3960_);
lean_inc_ref(v_natStructs_3959_);
lean_inc_ref(v_forbiddenNatModules_3958_);
lean_inc_ref(v_exprToStructIdEntries_3957_);
lean_inc_ref(v_exprToStructId_3956_);
lean_inc_ref(v_typeIdOf_3955_);
lean_inc_ref(v_structs_3954_);
v_isSharedCheck_4026_ = !lean_is_exclusive(v_s_3953_);
if (v_isSharedCheck_4026_ == 0)
{
lean_object* v_unused_4027_; lean_object* v_unused_4028_; lean_object* v_unused_4029_; lean_object* v_unused_4030_; lean_object* v_unused_4031_; lean_object* v_unused_4032_; lean_object* v_unused_4033_; lean_object* v_unused_4034_; 
v_unused_4027_ = lean_ctor_get(v_s_3953_, 7);
lean_dec(v_unused_4027_);
v_unused_4028_ = lean_ctor_get(v_s_3953_, 6);
lean_dec(v_unused_4028_);
v_unused_4029_ = lean_ctor_get(v_s_3953_, 5);
lean_dec(v_unused_4029_);
v_unused_4030_ = lean_ctor_get(v_s_3953_, 4);
lean_dec(v_unused_4030_);
v_unused_4031_ = lean_ctor_get(v_s_3953_, 3);
lean_dec(v_unused_4031_);
v_unused_4032_ = lean_ctor_get(v_s_3953_, 2);
lean_dec(v_unused_4032_);
v_unused_4033_ = lean_ctor_get(v_s_3953_, 1);
lean_dec(v_unused_4033_);
v_unused_4034_ = lean_ctor_get(v_s_3953_, 0);
lean_dec(v_unused_4034_);
v___x_3965_ = v_s_3953_;
v_isShared_3966_ = v_isSharedCheck_4026_;
goto v_resetjp_3964_;
}
else
{
lean_dec(v_s_3953_);
v___x_3965_ = lean_box(0);
v_isShared_3966_ = v_isSharedCheck_4026_;
goto v_resetjp_3964_;
}
v_resetjp_3964_:
{
lean_object* v_v_3967_; lean_object* v_id_3968_; lean_object* v_ringId_x3f_3969_; lean_object* v_type_3970_; lean_object* v_u_3971_; lean_object* v_intModuleInst_3972_; lean_object* v_leInst_x3f_3973_; lean_object* v_ltInst_x3f_3974_; lean_object* v_lawfulOrderLTInst_x3f_3975_; lean_object* v_isPreorderInst_x3f_3976_; lean_object* v_orderedAddInst_x3f_3977_; lean_object* v_isLinearInst_x3f_3978_; lean_object* v_noNatDivInst_x3f_3979_; lean_object* v_ringInst_x3f_3980_; lean_object* v_commRingInst_x3f_3981_; lean_object* v_orderedRingInst_x3f_3982_; lean_object* v_fieldInst_x3f_3983_; lean_object* v_charInst_x3f_3984_; lean_object* v_zero_3985_; lean_object* v_ofNatZero_3986_; lean_object* v_one_x3f_3987_; lean_object* v_leFn_x3f_3988_; lean_object* v_ltFn_x3f_3989_; lean_object* v_addFn_3990_; lean_object* v_zsmulFn_3991_; lean_object* v_nsmulFn_3992_; lean_object* v_zsmulFn_x3f_3993_; lean_object* v_nsmulFn_x3f_3994_; lean_object* v_homomulFn_x3f_3995_; lean_object* v_subFn_3996_; lean_object* v_negFn_3997_; lean_object* v_vars_3998_; lean_object* v_varMap_3999_; lean_object* v_lowers_4000_; lean_object* v_uppers_4001_; lean_object* v_diseqs_4002_; lean_object* v_assignment_4003_; uint8_t v_caseSplits_4004_; lean_object* v_conflict_x3f_4005_; lean_object* v_diseqSplits_4006_; lean_object* v_elimEqs_4007_; lean_object* v_elimStack_4008_; lean_object* v_occurs_4009_; lean_object* v_ignored_4010_; lean_object* v___x_4012_; uint8_t v_isShared_4013_; uint8_t v_isSharedCheck_4025_; 
v_v_3967_ = lean_array_fget(v_structs_3954_, v_a_3951_);
v_id_3968_ = lean_ctor_get(v_v_3967_, 0);
v_ringId_x3f_3969_ = lean_ctor_get(v_v_3967_, 1);
v_type_3970_ = lean_ctor_get(v_v_3967_, 2);
v_u_3971_ = lean_ctor_get(v_v_3967_, 3);
v_intModuleInst_3972_ = lean_ctor_get(v_v_3967_, 4);
v_leInst_x3f_3973_ = lean_ctor_get(v_v_3967_, 5);
v_ltInst_x3f_3974_ = lean_ctor_get(v_v_3967_, 6);
v_lawfulOrderLTInst_x3f_3975_ = lean_ctor_get(v_v_3967_, 7);
v_isPreorderInst_x3f_3976_ = lean_ctor_get(v_v_3967_, 8);
v_orderedAddInst_x3f_3977_ = lean_ctor_get(v_v_3967_, 9);
v_isLinearInst_x3f_3978_ = lean_ctor_get(v_v_3967_, 10);
v_noNatDivInst_x3f_3979_ = lean_ctor_get(v_v_3967_, 11);
v_ringInst_x3f_3980_ = lean_ctor_get(v_v_3967_, 12);
v_commRingInst_x3f_3981_ = lean_ctor_get(v_v_3967_, 13);
v_orderedRingInst_x3f_3982_ = lean_ctor_get(v_v_3967_, 14);
v_fieldInst_x3f_3983_ = lean_ctor_get(v_v_3967_, 15);
v_charInst_x3f_3984_ = lean_ctor_get(v_v_3967_, 16);
v_zero_3985_ = lean_ctor_get(v_v_3967_, 17);
v_ofNatZero_3986_ = lean_ctor_get(v_v_3967_, 18);
v_one_x3f_3987_ = lean_ctor_get(v_v_3967_, 19);
v_leFn_x3f_3988_ = lean_ctor_get(v_v_3967_, 20);
v_ltFn_x3f_3989_ = lean_ctor_get(v_v_3967_, 21);
v_addFn_3990_ = lean_ctor_get(v_v_3967_, 22);
v_zsmulFn_3991_ = lean_ctor_get(v_v_3967_, 23);
v_nsmulFn_3992_ = lean_ctor_get(v_v_3967_, 24);
v_zsmulFn_x3f_3993_ = lean_ctor_get(v_v_3967_, 25);
v_nsmulFn_x3f_3994_ = lean_ctor_get(v_v_3967_, 26);
v_homomulFn_x3f_3995_ = lean_ctor_get(v_v_3967_, 27);
v_subFn_3996_ = lean_ctor_get(v_v_3967_, 28);
v_negFn_3997_ = lean_ctor_get(v_v_3967_, 29);
v_vars_3998_ = lean_ctor_get(v_v_3967_, 30);
v_varMap_3999_ = lean_ctor_get(v_v_3967_, 31);
v_lowers_4000_ = lean_ctor_get(v_v_3967_, 32);
v_uppers_4001_ = lean_ctor_get(v_v_3967_, 33);
v_diseqs_4002_ = lean_ctor_get(v_v_3967_, 34);
v_assignment_4003_ = lean_ctor_get(v_v_3967_, 35);
v_caseSplits_4004_ = lean_ctor_get_uint8(v_v_3967_, sizeof(void*)*42);
v_conflict_x3f_4005_ = lean_ctor_get(v_v_3967_, 36);
v_diseqSplits_4006_ = lean_ctor_get(v_v_3967_, 37);
v_elimEqs_4007_ = lean_ctor_get(v_v_3967_, 38);
v_elimStack_4008_ = lean_ctor_get(v_v_3967_, 39);
v_occurs_4009_ = lean_ctor_get(v_v_3967_, 40);
v_ignored_4010_ = lean_ctor_get(v_v_3967_, 41);
v_isSharedCheck_4025_ = !lean_is_exclusive(v_v_3967_);
if (v_isSharedCheck_4025_ == 0)
{
v___x_4012_ = v_v_3967_;
v_isShared_4013_ = v_isSharedCheck_4025_;
goto v_resetjp_4011_;
}
else
{
lean_inc(v_ignored_4010_);
lean_inc(v_occurs_4009_);
lean_inc(v_elimStack_4008_);
lean_inc(v_elimEqs_4007_);
lean_inc(v_diseqSplits_4006_);
lean_inc(v_conflict_x3f_4005_);
lean_inc(v_assignment_4003_);
lean_inc(v_diseqs_4002_);
lean_inc(v_uppers_4001_);
lean_inc(v_lowers_4000_);
lean_inc(v_varMap_3999_);
lean_inc(v_vars_3998_);
lean_inc(v_negFn_3997_);
lean_inc(v_subFn_3996_);
lean_inc(v_homomulFn_x3f_3995_);
lean_inc(v_nsmulFn_x3f_3994_);
lean_inc(v_zsmulFn_x3f_3993_);
lean_inc(v_nsmulFn_3992_);
lean_inc(v_zsmulFn_3991_);
lean_inc(v_addFn_3990_);
lean_inc(v_ltFn_x3f_3989_);
lean_inc(v_leFn_x3f_3988_);
lean_inc(v_one_x3f_3987_);
lean_inc(v_ofNatZero_3986_);
lean_inc(v_zero_3985_);
lean_inc(v_charInst_x3f_3984_);
lean_inc(v_fieldInst_x3f_3983_);
lean_inc(v_orderedRingInst_x3f_3982_);
lean_inc(v_commRingInst_x3f_3981_);
lean_inc(v_ringInst_x3f_3980_);
lean_inc(v_noNatDivInst_x3f_3979_);
lean_inc(v_isLinearInst_x3f_3978_);
lean_inc(v_orderedAddInst_x3f_3977_);
lean_inc(v_isPreorderInst_x3f_3976_);
lean_inc(v_lawfulOrderLTInst_x3f_3975_);
lean_inc(v_ltInst_x3f_3974_);
lean_inc(v_leInst_x3f_3973_);
lean_inc(v_intModuleInst_3972_);
lean_inc(v_u_3971_);
lean_inc(v_type_3970_);
lean_inc(v_ringId_x3f_3969_);
lean_inc(v_id_3968_);
lean_dec(v_v_3967_);
v___x_4012_ = lean_box(0);
v_isShared_4013_ = v_isSharedCheck_4025_;
goto v_resetjp_4011_;
}
v_resetjp_4011_:
{
lean_object* v___x_4014_; lean_object* v_xs_x27_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4019_; 
v___x_4014_ = lean_box(0);
v_xs_x27_4015_ = lean_array_fset(v_structs_3954_, v_a_3951_, v___x_4014_);
v___x_4016_ = lean_box(1);
v___x_4017_ = l_Lean_PersistentArray_set___redArg(v_occurs_4009_, v_x_3952_, v___x_4016_);
if (v_isShared_4013_ == 0)
{
lean_ctor_set(v___x_4012_, 40, v___x_4017_);
v___x_4019_ = v___x_4012_;
goto v_reusejp_4018_;
}
else
{
lean_object* v_reuseFailAlloc_4024_; 
v_reuseFailAlloc_4024_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_4024_, 0, v_id_3968_);
lean_ctor_set(v_reuseFailAlloc_4024_, 1, v_ringId_x3f_3969_);
lean_ctor_set(v_reuseFailAlloc_4024_, 2, v_type_3970_);
lean_ctor_set(v_reuseFailAlloc_4024_, 3, v_u_3971_);
lean_ctor_set(v_reuseFailAlloc_4024_, 4, v_intModuleInst_3972_);
lean_ctor_set(v_reuseFailAlloc_4024_, 5, v_leInst_x3f_3973_);
lean_ctor_set(v_reuseFailAlloc_4024_, 6, v_ltInst_x3f_3974_);
lean_ctor_set(v_reuseFailAlloc_4024_, 7, v_lawfulOrderLTInst_x3f_3975_);
lean_ctor_set(v_reuseFailAlloc_4024_, 8, v_isPreorderInst_x3f_3976_);
lean_ctor_set(v_reuseFailAlloc_4024_, 9, v_orderedAddInst_x3f_3977_);
lean_ctor_set(v_reuseFailAlloc_4024_, 10, v_isLinearInst_x3f_3978_);
lean_ctor_set(v_reuseFailAlloc_4024_, 11, v_noNatDivInst_x3f_3979_);
lean_ctor_set(v_reuseFailAlloc_4024_, 12, v_ringInst_x3f_3980_);
lean_ctor_set(v_reuseFailAlloc_4024_, 13, v_commRingInst_x3f_3981_);
lean_ctor_set(v_reuseFailAlloc_4024_, 14, v_orderedRingInst_x3f_3982_);
lean_ctor_set(v_reuseFailAlloc_4024_, 15, v_fieldInst_x3f_3983_);
lean_ctor_set(v_reuseFailAlloc_4024_, 16, v_charInst_x3f_3984_);
lean_ctor_set(v_reuseFailAlloc_4024_, 17, v_zero_3985_);
lean_ctor_set(v_reuseFailAlloc_4024_, 18, v_ofNatZero_3986_);
lean_ctor_set(v_reuseFailAlloc_4024_, 19, v_one_x3f_3987_);
lean_ctor_set(v_reuseFailAlloc_4024_, 20, v_leFn_x3f_3988_);
lean_ctor_set(v_reuseFailAlloc_4024_, 21, v_ltFn_x3f_3989_);
lean_ctor_set(v_reuseFailAlloc_4024_, 22, v_addFn_3990_);
lean_ctor_set(v_reuseFailAlloc_4024_, 23, v_zsmulFn_3991_);
lean_ctor_set(v_reuseFailAlloc_4024_, 24, v_nsmulFn_3992_);
lean_ctor_set(v_reuseFailAlloc_4024_, 25, v_zsmulFn_x3f_3993_);
lean_ctor_set(v_reuseFailAlloc_4024_, 26, v_nsmulFn_x3f_3994_);
lean_ctor_set(v_reuseFailAlloc_4024_, 27, v_homomulFn_x3f_3995_);
lean_ctor_set(v_reuseFailAlloc_4024_, 28, v_subFn_3996_);
lean_ctor_set(v_reuseFailAlloc_4024_, 29, v_negFn_3997_);
lean_ctor_set(v_reuseFailAlloc_4024_, 30, v_vars_3998_);
lean_ctor_set(v_reuseFailAlloc_4024_, 31, v_varMap_3999_);
lean_ctor_set(v_reuseFailAlloc_4024_, 32, v_lowers_4000_);
lean_ctor_set(v_reuseFailAlloc_4024_, 33, v_uppers_4001_);
lean_ctor_set(v_reuseFailAlloc_4024_, 34, v_diseqs_4002_);
lean_ctor_set(v_reuseFailAlloc_4024_, 35, v_assignment_4003_);
lean_ctor_set(v_reuseFailAlloc_4024_, 36, v_conflict_x3f_4005_);
lean_ctor_set(v_reuseFailAlloc_4024_, 37, v_diseqSplits_4006_);
lean_ctor_set(v_reuseFailAlloc_4024_, 38, v_elimEqs_4007_);
lean_ctor_set(v_reuseFailAlloc_4024_, 39, v_elimStack_4008_);
lean_ctor_set(v_reuseFailAlloc_4024_, 40, v___x_4017_);
lean_ctor_set(v_reuseFailAlloc_4024_, 41, v_ignored_4010_);
lean_ctor_set_uint8(v_reuseFailAlloc_4024_, sizeof(void*)*42, v_caseSplits_4004_);
v___x_4019_ = v_reuseFailAlloc_4024_;
goto v_reusejp_4018_;
}
v_reusejp_4018_:
{
lean_object* v___x_4020_; lean_object* v___x_4022_; 
v___x_4020_ = lean_array_fset(v_xs_x27_4015_, v_a_3951_, v___x_4019_);
if (v_isShared_3966_ == 0)
{
lean_ctor_set(v___x_3965_, 0, v___x_4020_);
v___x_4022_ = v___x_3965_;
goto v_reusejp_4021_;
}
else
{
lean_object* v_reuseFailAlloc_4023_; 
v_reuseFailAlloc_4023_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_4023_, 0, v___x_4020_);
lean_ctor_set(v_reuseFailAlloc_4023_, 1, v_typeIdOf_3955_);
lean_ctor_set(v_reuseFailAlloc_4023_, 2, v_exprToStructId_3956_);
lean_ctor_set(v_reuseFailAlloc_4023_, 3, v_exprToStructIdEntries_3957_);
lean_ctor_set(v_reuseFailAlloc_4023_, 4, v_forbiddenNatModules_3958_);
lean_ctor_set(v_reuseFailAlloc_4023_, 5, v_natStructs_3959_);
lean_ctor_set(v_reuseFailAlloc_4023_, 6, v_natTypeIdOf_3960_);
lean_ctor_set(v_reuseFailAlloc_4023_, 7, v_exprToNatStructId_3961_);
v___x_4022_ = v_reuseFailAlloc_4023_;
goto v_reusejp_4021_;
}
v_reusejp_4021_:
{
return v___x_4022_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed(lean_object* v_a_4035_, lean_object* v_x_4036_, lean_object* v_s_4037_){
_start:
{
lean_object* v_res_4038_; 
v_res_4038_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(v_a_4035_, v_x_4036_, v_s_4037_);
lean_dec(v_x_4036_);
lean_dec(v_a_4035_);
return v_res_4038_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(lean_object* v_a_4039_, lean_object* v_x_4040_, lean_object* v_c_4041_, lean_object* v_init_4042_, lean_object* v_x_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_){
_start:
{
if (lean_obj_tag(v_x_4043_) == 0)
{
lean_object* v_k_4056_; lean_object* v_l_4057_; lean_object* v_r_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; 
v_k_4056_ = lean_ctor_get(v_x_4043_, 1);
lean_inc(v_k_4056_);
v_l_4057_ = lean_ctor_get(v_x_4043_, 3);
lean_inc(v_l_4057_);
v_r_4058_ = lean_ctor_get(v_x_4043_, 4);
lean_inc(v_r_4058_);
lean_dec_ref_known(v_x_4043_, 5);
v___x_4059_ = lean_box(0);
lean_inc_ref(v_c_4041_);
lean_inc(v_x_4040_);
lean_inc(v_a_4039_);
v___x_4060_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_4039_, v_x_4040_, v_c_4041_, v_init_4042_, v_l_4057_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_);
if (lean_obj_tag(v___x_4060_) == 0)
{
lean_object* v___x_4061_; 
lean_dec_ref_known(v___x_4060_, 1);
lean_inc_ref(v_c_4041_);
lean_inc(v_x_4040_);
lean_inc(v_a_4039_);
v___x_4061_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_4039_, v_x_4040_, v_c_4041_, v_k_4056_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_);
if (lean_obj_tag(v___x_4061_) == 0)
{
lean_dec_ref_known(v___x_4061_, 1);
v_init_4042_ = v___x_4059_;
v_x_4043_ = v_r_4058_;
goto _start;
}
else
{
lean_object* v_a_4063_; lean_object* v___x_4065_; uint8_t v_isShared_4066_; uint8_t v_isSharedCheck_4070_; 
lean_dec(v_r_4058_);
lean_dec_ref(v_c_4041_);
lean_dec(v_x_4040_);
lean_dec(v_a_4039_);
v_a_4063_ = lean_ctor_get(v___x_4061_, 0);
v_isSharedCheck_4070_ = !lean_is_exclusive(v___x_4061_);
if (v_isSharedCheck_4070_ == 0)
{
v___x_4065_ = v___x_4061_;
v_isShared_4066_ = v_isSharedCheck_4070_;
goto v_resetjp_4064_;
}
else
{
lean_inc(v_a_4063_);
lean_dec(v___x_4061_);
v___x_4065_ = lean_box(0);
v_isShared_4066_ = v_isSharedCheck_4070_;
goto v_resetjp_4064_;
}
v_resetjp_4064_:
{
lean_object* v___x_4068_; 
if (v_isShared_4066_ == 0)
{
v___x_4068_ = v___x_4065_;
goto v_reusejp_4067_;
}
else
{
lean_object* v_reuseFailAlloc_4069_; 
v_reuseFailAlloc_4069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4069_, 0, v_a_4063_);
v___x_4068_ = v_reuseFailAlloc_4069_;
goto v_reusejp_4067_;
}
v_reusejp_4067_:
{
return v___x_4068_;
}
}
}
}
else
{
lean_dec(v_r_4058_);
lean_dec(v_k_4056_);
lean_dec_ref(v_c_4041_);
lean_dec(v_x_4040_);
lean_dec(v_a_4039_);
return v___x_4060_;
}
}
else
{
lean_object* v___x_4071_; lean_object* v___x_4072_; 
lean_dec_ref(v_c_4041_);
lean_dec(v_x_4040_);
lean_dec(v_a_4039_);
v___x_4071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4071_, 0, v_init_4042_);
v___x_4072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4072_, 0, v___x_4071_);
return v___x_4072_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0___boxed(lean_object** _args){
lean_object* v_a_4073_ = _args[0];
lean_object* v_x_4074_ = _args[1];
lean_object* v_c_4075_ = _args[2];
lean_object* v_init_4076_ = _args[3];
lean_object* v_x_4077_ = _args[4];
lean_object* v___y_4078_ = _args[5];
lean_object* v___y_4079_ = _args[6];
lean_object* v___y_4080_ = _args[7];
lean_object* v___y_4081_ = _args[8];
lean_object* v___y_4082_ = _args[9];
lean_object* v___y_4083_ = _args[10];
lean_object* v___y_4084_ = _args[11];
lean_object* v___y_4085_ = _args[12];
lean_object* v___y_4086_ = _args[13];
lean_object* v___y_4087_ = _args[14];
lean_object* v___y_4088_ = _args[15];
lean_object* v___y_4089_ = _args[16];
_start:
{
lean_object* v_res_4090_; 
v_res_4090_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_4073_, v_x_4074_, v_c_4075_, v_init_4076_, v_x_4077_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
lean_dec(v___y_4088_);
lean_dec_ref(v___y_4087_);
lean_dec(v___y_4086_);
lean_dec_ref(v___y_4085_);
lean_dec(v___y_4084_);
lean_dec_ref(v___y_4083_);
lean_dec(v___y_4082_);
lean_dec_ref(v___y_4081_);
lean_dec(v___y_4080_);
lean_dec(v___y_4079_);
lean_dec(v___y_4078_);
return v_res_4090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(lean_object* v_a_4091_, lean_object* v_x_4092_, lean_object* v_c_4093_, lean_object* v_a_4094_, lean_object* v_a_4095_, lean_object* v_a_4096_, lean_object* v_a_4097_, lean_object* v_a_4098_, lean_object* v_a_4099_, lean_object* v_a_4100_, lean_object* v_a_4101_, lean_object* v_a_4102_, lean_object* v_a_4103_, lean_object* v_a_4104_){
_start:
{
lean_object* v___f_4106_; lean_object* v___x_4107_; 
lean_inc(v_x_4092_);
lean_inc(v_a_4094_);
v___f_4106_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4106_, 0, v_a_4094_);
lean_closure_set(v___f_4106_, 1, v_x_4092_);
v___x_4107_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_4094_, v_a_4095_, v_a_4096_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_);
if (lean_obj_tag(v___x_4107_) == 0)
{
lean_object* v_a_4108_; lean_object* v___y_4110_; lean_object* v_occurs_4132_; lean_object* v_size_4133_; lean_object* v___x_4134_; uint8_t v___x_4135_; 
v_a_4108_ = lean_ctor_get(v___x_4107_, 0);
lean_inc(v_a_4108_);
lean_dec_ref_known(v___x_4107_, 1);
v_occurs_4132_ = lean_ctor_get(v_a_4108_, 40);
lean_inc_ref(v_occurs_4132_);
lean_dec(v_a_4108_);
v_size_4133_ = lean_ctor_get(v_occurs_4132_, 2);
v___x_4134_ = lean_box(1);
v___x_4135_ = lean_nat_dec_lt(v_x_4092_, v_size_4133_);
if (v___x_4135_ == 0)
{
lean_object* v___x_4136_; 
lean_dec_ref(v_occurs_4132_);
v___x_4136_ = l_outOfBounds___redArg(v___x_4134_);
v___y_4110_ = v___x_4136_;
goto v___jp_4109_;
}
else
{
lean_object* v___x_4137_; 
v___x_4137_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4134_, v_occurs_4132_, v_x_4092_);
lean_dec_ref(v_occurs_4132_);
v___y_4110_ = v___x_4137_;
goto v___jp_4109_;
}
v___jp_4109_:
{
lean_object* v___x_4111_; lean_object* v___x_4112_; 
v___x_4111_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_4112_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_4111_, v___f_4106_, v_a_4095_);
if (lean_obj_tag(v___x_4112_) == 0)
{
lean_object* v___x_4113_; 
lean_dec_ref_known(v___x_4112_, 1);
lean_inc_ref(v_c_4093_);
lean_inc_n(v_x_4092_, 2);
lean_inc(v_a_4091_);
v___x_4113_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_4091_, v_x_4092_, v_c_4093_, v_x_4092_, v_a_4094_, v_a_4095_, v_a_4096_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_);
if (lean_obj_tag(v___x_4113_) == 0)
{
lean_object* v___x_4114_; lean_object* v___x_4115_; 
lean_dec_ref_known(v___x_4113_, 1);
v___x_4114_ = lean_box(0);
v___x_4115_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_4091_, v_x_4092_, v_c_4093_, v___x_4114_, v___y_4110_, v_a_4094_, v_a_4095_, v_a_4096_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_);
if (lean_obj_tag(v___x_4115_) == 0)
{
lean_object* v___x_4117_; uint8_t v_isShared_4118_; uint8_t v_isSharedCheck_4122_; 
v_isSharedCheck_4122_ = !lean_is_exclusive(v___x_4115_);
if (v_isSharedCheck_4122_ == 0)
{
lean_object* v_unused_4123_; 
v_unused_4123_ = lean_ctor_get(v___x_4115_, 0);
lean_dec(v_unused_4123_);
v___x_4117_ = v___x_4115_;
v_isShared_4118_ = v_isSharedCheck_4122_;
goto v_resetjp_4116_;
}
else
{
lean_dec(v___x_4115_);
v___x_4117_ = lean_box(0);
v_isShared_4118_ = v_isSharedCheck_4122_;
goto v_resetjp_4116_;
}
v_resetjp_4116_:
{
lean_object* v___x_4120_; 
if (v_isShared_4118_ == 0)
{
lean_ctor_set(v___x_4117_, 0, v___x_4114_);
v___x_4120_ = v___x_4117_;
goto v_reusejp_4119_;
}
else
{
lean_object* v_reuseFailAlloc_4121_; 
v_reuseFailAlloc_4121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4121_, 0, v___x_4114_);
v___x_4120_ = v_reuseFailAlloc_4121_;
goto v_reusejp_4119_;
}
v_reusejp_4119_:
{
return v___x_4120_;
}
}
}
else
{
lean_object* v_a_4124_; lean_object* v___x_4126_; uint8_t v_isShared_4127_; uint8_t v_isSharedCheck_4131_; 
v_a_4124_ = lean_ctor_get(v___x_4115_, 0);
v_isSharedCheck_4131_ = !lean_is_exclusive(v___x_4115_);
if (v_isSharedCheck_4131_ == 0)
{
v___x_4126_ = v___x_4115_;
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
else
{
lean_inc(v_a_4124_);
lean_dec(v___x_4115_);
v___x_4126_ = lean_box(0);
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
v_resetjp_4125_:
{
lean_object* v___x_4129_; 
if (v_isShared_4127_ == 0)
{
v___x_4129_ = v___x_4126_;
goto v_reusejp_4128_;
}
else
{
lean_object* v_reuseFailAlloc_4130_; 
v_reuseFailAlloc_4130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4130_, 0, v_a_4124_);
v___x_4129_ = v_reuseFailAlloc_4130_;
goto v_reusejp_4128_;
}
v_reusejp_4128_:
{
return v___x_4129_;
}
}
}
}
else
{
lean_dec(v___y_4110_);
lean_dec_ref(v_c_4093_);
lean_dec(v_x_4092_);
lean_dec(v_a_4091_);
return v___x_4113_;
}
}
else
{
lean_dec(v___y_4110_);
lean_dec_ref(v_c_4093_);
lean_dec(v_x_4092_);
lean_dec(v_a_4091_);
return v___x_4112_;
}
}
}
else
{
lean_object* v_a_4138_; lean_object* v___x_4140_; uint8_t v_isShared_4141_; uint8_t v_isSharedCheck_4145_; 
lean_dec_ref(v___f_4106_);
lean_dec_ref(v_c_4093_);
lean_dec(v_x_4092_);
lean_dec(v_a_4091_);
v_a_4138_ = lean_ctor_get(v___x_4107_, 0);
v_isSharedCheck_4145_ = !lean_is_exclusive(v___x_4107_);
if (v_isSharedCheck_4145_ == 0)
{
v___x_4140_ = v___x_4107_;
v_isShared_4141_ = v_isSharedCheck_4145_;
goto v_resetjp_4139_;
}
else
{
lean_inc(v_a_4138_);
lean_dec(v___x_4107_);
v___x_4140_ = lean_box(0);
v_isShared_4141_ = v_isSharedCheck_4145_;
goto v_resetjp_4139_;
}
v_resetjp_4139_:
{
lean_object* v___x_4143_; 
if (v_isShared_4141_ == 0)
{
v___x_4143_ = v___x_4140_;
goto v_reusejp_4142_;
}
else
{
lean_object* v_reuseFailAlloc_4144_; 
v_reuseFailAlloc_4144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4144_, 0, v_a_4138_);
v___x_4143_ = v_reuseFailAlloc_4144_;
goto v_reusejp_4142_;
}
v_reusejp_4142_:
{
return v___x_4143_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___boxed(lean_object* v_a_4146_, lean_object* v_x_4147_, lean_object* v_c_4148_, lean_object* v_a_4149_, lean_object* v_a_4150_, lean_object* v_a_4151_, lean_object* v_a_4152_, lean_object* v_a_4153_, lean_object* v_a_4154_, lean_object* v_a_4155_, lean_object* v_a_4156_, lean_object* v_a_4157_, lean_object* v_a_4158_, lean_object* v_a_4159_, lean_object* v_a_4160_){
_start:
{
lean_object* v_res_4161_; 
v_res_4161_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(v_a_4146_, v_x_4147_, v_c_4148_, v_a_4149_, v_a_4150_, v_a_4151_, v_a_4152_, v_a_4153_, v_a_4154_, v_a_4155_, v_a_4156_, v_a_4157_, v_a_4158_, v_a_4159_);
lean_dec(v_a_4159_);
lean_dec_ref(v_a_4158_);
lean_dec(v_a_4157_);
lean_dec_ref(v_a_4156_);
lean_dec(v_a_4155_);
lean_dec_ref(v_a_4154_);
lean_dec(v_a_4153_);
lean_dec_ref(v_a_4152_);
lean_dec(v_a_4151_);
lean_dec(v_a_4150_);
lean_dec(v_a_4149_);
return v_res_4161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(lean_object* v_c_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_, lean_object* v_a_4166_, lean_object* v_a_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_){
_start:
{
lean_object* v_p_4179_; 
v_p_4179_ = lean_ctor_get(v_c_4162_, 0);
if (lean_obj_tag(v_p_4179_) == 0)
{
goto v___jp_4175_;
}
else
{
lean_object* v_k_4180_; lean_object* v_v_4181_; lean_object* v_p_4182_; lean_object* v_y_4184_; lean_object* v___y_4185_; lean_object* v___y_4186_; lean_object* v___y_4187_; lean_object* v___y_4188_; lean_object* v___y_4189_; lean_object* v___y_4190_; lean_object* v___y_4191_; lean_object* v___y_4192_; lean_object* v___y_4193_; lean_object* v___y_4194_; lean_object* v___y_4195_; lean_object* v___x_4233_; lean_object* v___x_4234_; uint8_t v___x_4235_; 
v_k_4180_ = lean_ctor_get(v_p_4179_, 0);
v_v_4181_ = lean_ctor_get(v_p_4179_, 1);
v_p_4182_ = lean_ctor_get(v_p_4179_, 2);
v___x_4233_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_4234_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_4235_ = lean_int_dec_eq(v_k_4180_, v___x_4234_);
if (v___x_4235_ == 0)
{
uint8_t v___x_4236_; 
v___x_4236_ = lean_int_dec_eq(v_k_4180_, v___x_4233_);
if (v___x_4236_ == 0)
{
goto v___jp_4175_;
}
else
{
if (lean_obj_tag(v_p_4182_) == 0)
{
goto v___jp_4175_;
}
else
{
lean_object* v_k_4237_; lean_object* v_v_4238_; lean_object* v_p_4239_; uint8_t v___x_4240_; 
v_k_4237_ = lean_ctor_get(v_p_4182_, 0);
v_v_4238_ = lean_ctor_get(v_p_4182_, 1);
v_p_4239_ = lean_ctor_get(v_p_4182_, 2);
v___x_4240_ = lean_int_dec_eq(v_k_4237_, v___x_4234_);
if (v___x_4240_ == 0)
{
goto v___jp_4175_;
}
else
{
if (lean_obj_tag(v_p_4239_) == 0)
{
v_y_4184_ = v_v_4238_;
v___y_4185_ = v_a_4163_;
v___y_4186_ = v_a_4164_;
v___y_4187_ = v_a_4165_;
v___y_4188_ = v_a_4166_;
v___y_4189_ = v_a_4167_;
v___y_4190_ = v_a_4168_;
v___y_4191_ = v_a_4169_;
v___y_4192_ = v_a_4170_;
v___y_4193_ = v_a_4171_;
v___y_4194_ = v_a_4172_;
v___y_4195_ = v_a_4173_;
goto v___jp_4183_;
}
else
{
goto v___jp_4175_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_p_4182_) == 0)
{
goto v___jp_4175_;
}
else
{
lean_object* v_k_4241_; lean_object* v_v_4242_; lean_object* v_p_4243_; uint8_t v___x_4244_; 
v_k_4241_ = lean_ctor_get(v_p_4182_, 0);
v_v_4242_ = lean_ctor_get(v_p_4182_, 1);
v_p_4243_ = lean_ctor_get(v_p_4182_, 2);
v___x_4244_ = lean_int_dec_eq(v_k_4241_, v___x_4233_);
if (v___x_4244_ == 0)
{
goto v___jp_4175_;
}
else
{
if (lean_obj_tag(v_p_4243_) == 0)
{
v_y_4184_ = v_v_4242_;
v___y_4185_ = v_a_4163_;
v___y_4186_ = v_a_4164_;
v___y_4187_ = v_a_4165_;
v___y_4188_ = v_a_4166_;
v___y_4189_ = v_a_4167_;
v___y_4190_ = v_a_4168_;
v___y_4191_ = v_a_4169_;
v___y_4192_ = v_a_4170_;
v___y_4193_ = v_a_4171_;
v___y_4194_ = v_a_4172_;
v___y_4195_ = v_a_4173_;
goto v___jp_4183_;
}
else
{
goto v___jp_4175_;
}
}
}
}
v___jp_4183_:
{
lean_object* v___x_4196_; 
v___x_4196_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_v_4181_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_, v___y_4195_);
if (lean_obj_tag(v___x_4196_) == 0)
{
lean_object* v_a_4197_; lean_object* v___x_4198_; 
v_a_4197_ = lean_ctor_get(v___x_4196_, 0);
lean_inc(v_a_4197_);
lean_dec_ref_known(v___x_4196_, 1);
v___x_4198_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_, v___y_4195_);
if (lean_obj_tag(v___x_4198_) == 0)
{
lean_object* v_a_4199_; lean_object* v___x_4200_; 
v_a_4199_ = lean_ctor_get(v___x_4198_, 0);
lean_inc(v_a_4199_);
lean_dec_ref_known(v___x_4198_, 1);
v___x_4200_ = l_Lean_Meta_Grind_isEqv___redArg(v_a_4197_, v_a_4199_, v___y_4186_);
lean_dec(v_a_4199_);
lean_dec(v_a_4197_);
if (lean_obj_tag(v___x_4200_) == 0)
{
lean_object* v_a_4201_; lean_object* v___x_4203_; uint8_t v_isShared_4204_; uint8_t v_isSharedCheck_4216_; 
v_a_4201_ = lean_ctor_get(v___x_4200_, 0);
v_isSharedCheck_4216_ = !lean_is_exclusive(v___x_4200_);
if (v_isSharedCheck_4216_ == 0)
{
v___x_4203_ = v___x_4200_;
v_isShared_4204_ = v_isSharedCheck_4216_;
goto v_resetjp_4202_;
}
else
{
lean_inc(v_a_4201_);
lean_dec(v___x_4200_);
v___x_4203_ = lean_box(0);
v_isShared_4204_ = v_isSharedCheck_4216_;
goto v_resetjp_4202_;
}
v_resetjp_4202_:
{
uint8_t v___x_4205_; 
v___x_4205_ = lean_unbox(v_a_4201_);
lean_dec(v_a_4201_);
if (v___x_4205_ == 0)
{
uint8_t v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4209_; 
v___x_4206_ = 1;
v___x_4207_ = lean_box(v___x_4206_);
if (v_isShared_4204_ == 0)
{
lean_ctor_set(v___x_4203_, 0, v___x_4207_);
v___x_4209_ = v___x_4203_;
goto v_reusejp_4208_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v___x_4207_);
v___x_4209_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4208_;
}
v_reusejp_4208_:
{
return v___x_4209_;
}
}
else
{
uint8_t v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4214_; 
v___x_4211_ = 0;
v___x_4212_ = lean_box(v___x_4211_);
if (v_isShared_4204_ == 0)
{
lean_ctor_set(v___x_4203_, 0, v___x_4212_);
v___x_4214_ = v___x_4203_;
goto v_reusejp_4213_;
}
else
{
lean_object* v_reuseFailAlloc_4215_; 
v_reuseFailAlloc_4215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4215_, 0, v___x_4212_);
v___x_4214_ = v_reuseFailAlloc_4215_;
goto v_reusejp_4213_;
}
v_reusejp_4213_:
{
return v___x_4214_;
}
}
}
}
else
{
return v___x_4200_;
}
}
else
{
lean_object* v_a_4217_; lean_object* v___x_4219_; uint8_t v_isShared_4220_; uint8_t v_isSharedCheck_4224_; 
lean_dec(v_a_4197_);
v_a_4217_ = lean_ctor_get(v___x_4198_, 0);
v_isSharedCheck_4224_ = !lean_is_exclusive(v___x_4198_);
if (v_isSharedCheck_4224_ == 0)
{
v___x_4219_ = v___x_4198_;
v_isShared_4220_ = v_isSharedCheck_4224_;
goto v_resetjp_4218_;
}
else
{
lean_inc(v_a_4217_);
lean_dec(v___x_4198_);
v___x_4219_ = lean_box(0);
v_isShared_4220_ = v_isSharedCheck_4224_;
goto v_resetjp_4218_;
}
v_resetjp_4218_:
{
lean_object* v___x_4222_; 
if (v_isShared_4220_ == 0)
{
v___x_4222_ = v___x_4219_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v_a_4217_);
v___x_4222_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
return v___x_4222_;
}
}
}
}
else
{
lean_object* v_a_4225_; lean_object* v___x_4227_; uint8_t v_isShared_4228_; uint8_t v_isSharedCheck_4232_; 
v_a_4225_ = lean_ctor_get(v___x_4196_, 0);
v_isSharedCheck_4232_ = !lean_is_exclusive(v___x_4196_);
if (v_isSharedCheck_4232_ == 0)
{
v___x_4227_ = v___x_4196_;
v_isShared_4228_ = v_isSharedCheck_4232_;
goto v_resetjp_4226_;
}
else
{
lean_inc(v_a_4225_);
lean_dec(v___x_4196_);
v___x_4227_ = lean_box(0);
v_isShared_4228_ = v_isSharedCheck_4232_;
goto v_resetjp_4226_;
}
v_resetjp_4226_:
{
lean_object* v___x_4230_; 
if (v_isShared_4228_ == 0)
{
v___x_4230_ = v___x_4227_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4231_; 
v_reuseFailAlloc_4231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4231_, 0, v_a_4225_);
v___x_4230_ = v_reuseFailAlloc_4231_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
return v___x_4230_;
}
}
}
}
}
v___jp_4175_:
{
uint8_t v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4176_ = 0;
v___x_4177_ = lean_box(v___x_4176_);
v___x_4178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4178_, 0, v___x_4177_);
return v___x_4178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq___boxed(lean_object* v_c_4245_, lean_object* v_a_4246_, lean_object* v_a_4247_, lean_object* v_a_4248_, lean_object* v_a_4249_, lean_object* v_a_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_, lean_object* v_a_4255_, lean_object* v_a_4256_, lean_object* v_a_4257_){
_start:
{
lean_object* v_res_4258_; 
v_res_4258_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(v_c_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_, v_a_4256_);
lean_dec(v_a_4256_);
lean_dec_ref(v_a_4255_);
lean_dec(v_a_4254_);
lean_dec_ref(v_a_4253_);
lean_dec(v_a_4252_);
lean_dec_ref(v_a_4251_);
lean_dec(v_a_4250_);
lean_dec_ref(v_a_4249_);
lean_dec(v_a_4248_);
lean_dec(v_a_4247_);
lean_dec(v_a_4246_);
lean_dec_ref(v_c_4245_);
return v_res_4258_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(lean_object* v_c_4259_){
_start:
{
lean_object* v_p_4261_; 
v_p_4261_ = lean_ctor_get(v_c_4259_, 0);
if (lean_obj_tag(v_p_4261_) == 0)
{
lean_object* v___x_4262_; 
v___x_4262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4262_, 0, v_c_4259_);
return v___x_4262_;
}
else
{
lean_object* v_k_4263_; lean_object* v___x_4264_; uint8_t v___x_4265_; 
v_k_4263_ = lean_ctor_get(v_p_4261_, 0);
v___x_4264_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_4265_ = lean_int_dec_lt(v_k_4263_, v___x_4264_);
if (v___x_4265_ == 0)
{
lean_object* v___x_4266_; 
v___x_4266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4266_, 0, v_c_4259_);
return v___x_4266_;
}
else
{
lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v___x_4267_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
lean_inc_ref(v_p_4261_);
v___x_4268_ = l_Lean_Grind_Linarith_Poly_mul(v_p_4261_, v___x_4267_);
v___x_4269_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4269_, 0, v_c_4259_);
v___x_4270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4270_, 0, v___x_4268_);
lean_ctor_set(v___x_4270_, 1, v___x_4269_);
v___x_4271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4271_, 0, v___x_4270_);
return v___x_4271_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg___boxed(lean_object* v_c_4272_, lean_object* v_a_4273_){
_start:
{
lean_object* v_res_4274_; 
v_res_4274_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v_c_4272_);
return v_res_4274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(lean_object* v_c_4275_, lean_object* v_a_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_, lean_object* v_a_4279_, lean_object* v_a_4280_, lean_object* v_a_4281_, lean_object* v_a_4282_, lean_object* v_a_4283_, lean_object* v_a_4284_, lean_object* v_a_4285_, lean_object* v_a_4286_){
_start:
{
lean_object* v___x_4288_; 
v___x_4288_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v_c_4275_);
return v___x_4288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___boxed(lean_object* v_c_4289_, lean_object* v_a_4290_, lean_object* v_a_4291_, lean_object* v_a_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_, lean_object* v_a_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_){
_start:
{
lean_object* v_res_4302_; 
v_res_4302_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(v_c_4289_, v_a_4290_, v_a_4291_, v_a_4292_, v_a_4293_, v_a_4294_, v_a_4295_, v_a_4296_, v_a_4297_, v_a_4298_, v_a_4299_, v_a_4300_);
lean_dec(v_a_4300_);
lean_dec_ref(v_a_4299_);
lean_dec(v_a_4298_);
lean_dec_ref(v_a_4297_);
lean_dec(v_a_4296_);
lean_dec_ref(v_a_4295_);
lean_dec(v_a_4294_);
lean_dec_ref(v_a_4293_);
lean_dec(v_a_4292_);
lean_dec(v_a_4291_);
lean_dec(v_a_4290_);
return v_res_4302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0(lean_object* v___y_4303_, lean_object* v_snd_4304_, lean_object* v_fst_4305_, lean_object* v_s_4306_){
_start:
{
lean_object* v_structs_4307_; lean_object* v_typeIdOf_4308_; lean_object* v_exprToStructId_4309_; lean_object* v_exprToStructIdEntries_4310_; lean_object* v_forbiddenNatModules_4311_; lean_object* v_natStructs_4312_; lean_object* v_natTypeIdOf_4313_; lean_object* v_exprToNatStructId_4314_; lean_object* v___x_4315_; uint8_t v___x_4316_; 
v_structs_4307_ = lean_ctor_get(v_s_4306_, 0);
v_typeIdOf_4308_ = lean_ctor_get(v_s_4306_, 1);
v_exprToStructId_4309_ = lean_ctor_get(v_s_4306_, 2);
v_exprToStructIdEntries_4310_ = lean_ctor_get(v_s_4306_, 3);
v_forbiddenNatModules_4311_ = lean_ctor_get(v_s_4306_, 4);
v_natStructs_4312_ = lean_ctor_get(v_s_4306_, 5);
v_natTypeIdOf_4313_ = lean_ctor_get(v_s_4306_, 6);
v_exprToNatStructId_4314_ = lean_ctor_get(v_s_4306_, 7);
v___x_4315_ = lean_array_get_size(v_structs_4307_);
v___x_4316_ = lean_nat_dec_lt(v___y_4303_, v___x_4315_);
if (v___x_4316_ == 0)
{
lean_dec(v_fst_4305_);
lean_dec_ref(v_snd_4304_);
return v_s_4306_;
}
else
{
lean_object* v___x_4318_; uint8_t v_isShared_4319_; uint8_t v_isSharedCheck_4380_; 
lean_inc_ref(v_exprToNatStructId_4314_);
lean_inc_ref(v_natTypeIdOf_4313_);
lean_inc_ref(v_natStructs_4312_);
lean_inc_ref(v_forbiddenNatModules_4311_);
lean_inc_ref(v_exprToStructIdEntries_4310_);
lean_inc_ref(v_exprToStructId_4309_);
lean_inc_ref(v_typeIdOf_4308_);
lean_inc_ref(v_structs_4307_);
v_isSharedCheck_4380_ = !lean_is_exclusive(v_s_4306_);
if (v_isSharedCheck_4380_ == 0)
{
lean_object* v_unused_4381_; lean_object* v_unused_4382_; lean_object* v_unused_4383_; lean_object* v_unused_4384_; lean_object* v_unused_4385_; lean_object* v_unused_4386_; lean_object* v_unused_4387_; lean_object* v_unused_4388_; 
v_unused_4381_ = lean_ctor_get(v_s_4306_, 7);
lean_dec(v_unused_4381_);
v_unused_4382_ = lean_ctor_get(v_s_4306_, 6);
lean_dec(v_unused_4382_);
v_unused_4383_ = lean_ctor_get(v_s_4306_, 5);
lean_dec(v_unused_4383_);
v_unused_4384_ = lean_ctor_get(v_s_4306_, 4);
lean_dec(v_unused_4384_);
v_unused_4385_ = lean_ctor_get(v_s_4306_, 3);
lean_dec(v_unused_4385_);
v_unused_4386_ = lean_ctor_get(v_s_4306_, 2);
lean_dec(v_unused_4386_);
v_unused_4387_ = lean_ctor_get(v_s_4306_, 1);
lean_dec(v_unused_4387_);
v_unused_4388_ = lean_ctor_get(v_s_4306_, 0);
lean_dec(v_unused_4388_);
v___x_4318_ = v_s_4306_;
v_isShared_4319_ = v_isSharedCheck_4380_;
goto v_resetjp_4317_;
}
else
{
lean_dec(v_s_4306_);
v___x_4318_ = lean_box(0);
v_isShared_4319_ = v_isSharedCheck_4380_;
goto v_resetjp_4317_;
}
v_resetjp_4317_:
{
lean_object* v_v_4320_; lean_object* v_id_4321_; lean_object* v_ringId_x3f_4322_; lean_object* v_type_4323_; lean_object* v_u_4324_; lean_object* v_intModuleInst_4325_; lean_object* v_leInst_x3f_4326_; lean_object* v_ltInst_x3f_4327_; lean_object* v_lawfulOrderLTInst_x3f_4328_; lean_object* v_isPreorderInst_x3f_4329_; lean_object* v_orderedAddInst_x3f_4330_; lean_object* v_isLinearInst_x3f_4331_; lean_object* v_noNatDivInst_x3f_4332_; lean_object* v_ringInst_x3f_4333_; lean_object* v_commRingInst_x3f_4334_; lean_object* v_orderedRingInst_x3f_4335_; lean_object* v_fieldInst_x3f_4336_; lean_object* v_charInst_x3f_4337_; lean_object* v_zero_4338_; lean_object* v_ofNatZero_4339_; lean_object* v_one_x3f_4340_; lean_object* v_leFn_x3f_4341_; lean_object* v_ltFn_x3f_4342_; lean_object* v_addFn_4343_; lean_object* v_zsmulFn_4344_; lean_object* v_nsmulFn_4345_; lean_object* v_zsmulFn_x3f_4346_; lean_object* v_nsmulFn_x3f_4347_; lean_object* v_homomulFn_x3f_4348_; lean_object* v_subFn_4349_; lean_object* v_negFn_4350_; lean_object* v_vars_4351_; lean_object* v_varMap_4352_; lean_object* v_lowers_4353_; lean_object* v_uppers_4354_; lean_object* v_diseqs_4355_; lean_object* v_assignment_4356_; uint8_t v_caseSplits_4357_; lean_object* v_conflict_x3f_4358_; lean_object* v_diseqSplits_4359_; lean_object* v_elimEqs_4360_; lean_object* v_elimStack_4361_; lean_object* v_occurs_4362_; lean_object* v_ignored_4363_; lean_object* v___x_4365_; uint8_t v_isShared_4366_; uint8_t v_isSharedCheck_4379_; 
v_v_4320_ = lean_array_fget(v_structs_4307_, v___y_4303_);
v_id_4321_ = lean_ctor_get(v_v_4320_, 0);
v_ringId_x3f_4322_ = lean_ctor_get(v_v_4320_, 1);
v_type_4323_ = lean_ctor_get(v_v_4320_, 2);
v_u_4324_ = lean_ctor_get(v_v_4320_, 3);
v_intModuleInst_4325_ = lean_ctor_get(v_v_4320_, 4);
v_leInst_x3f_4326_ = lean_ctor_get(v_v_4320_, 5);
v_ltInst_x3f_4327_ = lean_ctor_get(v_v_4320_, 6);
v_lawfulOrderLTInst_x3f_4328_ = lean_ctor_get(v_v_4320_, 7);
v_isPreorderInst_x3f_4329_ = lean_ctor_get(v_v_4320_, 8);
v_orderedAddInst_x3f_4330_ = lean_ctor_get(v_v_4320_, 9);
v_isLinearInst_x3f_4331_ = lean_ctor_get(v_v_4320_, 10);
v_noNatDivInst_x3f_4332_ = lean_ctor_get(v_v_4320_, 11);
v_ringInst_x3f_4333_ = lean_ctor_get(v_v_4320_, 12);
v_commRingInst_x3f_4334_ = lean_ctor_get(v_v_4320_, 13);
v_orderedRingInst_x3f_4335_ = lean_ctor_get(v_v_4320_, 14);
v_fieldInst_x3f_4336_ = lean_ctor_get(v_v_4320_, 15);
v_charInst_x3f_4337_ = lean_ctor_get(v_v_4320_, 16);
v_zero_4338_ = lean_ctor_get(v_v_4320_, 17);
v_ofNatZero_4339_ = lean_ctor_get(v_v_4320_, 18);
v_one_x3f_4340_ = lean_ctor_get(v_v_4320_, 19);
v_leFn_x3f_4341_ = lean_ctor_get(v_v_4320_, 20);
v_ltFn_x3f_4342_ = lean_ctor_get(v_v_4320_, 21);
v_addFn_4343_ = lean_ctor_get(v_v_4320_, 22);
v_zsmulFn_4344_ = lean_ctor_get(v_v_4320_, 23);
v_nsmulFn_4345_ = lean_ctor_get(v_v_4320_, 24);
v_zsmulFn_x3f_4346_ = lean_ctor_get(v_v_4320_, 25);
v_nsmulFn_x3f_4347_ = lean_ctor_get(v_v_4320_, 26);
v_homomulFn_x3f_4348_ = lean_ctor_get(v_v_4320_, 27);
v_subFn_4349_ = lean_ctor_get(v_v_4320_, 28);
v_negFn_4350_ = lean_ctor_get(v_v_4320_, 29);
v_vars_4351_ = lean_ctor_get(v_v_4320_, 30);
v_varMap_4352_ = lean_ctor_get(v_v_4320_, 31);
v_lowers_4353_ = lean_ctor_get(v_v_4320_, 32);
v_uppers_4354_ = lean_ctor_get(v_v_4320_, 33);
v_diseqs_4355_ = lean_ctor_get(v_v_4320_, 34);
v_assignment_4356_ = lean_ctor_get(v_v_4320_, 35);
v_caseSplits_4357_ = lean_ctor_get_uint8(v_v_4320_, sizeof(void*)*42);
v_conflict_x3f_4358_ = lean_ctor_get(v_v_4320_, 36);
v_diseqSplits_4359_ = lean_ctor_get(v_v_4320_, 37);
v_elimEqs_4360_ = lean_ctor_get(v_v_4320_, 38);
v_elimStack_4361_ = lean_ctor_get(v_v_4320_, 39);
v_occurs_4362_ = lean_ctor_get(v_v_4320_, 40);
v_ignored_4363_ = lean_ctor_get(v_v_4320_, 41);
v_isSharedCheck_4379_ = !lean_is_exclusive(v_v_4320_);
if (v_isSharedCheck_4379_ == 0)
{
v___x_4365_ = v_v_4320_;
v_isShared_4366_ = v_isSharedCheck_4379_;
goto v_resetjp_4364_;
}
else
{
lean_inc(v_ignored_4363_);
lean_inc(v_occurs_4362_);
lean_inc(v_elimStack_4361_);
lean_inc(v_elimEqs_4360_);
lean_inc(v_diseqSplits_4359_);
lean_inc(v_conflict_x3f_4358_);
lean_inc(v_assignment_4356_);
lean_inc(v_diseqs_4355_);
lean_inc(v_uppers_4354_);
lean_inc(v_lowers_4353_);
lean_inc(v_varMap_4352_);
lean_inc(v_vars_4351_);
lean_inc(v_negFn_4350_);
lean_inc(v_subFn_4349_);
lean_inc(v_homomulFn_x3f_4348_);
lean_inc(v_nsmulFn_x3f_4347_);
lean_inc(v_zsmulFn_x3f_4346_);
lean_inc(v_nsmulFn_4345_);
lean_inc(v_zsmulFn_4344_);
lean_inc(v_addFn_4343_);
lean_inc(v_ltFn_x3f_4342_);
lean_inc(v_leFn_x3f_4341_);
lean_inc(v_one_x3f_4340_);
lean_inc(v_ofNatZero_4339_);
lean_inc(v_zero_4338_);
lean_inc(v_charInst_x3f_4337_);
lean_inc(v_fieldInst_x3f_4336_);
lean_inc(v_orderedRingInst_x3f_4335_);
lean_inc(v_commRingInst_x3f_4334_);
lean_inc(v_ringInst_x3f_4333_);
lean_inc(v_noNatDivInst_x3f_4332_);
lean_inc(v_isLinearInst_x3f_4331_);
lean_inc(v_orderedAddInst_x3f_4330_);
lean_inc(v_isPreorderInst_x3f_4329_);
lean_inc(v_lawfulOrderLTInst_x3f_4328_);
lean_inc(v_ltInst_x3f_4327_);
lean_inc(v_leInst_x3f_4326_);
lean_inc(v_intModuleInst_4325_);
lean_inc(v_u_4324_);
lean_inc(v_type_4323_);
lean_inc(v_ringId_x3f_4322_);
lean_inc(v_id_4321_);
lean_dec(v_v_4320_);
v___x_4365_ = lean_box(0);
v_isShared_4366_ = v_isSharedCheck_4379_;
goto v_resetjp_4364_;
}
v_resetjp_4364_:
{
lean_object* v___x_4367_; lean_object* v_xs_x27_4368_; lean_object* v___x_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; lean_object* v___x_4373_; 
v___x_4367_ = lean_box(0);
v_xs_x27_4368_ = lean_array_fset(v_structs_4307_, v___y_4303_, v___x_4367_);
v___x_4369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4369_, 0, v_snd_4304_);
v___x_4370_ = l_Lean_PersistentArray_set___redArg(v_elimEqs_4360_, v_fst_4305_, v___x_4369_);
v___x_4371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4371_, 0, v_fst_4305_);
lean_ctor_set(v___x_4371_, 1, v_elimStack_4361_);
if (v_isShared_4366_ == 0)
{
lean_ctor_set(v___x_4365_, 39, v___x_4371_);
lean_ctor_set(v___x_4365_, 38, v___x_4370_);
v___x_4373_ = v___x_4365_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v_id_4321_);
lean_ctor_set(v_reuseFailAlloc_4378_, 1, v_ringId_x3f_4322_);
lean_ctor_set(v_reuseFailAlloc_4378_, 2, v_type_4323_);
lean_ctor_set(v_reuseFailAlloc_4378_, 3, v_u_4324_);
lean_ctor_set(v_reuseFailAlloc_4378_, 4, v_intModuleInst_4325_);
lean_ctor_set(v_reuseFailAlloc_4378_, 5, v_leInst_x3f_4326_);
lean_ctor_set(v_reuseFailAlloc_4378_, 6, v_ltInst_x3f_4327_);
lean_ctor_set(v_reuseFailAlloc_4378_, 7, v_lawfulOrderLTInst_x3f_4328_);
lean_ctor_set(v_reuseFailAlloc_4378_, 8, v_isPreorderInst_x3f_4329_);
lean_ctor_set(v_reuseFailAlloc_4378_, 9, v_orderedAddInst_x3f_4330_);
lean_ctor_set(v_reuseFailAlloc_4378_, 10, v_isLinearInst_x3f_4331_);
lean_ctor_set(v_reuseFailAlloc_4378_, 11, v_noNatDivInst_x3f_4332_);
lean_ctor_set(v_reuseFailAlloc_4378_, 12, v_ringInst_x3f_4333_);
lean_ctor_set(v_reuseFailAlloc_4378_, 13, v_commRingInst_x3f_4334_);
lean_ctor_set(v_reuseFailAlloc_4378_, 14, v_orderedRingInst_x3f_4335_);
lean_ctor_set(v_reuseFailAlloc_4378_, 15, v_fieldInst_x3f_4336_);
lean_ctor_set(v_reuseFailAlloc_4378_, 16, v_charInst_x3f_4337_);
lean_ctor_set(v_reuseFailAlloc_4378_, 17, v_zero_4338_);
lean_ctor_set(v_reuseFailAlloc_4378_, 18, v_ofNatZero_4339_);
lean_ctor_set(v_reuseFailAlloc_4378_, 19, v_one_x3f_4340_);
lean_ctor_set(v_reuseFailAlloc_4378_, 20, v_leFn_x3f_4341_);
lean_ctor_set(v_reuseFailAlloc_4378_, 21, v_ltFn_x3f_4342_);
lean_ctor_set(v_reuseFailAlloc_4378_, 22, v_addFn_4343_);
lean_ctor_set(v_reuseFailAlloc_4378_, 23, v_zsmulFn_4344_);
lean_ctor_set(v_reuseFailAlloc_4378_, 24, v_nsmulFn_4345_);
lean_ctor_set(v_reuseFailAlloc_4378_, 25, v_zsmulFn_x3f_4346_);
lean_ctor_set(v_reuseFailAlloc_4378_, 26, v_nsmulFn_x3f_4347_);
lean_ctor_set(v_reuseFailAlloc_4378_, 27, v_homomulFn_x3f_4348_);
lean_ctor_set(v_reuseFailAlloc_4378_, 28, v_subFn_4349_);
lean_ctor_set(v_reuseFailAlloc_4378_, 29, v_negFn_4350_);
lean_ctor_set(v_reuseFailAlloc_4378_, 30, v_vars_4351_);
lean_ctor_set(v_reuseFailAlloc_4378_, 31, v_varMap_4352_);
lean_ctor_set(v_reuseFailAlloc_4378_, 32, v_lowers_4353_);
lean_ctor_set(v_reuseFailAlloc_4378_, 33, v_uppers_4354_);
lean_ctor_set(v_reuseFailAlloc_4378_, 34, v_diseqs_4355_);
lean_ctor_set(v_reuseFailAlloc_4378_, 35, v_assignment_4356_);
lean_ctor_set(v_reuseFailAlloc_4378_, 36, v_conflict_x3f_4358_);
lean_ctor_set(v_reuseFailAlloc_4378_, 37, v_diseqSplits_4359_);
lean_ctor_set(v_reuseFailAlloc_4378_, 38, v___x_4370_);
lean_ctor_set(v_reuseFailAlloc_4378_, 39, v___x_4371_);
lean_ctor_set(v_reuseFailAlloc_4378_, 40, v_occurs_4362_);
lean_ctor_set(v_reuseFailAlloc_4378_, 41, v_ignored_4363_);
lean_ctor_set_uint8(v_reuseFailAlloc_4378_, sizeof(void*)*42, v_caseSplits_4357_);
v___x_4373_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
lean_object* v___x_4374_; lean_object* v___x_4376_; 
v___x_4374_ = lean_array_fset(v_xs_x27_4368_, v___y_4303_, v___x_4373_);
if (v_isShared_4319_ == 0)
{
lean_ctor_set(v___x_4318_, 0, v___x_4374_);
v___x_4376_ = v___x_4318_;
goto v_reusejp_4375_;
}
else
{
lean_object* v_reuseFailAlloc_4377_; 
v_reuseFailAlloc_4377_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_4377_, 0, v___x_4374_);
lean_ctor_set(v_reuseFailAlloc_4377_, 1, v_typeIdOf_4308_);
lean_ctor_set(v_reuseFailAlloc_4377_, 2, v_exprToStructId_4309_);
lean_ctor_set(v_reuseFailAlloc_4377_, 3, v_exprToStructIdEntries_4310_);
lean_ctor_set(v_reuseFailAlloc_4377_, 4, v_forbiddenNatModules_4311_);
lean_ctor_set(v_reuseFailAlloc_4377_, 5, v_natStructs_4312_);
lean_ctor_set(v_reuseFailAlloc_4377_, 6, v_natTypeIdOf_4313_);
lean_ctor_set(v_reuseFailAlloc_4377_, 7, v_exprToNatStructId_4314_);
v___x_4376_ = v_reuseFailAlloc_4377_;
goto v_reusejp_4375_;
}
v_reusejp_4375_:
{
return v___x_4376_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0___boxed(lean_object* v___y_4389_, lean_object* v_snd_4390_, lean_object* v_fst_4391_, lean_object* v_s_4392_){
_start:
{
lean_object* v_res_4393_; 
v_res_4393_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0(v___y_4389_, v_snd_4390_, v_fst_4391_, v_s_4392_);
lean_dec(v___y_4389_);
return v_res_4393_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1(void){
_start:
{
lean_object* v___x_4395_; lean_object* v___x_4396_; 
v___x_4395_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__0));
v___x_4396_ = l_Lean_stringToMessageData(v___x_4395_);
return v___x_4396_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4(void){
_start:
{
lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; 
v___x_4402_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3));
v___x_4403_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_4404_ = l_Lean_Name_append(v___x_4403_, v___x_4402_);
return v___x_4404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(lean_object* v_c_4405_, lean_object* v_a_4406_, lean_object* v_a_4407_, lean_object* v_a_4408_, lean_object* v_a_4409_, lean_object* v_a_4410_, lean_object* v_a_4411_, lean_object* v_a_4412_, lean_object* v_a_4413_, lean_object* v_a_4414_, lean_object* v_a_4415_, lean_object* v_a_4416_){
_start:
{
lean_object* v___y_4422_; lean_object* v___y_4423_; lean_object* v___y_4424_; lean_object* v___y_4425_; lean_object* v___y_4426_; lean_object* v___y_4427_; lean_object* v___y_4428_; lean_object* v___y_4429_; lean_object* v___y_4430_; lean_object* v___y_4431_; lean_object* v___y_4432_; lean_object* v___y_4433_; lean_object* v___y_4434_; lean_object* v___y_4435_; lean_object* v___y_4436_; lean_object* v___y_4437_; lean_object* v___y_4443_; lean_object* v___y_4444_; lean_object* v___y_4445_; lean_object* v___y_4446_; lean_object* v___y_4447_; lean_object* v___y_4448_; lean_object* v___y_4449_; lean_object* v___y_4450_; lean_object* v___y_4451_; lean_object* v___y_4452_; lean_object* v___y_4453_; lean_object* v___y_4454_; lean_object* v___y_4455_; lean_object* v___y_4456_; lean_object* v___y_4457_; lean_object* v___y_4458_; lean_object* v_toCold_4484_; lean_object* v_options_4485_; lean_object* v_inheritedTraceOptions_4486_; uint8_t v_hasTrace_4487_; lean_object* v___y_4489_; lean_object* v___y_4490_; lean_object* v___y_4491_; lean_object* v___y_4492_; lean_object* v___y_4493_; lean_object* v___y_4494_; lean_object* v___y_4495_; lean_object* v___y_4496_; lean_object* v___y_4497_; lean_object* v___y_4498_; lean_object* v___y_4499_; lean_object* v___y_4500_; lean_object* v___y_4501_; lean_object* v___y_4502_; lean_object* v___y_4503_; lean_object* v_options_4504_; lean_object* v_inheritedTraceOptions_4505_; lean_object* v___y_4506_; lean_object* v___y_4523_; lean_object* v___y_4524_; lean_object* v___y_4525_; lean_object* v___y_4526_; lean_object* v___y_4527_; lean_object* v___y_4528_; lean_object* v___y_4529_; lean_object* v___y_4530_; lean_object* v___y_4531_; lean_object* v___y_4532_; lean_object* v___y_4533_; 
v_toCold_4484_ = lean_ctor_get(v_a_4415_, 0);
v_options_4485_ = lean_ctor_get(v_toCold_4484_, 2);
v_inheritedTraceOptions_4486_ = lean_ctor_get(v_toCold_4484_, 11);
v_hasTrace_4487_ = lean_ctor_get_uint8(v_options_4485_, sizeof(void*)*1);
if (v_hasTrace_4487_ == 0)
{
v___y_4523_ = v_a_4406_;
v___y_4524_ = v_a_4407_;
v___y_4525_ = v_a_4408_;
v___y_4526_ = v_a_4409_;
v___y_4527_ = v_a_4410_;
v___y_4528_ = v_a_4411_;
v___y_4529_ = v_a_4412_;
v___y_4530_ = v_a_4413_;
v___y_4531_ = v_a_4414_;
v___y_4532_ = v_a_4415_;
v___y_4533_ = v_a_4416_;
goto v___jp_4522_;
}
else
{
lean_object* v_cls_4631_; lean_object* v___x_4632_; uint8_t v___x_4633_; 
v_cls_4631_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_4632_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7);
v___x_4633_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4486_, v_options_4485_, v___x_4632_);
if (v___x_4633_ == 0)
{
v___y_4523_ = v_a_4406_;
v___y_4524_ = v_a_4407_;
v___y_4525_ = v_a_4408_;
v___y_4526_ = v_a_4409_;
v___y_4527_ = v_a_4410_;
v___y_4528_ = v_a_4411_;
v___y_4529_ = v_a_4412_;
v___y_4530_ = v_a_4413_;
v___y_4531_ = v_a_4414_;
v___y_4532_ = v_a_4415_;
v___y_4533_ = v_a_4416_;
goto v___jp_4522_;
}
else
{
lean_object* v___x_4634_; 
v___x_4634_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_4405_, v_a_4406_, v_a_4407_, v_a_4408_, v_a_4409_, v_a_4410_, v_a_4411_, v_a_4412_, v_a_4413_, v_a_4414_, v_a_4415_, v_a_4416_);
if (lean_obj_tag(v___x_4634_) == 0)
{
lean_object* v_a_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; 
v_a_4635_ = lean_ctor_get(v___x_4634_, 0);
lean_inc(v_a_4635_);
lean_dec_ref_known(v___x_4634_, 1);
v___x_4636_ = l_Lean_MessageData_ofExpr(v_a_4635_);
v___x_4637_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_4631_, v___x_4636_, v_a_4413_, v_a_4414_, v_a_4415_, v_a_4416_);
if (lean_obj_tag(v___x_4637_) == 0)
{
lean_dec_ref_known(v___x_4637_, 1);
v___y_4523_ = v_a_4406_;
v___y_4524_ = v_a_4407_;
v___y_4525_ = v_a_4408_;
v___y_4526_ = v_a_4409_;
v___y_4527_ = v_a_4410_;
v___y_4528_ = v_a_4411_;
v___y_4529_ = v_a_4412_;
v___y_4530_ = v_a_4413_;
v___y_4531_ = v_a_4414_;
v___y_4532_ = v_a_4415_;
v___y_4533_ = v_a_4416_;
goto v___jp_4522_;
}
else
{
lean_dec_ref(v_c_4405_);
return v___x_4637_;
}
}
else
{
lean_object* v_a_4638_; lean_object* v___x_4640_; uint8_t v_isShared_4641_; uint8_t v_isSharedCheck_4645_; 
lean_dec_ref(v_c_4405_);
v_a_4638_ = lean_ctor_get(v___x_4634_, 0);
v_isSharedCheck_4645_ = !lean_is_exclusive(v___x_4634_);
if (v_isSharedCheck_4645_ == 0)
{
v___x_4640_ = v___x_4634_;
v_isShared_4641_ = v_isSharedCheck_4645_;
goto v_resetjp_4639_;
}
else
{
lean_inc(v_a_4638_);
lean_dec(v___x_4634_);
v___x_4640_ = lean_box(0);
v_isShared_4641_ = v_isSharedCheck_4645_;
goto v_resetjp_4639_;
}
v_resetjp_4639_:
{
lean_object* v___x_4643_; 
if (v_isShared_4641_ == 0)
{
v___x_4643_ = v___x_4640_;
goto v_reusejp_4642_;
}
else
{
lean_object* v_reuseFailAlloc_4644_; 
v_reuseFailAlloc_4644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4644_, 0, v_a_4638_);
v___x_4643_ = v_reuseFailAlloc_4644_;
goto v_reusejp_4642_;
}
v_reusejp_4642_:
{
return v___x_4643_;
}
}
}
}
}
v___jp_4418_:
{
lean_object* v___x_4419_; lean_object* v___x_4420_; 
v___x_4419_ = lean_box(0);
v___x_4420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4420_, 0, v___x_4419_);
return v___x_4420_;
}
v___jp_4421_:
{
lean_object* v___f_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; 
lean_inc(v___y_4427_);
v___f_4438_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_4438_, 0, v___y_4427_);
lean_closure_set(v___f_4438_, 1, v___y_4422_);
lean_closure_set(v___f_4438_, 2, v___y_4423_);
v___x_4439_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_4440_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_4439_, v___f_4438_, v___y_4428_);
if (lean_obj_tag(v___x_4440_) == 0)
{
lean_object* v___x_4441_; 
lean_dec_ref_known(v___x_4440_, 1);
v___x_4441_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(v___y_4426_, v___y_4425_, v___y_4424_, v___y_4427_, v___y_4428_, v___y_4429_, v___y_4430_, v___y_4431_, v___y_4432_, v___y_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___y_4437_);
return v___x_4441_;
}
else
{
lean_dec(v___y_4426_);
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
return v___x_4440_;
}
}
v___jp_4442_:
{
lean_object* v___x_4459_; 
v___x_4459_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_);
if (lean_obj_tag(v___x_4459_) == 0)
{
lean_object* v_a_4460_; uint8_t v_caseSplits_4461_; 
v_a_4460_ = lean_ctor_get(v___x_4459_, 0);
lean_inc(v_a_4460_);
lean_dec_ref_known(v___x_4459_, 1);
v_caseSplits_4461_ = lean_ctor_get_uint8(v_a_4460_, sizeof(void*)*42);
lean_dec(v_a_4460_);
if (v_caseSplits_4461_ == 0)
{
lean_object* v___x_4462_; 
v___x_4462_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(v___y_4445_, v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_);
if (lean_obj_tag(v___x_4462_) == 0)
{
lean_object* v_a_4463_; uint8_t v___x_4464_; 
v_a_4463_ = lean_ctor_get(v___x_4462_, 0);
lean_inc(v_a_4463_);
lean_dec_ref_known(v___x_4462_, 1);
v___x_4464_ = lean_unbox(v_a_4463_);
lean_dec(v_a_4463_);
if (v___x_4464_ == 0)
{
v___y_4422_ = v___y_4443_;
v___y_4423_ = v___y_4444_;
v___y_4424_ = v___y_4445_;
v___y_4425_ = v___y_4446_;
v___y_4426_ = v___y_4447_;
v___y_4427_ = v___y_4448_;
v___y_4428_ = v___y_4449_;
v___y_4429_ = v___y_4450_;
v___y_4430_ = v___y_4451_;
v___y_4431_ = v___y_4452_;
v___y_4432_ = v___y_4453_;
v___y_4433_ = v___y_4454_;
v___y_4434_ = v___y_4455_;
v___y_4435_ = v___y_4456_;
v___y_4436_ = v___y_4457_;
v___y_4437_ = v___y_4458_;
goto v___jp_4421_;
}
else
{
lean_object* v___x_4465_; lean_object* v_a_4466_; lean_object* v___x_4467_; 
lean_inc_ref(v___y_4445_);
v___x_4465_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v___y_4445_);
v_a_4466_ = lean_ctor_get(v___x_4465_, 0);
lean_inc(v_a_4466_);
lean_dec_ref(v___x_4465_);
v___x_4467_ = l_Lean_Meta_Grind_Arith_Linear_propagateImpEq(v_a_4466_, v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_);
if (lean_obj_tag(v___x_4467_) == 0)
{
lean_dec_ref_known(v___x_4467_, 1);
v___y_4422_ = v___y_4443_;
v___y_4423_ = v___y_4444_;
v___y_4424_ = v___y_4445_;
v___y_4425_ = v___y_4446_;
v___y_4426_ = v___y_4447_;
v___y_4427_ = v___y_4448_;
v___y_4428_ = v___y_4449_;
v___y_4429_ = v___y_4450_;
v___y_4430_ = v___y_4451_;
v___y_4431_ = v___y_4452_;
v___y_4432_ = v___y_4453_;
v___y_4433_ = v___y_4454_;
v___y_4434_ = v___y_4455_;
v___y_4435_ = v___y_4456_;
v___y_4436_ = v___y_4457_;
v___y_4437_ = v___y_4458_;
goto v___jp_4421_;
}
else
{
lean_dec(v___y_4447_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec(v___y_4444_);
lean_dec_ref(v___y_4443_);
return v___x_4467_;
}
}
}
else
{
lean_object* v_a_4468_; lean_object* v___x_4470_; uint8_t v_isShared_4471_; uint8_t v_isSharedCheck_4475_; 
lean_dec(v___y_4447_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec(v___y_4444_);
lean_dec_ref(v___y_4443_);
v_a_4468_ = lean_ctor_get(v___x_4462_, 0);
v_isSharedCheck_4475_ = !lean_is_exclusive(v___x_4462_);
if (v_isSharedCheck_4475_ == 0)
{
v___x_4470_ = v___x_4462_;
v_isShared_4471_ = v_isSharedCheck_4475_;
goto v_resetjp_4469_;
}
else
{
lean_inc(v_a_4468_);
lean_dec(v___x_4462_);
v___x_4470_ = lean_box(0);
v_isShared_4471_ = v_isSharedCheck_4475_;
goto v_resetjp_4469_;
}
v_resetjp_4469_:
{
lean_object* v___x_4473_; 
if (v_isShared_4471_ == 0)
{
v___x_4473_ = v___x_4470_;
goto v_reusejp_4472_;
}
else
{
lean_object* v_reuseFailAlloc_4474_; 
v_reuseFailAlloc_4474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4474_, 0, v_a_4468_);
v___x_4473_ = v_reuseFailAlloc_4474_;
goto v_reusejp_4472_;
}
v_reusejp_4472_:
{
return v___x_4473_;
}
}
}
}
else
{
v___y_4422_ = v___y_4443_;
v___y_4423_ = v___y_4444_;
v___y_4424_ = v___y_4445_;
v___y_4425_ = v___y_4446_;
v___y_4426_ = v___y_4447_;
v___y_4427_ = v___y_4448_;
v___y_4428_ = v___y_4449_;
v___y_4429_ = v___y_4450_;
v___y_4430_ = v___y_4451_;
v___y_4431_ = v___y_4452_;
v___y_4432_ = v___y_4453_;
v___y_4433_ = v___y_4454_;
v___y_4434_ = v___y_4455_;
v___y_4435_ = v___y_4456_;
v___y_4436_ = v___y_4457_;
v___y_4437_ = v___y_4458_;
goto v___jp_4421_;
}
}
else
{
lean_object* v_a_4476_; lean_object* v___x_4478_; uint8_t v_isShared_4479_; uint8_t v_isSharedCheck_4483_; 
lean_dec(v___y_4447_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec(v___y_4444_);
lean_dec_ref(v___y_4443_);
v_a_4476_ = lean_ctor_get(v___x_4459_, 0);
v_isSharedCheck_4483_ = !lean_is_exclusive(v___x_4459_);
if (v_isSharedCheck_4483_ == 0)
{
v___x_4478_ = v___x_4459_;
v_isShared_4479_ = v_isSharedCheck_4483_;
goto v_resetjp_4477_;
}
else
{
lean_inc(v_a_4476_);
lean_dec(v___x_4459_);
v___x_4478_ = lean_box(0);
v_isShared_4479_ = v_isSharedCheck_4483_;
goto v_resetjp_4477_;
}
v_resetjp_4477_:
{
lean_object* v___x_4481_; 
if (v_isShared_4479_ == 0)
{
v___x_4481_ = v___x_4478_;
goto v_reusejp_4480_;
}
else
{
lean_object* v_reuseFailAlloc_4482_; 
v_reuseFailAlloc_4482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4482_, 0, v_a_4476_);
v___x_4481_ = v_reuseFailAlloc_4482_;
goto v_reusejp_4480_;
}
v_reusejp_4480_:
{
return v___x_4481_;
}
}
}
}
v___jp_4488_:
{
lean_object* v___x_4507_; lean_object* v___x_4508_; uint8_t v___x_4509_; 
v___x_4507_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_4508_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5);
v___x_4509_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4505_, v_options_4504_, v___x_4508_);
if (v___x_4509_ == 0)
{
v___y_4443_ = v___y_4489_;
v___y_4444_ = v___y_4490_;
v___y_4445_ = v___y_4491_;
v___y_4446_ = v___y_4492_;
v___y_4447_ = v___y_4493_;
v___y_4448_ = v___y_4494_;
v___y_4449_ = v___y_4495_;
v___y_4450_ = v___y_4496_;
v___y_4451_ = v___y_4497_;
v___y_4452_ = v___y_4498_;
v___y_4453_ = v___y_4499_;
v___y_4454_ = v___y_4500_;
v___y_4455_ = v___y_4501_;
v___y_4456_ = v___y_4502_;
v___y_4457_ = v___y_4503_;
v___y_4458_ = v___y_4506_;
goto v___jp_4442_;
}
else
{
lean_object* v___x_4510_; 
v___x_4510_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v___y_4491_, v___y_4494_, v___y_4495_, v___y_4496_, v___y_4497_, v___y_4498_, v___y_4499_, v___y_4500_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4506_);
if (lean_obj_tag(v___x_4510_) == 0)
{
lean_object* v_a_4511_; lean_object* v___x_4512_; lean_object* v___x_4513_; 
v_a_4511_ = lean_ctor_get(v___x_4510_, 0);
lean_inc(v_a_4511_);
lean_dec_ref_known(v___x_4510_, 1);
v___x_4512_ = l_Lean_MessageData_ofExpr(v_a_4511_);
v___x_4513_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_4507_, v___x_4512_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4506_);
if (lean_obj_tag(v___x_4513_) == 0)
{
lean_dec_ref_known(v___x_4513_, 1);
v___y_4443_ = v___y_4489_;
v___y_4444_ = v___y_4490_;
v___y_4445_ = v___y_4491_;
v___y_4446_ = v___y_4492_;
v___y_4447_ = v___y_4493_;
v___y_4448_ = v___y_4494_;
v___y_4449_ = v___y_4495_;
v___y_4450_ = v___y_4496_;
v___y_4451_ = v___y_4497_;
v___y_4452_ = v___y_4498_;
v___y_4453_ = v___y_4499_;
v___y_4454_ = v___y_4500_;
v___y_4455_ = v___y_4501_;
v___y_4456_ = v___y_4502_;
v___y_4457_ = v___y_4503_;
v___y_4458_ = v___y_4506_;
goto v___jp_4442_;
}
else
{
lean_dec(v___y_4493_);
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec(v___y_4490_);
lean_dec_ref(v___y_4489_);
return v___x_4513_;
}
}
else
{
lean_object* v_a_4514_; lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4521_; 
lean_dec(v___y_4493_);
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec(v___y_4490_);
lean_dec_ref(v___y_4489_);
v_a_4514_ = lean_ctor_get(v___x_4510_, 0);
v_isSharedCheck_4521_ = !lean_is_exclusive(v___x_4510_);
if (v_isSharedCheck_4521_ == 0)
{
v___x_4516_ = v___x_4510_;
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
else
{
lean_inc(v_a_4514_);
lean_dec(v___x_4510_);
v___x_4516_ = lean_box(0);
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
v_resetjp_4515_:
{
lean_object* v___x_4519_; 
if (v_isShared_4517_ == 0)
{
v___x_4519_ = v___x_4516_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4520_; 
v_reuseFailAlloc_4520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v_a_4514_);
v___x_4519_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
return v___x_4519_;
}
}
}
}
}
v___jp_4522_:
{
lean_object* v___x_4534_; 
lean_inc_ref(v___y_4532_);
v___x_4534_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(v_c_4405_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
if (lean_obj_tag(v___x_4534_) == 0)
{
lean_object* v_a_4535_; lean_object* v_p_4536_; lean_object* v___x_4537_; uint8_t v___x_4538_; 
v_a_4535_ = lean_ctor_get(v___x_4534_, 0);
lean_inc(v_a_4535_);
lean_dec_ref_known(v___x_4534_, 1);
v_p_4536_ = lean_ctor_get(v_a_4535_, 0);
v___x_4537_ = lean_box(0);
v___x_4538_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_p_4536_, v___x_4537_);
if (v___x_4538_ == 0)
{
lean_object* v___x_4539_; 
v___x_4539_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(v_a_4535_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
if (lean_obj_tag(v___x_4539_) == 0)
{
lean_object* v_a_4540_; lean_object* v_snd_4541_; lean_object* v_toCold_4542_; lean_object* v_options_4543_; uint8_t v_hasTrace_4544_; 
v_a_4540_ = lean_ctor_get(v___x_4539_, 0);
lean_inc(v_a_4540_);
lean_dec_ref_known(v___x_4539_, 1);
v_snd_4541_ = lean_ctor_get(v_a_4540_, 1);
lean_inc(v_snd_4541_);
v_toCold_4542_ = lean_ctor_get(v___y_4532_, 0);
v_options_4543_ = lean_ctor_get(v_toCold_4542_, 2);
v_hasTrace_4544_ = lean_ctor_get_uint8(v_options_4543_, sizeof(void*)*1);
if (v_hasTrace_4544_ == 0)
{
lean_object* v_fst_4545_; lean_object* v_fst_4546_; lean_object* v_snd_4547_; 
v_fst_4545_ = lean_ctor_get(v_a_4540_, 0);
lean_inc(v_fst_4545_);
lean_dec(v_a_4540_);
v_fst_4546_ = lean_ctor_get(v_snd_4541_, 0);
lean_inc_n(v_fst_4546_, 2);
v_snd_4547_ = lean_ctor_get(v_snd_4541_, 1);
lean_inc_n(v_snd_4547_, 2);
lean_dec(v_snd_4541_);
v___y_4443_ = v_snd_4547_;
v___y_4444_ = v_fst_4546_;
v___y_4445_ = v_snd_4547_;
v___y_4446_ = v_fst_4546_;
v___y_4447_ = v_fst_4545_;
v___y_4448_ = v___y_4523_;
v___y_4449_ = v___y_4524_;
v___y_4450_ = v___y_4525_;
v___y_4451_ = v___y_4526_;
v___y_4452_ = v___y_4527_;
v___y_4453_ = v___y_4528_;
v___y_4454_ = v___y_4529_;
v___y_4455_ = v___y_4530_;
v___y_4456_ = v___y_4531_;
v___y_4457_ = v___y_4532_;
v___y_4458_ = v___y_4533_;
goto v___jp_4442_;
}
else
{
lean_object* v_fst_4548_; lean_object* v___x_4550_; uint8_t v_isShared_4551_; uint8_t v_isSharedCheck_4594_; 
v_fst_4548_ = lean_ctor_get(v_a_4540_, 0);
v_isSharedCheck_4594_ = !lean_is_exclusive(v_a_4540_);
if (v_isSharedCheck_4594_ == 0)
{
lean_object* v_unused_4595_; 
v_unused_4595_ = lean_ctor_get(v_a_4540_, 1);
lean_dec(v_unused_4595_);
v___x_4550_ = v_a_4540_;
v_isShared_4551_ = v_isSharedCheck_4594_;
goto v_resetjp_4549_;
}
else
{
lean_inc(v_fst_4548_);
lean_dec(v_a_4540_);
v___x_4550_ = lean_box(0);
v_isShared_4551_ = v_isSharedCheck_4594_;
goto v_resetjp_4549_;
}
v_resetjp_4549_:
{
lean_object* v_fst_4552_; lean_object* v_snd_4553_; lean_object* v___x_4555_; uint8_t v_isShared_4556_; uint8_t v_isSharedCheck_4593_; 
v_fst_4552_ = lean_ctor_get(v_snd_4541_, 0);
v_snd_4553_ = lean_ctor_get(v_snd_4541_, 1);
v_isSharedCheck_4593_ = !lean_is_exclusive(v_snd_4541_);
if (v_isSharedCheck_4593_ == 0)
{
v___x_4555_ = v_snd_4541_;
v_isShared_4556_ = v_isSharedCheck_4593_;
goto v_resetjp_4554_;
}
else
{
lean_inc(v_snd_4553_);
lean_inc(v_fst_4552_);
lean_dec(v_snd_4541_);
v___x_4555_ = lean_box(0);
v_isShared_4556_ = v_isSharedCheck_4593_;
goto v_resetjp_4554_;
}
v_resetjp_4554_:
{
lean_object* v_inheritedTraceOptions_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; uint8_t v___x_4560_; 
v_inheritedTraceOptions_4557_ = lean_ctor_get(v_toCold_4542_, 11);
v___x_4558_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_4559_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_4560_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4557_, v_options_4543_, v___x_4559_);
if (v___x_4560_ == 0)
{
lean_del_object(v___x_4555_);
lean_del_object(v___x_4550_);
lean_inc(v_fst_4552_);
lean_inc(v_snd_4553_);
v___y_4489_ = v_snd_4553_;
v___y_4490_ = v_fst_4552_;
v___y_4491_ = v_snd_4553_;
v___y_4492_ = v_fst_4552_;
v___y_4493_ = v_fst_4548_;
v___y_4494_ = v___y_4523_;
v___y_4495_ = v___y_4524_;
v___y_4496_ = v___y_4525_;
v___y_4497_ = v___y_4526_;
v___y_4498_ = v___y_4527_;
v___y_4499_ = v___y_4528_;
v___y_4500_ = v___y_4529_;
v___y_4501_ = v___y_4530_;
v___y_4502_ = v___y_4531_;
v___y_4503_ = v___y_4532_;
v_options_4504_ = v_options_4543_;
v_inheritedTraceOptions_4505_ = v_inheritedTraceOptions_4557_;
v___y_4506_ = v___y_4533_;
goto v___jp_4488_;
}
else
{
lean_object* v___x_4561_; 
v___x_4561_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_4552_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
if (lean_obj_tag(v___x_4561_) == 0)
{
lean_object* v_a_4562_; lean_object* v___x_4563_; 
v_a_4562_ = lean_ctor_get(v___x_4561_, 0);
lean_inc(v_a_4562_);
lean_dec_ref_known(v___x_4561_, 1);
v___x_4563_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_snd_4553_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
if (lean_obj_tag(v___x_4563_) == 0)
{
lean_object* v_a_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4568_; 
v_a_4564_ = lean_ctor_get(v___x_4563_, 0);
lean_inc(v_a_4564_);
lean_dec_ref_known(v___x_4563_, 1);
v___x_4565_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1);
v___x_4566_ = l_Lean_MessageData_ofExpr(v_a_4562_);
if (v_isShared_4556_ == 0)
{
lean_ctor_set_tag(v___x_4555_, 7);
lean_ctor_set(v___x_4555_, 1, v___x_4566_);
lean_ctor_set(v___x_4555_, 0, v___x_4565_);
v___x_4568_ = v___x_4555_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4576_; 
v_reuseFailAlloc_4576_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4576_, 0, v___x_4565_);
lean_ctor_set(v_reuseFailAlloc_4576_, 1, v___x_4566_);
v___x_4568_ = v_reuseFailAlloc_4576_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
lean_object* v___x_4569_; lean_object* v___x_4571_; 
v___x_4569_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
if (v_isShared_4551_ == 0)
{
lean_ctor_set_tag(v___x_4550_, 7);
lean_ctor_set(v___x_4550_, 1, v___x_4569_);
lean_ctor_set(v___x_4550_, 0, v___x_4568_);
v___x_4571_ = v___x_4550_;
goto v_reusejp_4570_;
}
else
{
lean_object* v_reuseFailAlloc_4575_; 
v_reuseFailAlloc_4575_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4575_, 0, v___x_4568_);
lean_ctor_set(v_reuseFailAlloc_4575_, 1, v___x_4569_);
v___x_4571_ = v_reuseFailAlloc_4575_;
goto v_reusejp_4570_;
}
v_reusejp_4570_:
{
lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; 
v___x_4572_ = l_Lean_MessageData_ofExpr(v_a_4564_);
v___x_4573_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4573_, 0, v___x_4571_);
lean_ctor_set(v___x_4573_, 1, v___x_4572_);
v___x_4574_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_4558_, v___x_4573_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
if (lean_obj_tag(v___x_4574_) == 0)
{
lean_dec_ref_known(v___x_4574_, 1);
lean_inc(v_fst_4552_);
lean_inc(v_snd_4553_);
v___y_4489_ = v_snd_4553_;
v___y_4490_ = v_fst_4552_;
v___y_4491_ = v_snd_4553_;
v___y_4492_ = v_fst_4552_;
v___y_4493_ = v_fst_4548_;
v___y_4494_ = v___y_4523_;
v___y_4495_ = v___y_4524_;
v___y_4496_ = v___y_4525_;
v___y_4497_ = v___y_4526_;
v___y_4498_ = v___y_4527_;
v___y_4499_ = v___y_4528_;
v___y_4500_ = v___y_4529_;
v___y_4501_ = v___y_4530_;
v___y_4502_ = v___y_4531_;
v___y_4503_ = v___y_4532_;
v_options_4504_ = v_options_4543_;
v_inheritedTraceOptions_4505_ = v_inheritedTraceOptions_4557_;
v___y_4506_ = v___y_4533_;
goto v___jp_4488_;
}
else
{
lean_dec(v_snd_4553_);
lean_dec(v_fst_4552_);
lean_dec(v_fst_4548_);
return v___x_4574_;
}
}
}
}
else
{
lean_object* v_a_4577_; lean_object* v___x_4579_; uint8_t v_isShared_4580_; uint8_t v_isSharedCheck_4584_; 
lean_dec(v_a_4562_);
lean_del_object(v___x_4555_);
lean_dec(v_snd_4553_);
lean_dec(v_fst_4552_);
lean_del_object(v___x_4550_);
lean_dec(v_fst_4548_);
v_a_4577_ = lean_ctor_get(v___x_4563_, 0);
v_isSharedCheck_4584_ = !lean_is_exclusive(v___x_4563_);
if (v_isSharedCheck_4584_ == 0)
{
v___x_4579_ = v___x_4563_;
v_isShared_4580_ = v_isSharedCheck_4584_;
goto v_resetjp_4578_;
}
else
{
lean_inc(v_a_4577_);
lean_dec(v___x_4563_);
v___x_4579_ = lean_box(0);
v_isShared_4580_ = v_isSharedCheck_4584_;
goto v_resetjp_4578_;
}
v_resetjp_4578_:
{
lean_object* v___x_4582_; 
if (v_isShared_4580_ == 0)
{
v___x_4582_ = v___x_4579_;
goto v_reusejp_4581_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v_a_4577_);
v___x_4582_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4581_;
}
v_reusejp_4581_:
{
return v___x_4582_;
}
}
}
}
else
{
lean_object* v_a_4585_; lean_object* v___x_4587_; uint8_t v_isShared_4588_; uint8_t v_isSharedCheck_4592_; 
lean_del_object(v___x_4555_);
lean_dec(v_snd_4553_);
lean_dec(v_fst_4552_);
lean_del_object(v___x_4550_);
lean_dec(v_fst_4548_);
v_a_4585_ = lean_ctor_get(v___x_4561_, 0);
v_isSharedCheck_4592_ = !lean_is_exclusive(v___x_4561_);
if (v_isSharedCheck_4592_ == 0)
{
v___x_4587_ = v___x_4561_;
v_isShared_4588_ = v_isSharedCheck_4592_;
goto v_resetjp_4586_;
}
else
{
lean_inc(v_a_4585_);
lean_dec(v___x_4561_);
v___x_4587_ = lean_box(0);
v_isShared_4588_ = v_isSharedCheck_4592_;
goto v_resetjp_4586_;
}
v_resetjp_4586_:
{
lean_object* v___x_4590_; 
if (v_isShared_4588_ == 0)
{
v___x_4590_ = v___x_4587_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v_a_4585_);
v___x_4590_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
return v___x_4590_;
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
lean_object* v_a_4596_; lean_object* v___x_4598_; uint8_t v_isShared_4599_; uint8_t v_isSharedCheck_4603_; 
v_a_4596_ = lean_ctor_get(v___x_4539_, 0);
v_isSharedCheck_4603_ = !lean_is_exclusive(v___x_4539_);
if (v_isSharedCheck_4603_ == 0)
{
v___x_4598_ = v___x_4539_;
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
else
{
lean_inc(v_a_4596_);
lean_dec(v___x_4539_);
v___x_4598_ = lean_box(0);
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
v_resetjp_4597_:
{
lean_object* v___x_4601_; 
if (v_isShared_4599_ == 0)
{
v___x_4601_ = v___x_4598_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v_a_4596_);
v___x_4601_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
return v___x_4601_;
}
}
}
}
else
{
lean_object* v_toCold_4604_; lean_object* v_options_4605_; uint8_t v_hasTrace_4606_; 
v_toCold_4604_ = lean_ctor_get(v___y_4532_, 0);
v_options_4605_ = lean_ctor_get(v_toCold_4604_, 2);
v_hasTrace_4606_ = lean_ctor_get_uint8(v_options_4605_, sizeof(void*)*1);
if (v_hasTrace_4606_ == 0)
{
lean_dec(v_a_4535_);
goto v___jp_4418_;
}
else
{
lean_object* v_inheritedTraceOptions_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; uint8_t v___x_4610_; 
v_inheritedTraceOptions_4607_ = lean_ctor_get(v_toCold_4604_, 11);
v___x_4608_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3));
v___x_4609_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4);
v___x_4610_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4607_, v_options_4605_, v___x_4609_);
if (v___x_4610_ == 0)
{
lean_dec(v_a_4535_);
goto v___jp_4418_;
}
else
{
lean_object* v___x_4611_; 
v___x_4611_ = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_a_4535_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
lean_dec(v_a_4535_);
if (lean_obj_tag(v___x_4611_) == 0)
{
lean_object* v_a_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; 
v_a_4612_ = lean_ctor_get(v___x_4611_, 0);
lean_inc(v_a_4612_);
lean_dec_ref_known(v___x_4611_, 1);
v___x_4613_ = l_Lean_MessageData_ofExpr(v_a_4612_);
v___x_4614_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_4608_, v___x_4613_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
if (lean_obj_tag(v___x_4614_) == 0)
{
lean_dec_ref_known(v___x_4614_, 1);
goto v___jp_4418_;
}
else
{
return v___x_4614_;
}
}
else
{
lean_object* v_a_4615_; lean_object* v___x_4617_; uint8_t v_isShared_4618_; uint8_t v_isSharedCheck_4622_; 
v_a_4615_ = lean_ctor_get(v___x_4611_, 0);
v_isSharedCheck_4622_ = !lean_is_exclusive(v___x_4611_);
if (v_isSharedCheck_4622_ == 0)
{
v___x_4617_ = v___x_4611_;
v_isShared_4618_ = v_isSharedCheck_4622_;
goto v_resetjp_4616_;
}
else
{
lean_inc(v_a_4615_);
lean_dec(v___x_4611_);
v___x_4617_ = lean_box(0);
v_isShared_4618_ = v_isSharedCheck_4622_;
goto v_resetjp_4616_;
}
v_resetjp_4616_:
{
lean_object* v___x_4620_; 
if (v_isShared_4618_ == 0)
{
v___x_4620_ = v___x_4617_;
goto v_reusejp_4619_;
}
else
{
lean_object* v_reuseFailAlloc_4621_; 
v_reuseFailAlloc_4621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4621_, 0, v_a_4615_);
v___x_4620_ = v_reuseFailAlloc_4621_;
goto v_reusejp_4619_;
}
v_reusejp_4619_:
{
return v___x_4620_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4623_; lean_object* v___x_4625_; uint8_t v_isShared_4626_; uint8_t v_isSharedCheck_4630_; 
v_a_4623_ = lean_ctor_get(v___x_4534_, 0);
v_isSharedCheck_4630_ = !lean_is_exclusive(v___x_4534_);
if (v_isSharedCheck_4630_ == 0)
{
v___x_4625_ = v___x_4534_;
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
else
{
lean_inc(v_a_4623_);
lean_dec(v___x_4534_);
v___x_4625_ = lean_box(0);
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
v_resetjp_4624_:
{
lean_object* v___x_4628_; 
if (v_isShared_4626_ == 0)
{
v___x_4628_ = v___x_4625_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4629_; 
v_reuseFailAlloc_4629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4629_, 0, v_a_4623_);
v___x_4628_ = v_reuseFailAlloc_4629_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
return v___x_4628_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___boxed(lean_object* v_c_4646_, lean_object* v_a_4647_, lean_object* v_a_4648_, lean_object* v_a_4649_, lean_object* v_a_4650_, lean_object* v_a_4651_, lean_object* v_a_4652_, lean_object* v_a_4653_, lean_object* v_a_4654_, lean_object* v_a_4655_, lean_object* v_a_4656_, lean_object* v_a_4657_, lean_object* v_a_4658_){
_start:
{
lean_object* v_res_4659_; 
v_res_4659_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v_c_4646_, v_a_4647_, v_a_4648_, v_a_4649_, v_a_4650_, v_a_4651_, v_a_4652_, v_a_4653_, v_a_4654_, v_a_4655_, v_a_4656_, v_a_4657_);
lean_dec(v_a_4657_);
lean_dec_ref(v_a_4656_);
lean_dec(v_a_4655_);
lean_dec_ref(v_a_4654_);
lean_dec(v_a_4653_);
lean_dec_ref(v_a_4652_);
lean_dec(v_a_4651_);
lean_dec_ref(v_a_4650_);
lean_dec(v_a_4649_);
lean_dec(v_a_4648_);
lean_dec(v_a_4647_);
return v_res_4659_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2(void){
_start:
{
lean_object* v_cls_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; 
v_cls_4664_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1));
v___x_4665_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_4666_ = l_Lean_Name_append(v___x_4665_, v_cls_4664_);
return v___x_4666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(lean_object* v_a_4667_, lean_object* v_b_4668_, lean_object* v_a_4669_, lean_object* v_a_4670_, lean_object* v_a_4671_, lean_object* v_a_4672_){
_start:
{
lean_object* v_toCold_4677_; lean_object* v_options_4678_; uint8_t v_hasTrace_4679_; 
v_toCold_4677_ = lean_ctor_get(v_a_4671_, 0);
v_options_4678_ = lean_ctor_get(v_toCold_4677_, 2);
v_hasTrace_4679_ = lean_ctor_get_uint8(v_options_4678_, sizeof(void*)*1);
if (v_hasTrace_4679_ == 0)
{
lean_dec_ref(v_b_4668_);
lean_dec_ref(v_a_4667_);
goto v___jp_4674_;
}
else
{
lean_object* v_inheritedTraceOptions_4680_; lean_object* v_cls_4681_; lean_object* v___x_4682_; uint8_t v___x_4683_; 
v_inheritedTraceOptions_4680_ = lean_ctor_get(v_toCold_4677_, 11);
v_cls_4681_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1));
v___x_4682_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2);
v___x_4683_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4680_, v_options_4678_, v___x_4682_);
if (v___x_4683_ == 0)
{
lean_dec_ref(v_b_4668_);
lean_dec_ref(v_a_4667_);
goto v___jp_4674_;
}
else
{
lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; 
v___x_4684_ = l_Lean_MessageData_ofExpr(v_a_4667_);
v___x_4685_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_4686_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4686_, 0, v___x_4684_);
lean_ctor_set(v___x_4686_, 1, v___x_4685_);
v___x_4687_ = l_Lean_MessageData_ofExpr(v_b_4668_);
v___x_4688_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4688_, 0, v___x_4686_);
lean_ctor_set(v___x_4688_, 1, v___x_4687_);
v___x_4689_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_4681_, v___x_4688_, v_a_4669_, v_a_4670_, v_a_4671_, v_a_4672_);
return v___x_4689_;
}
}
v___jp_4674_:
{
lean_object* v___x_4675_; lean_object* v___x_4676_; 
v___x_4675_ = lean_box(0);
v___x_4676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4676_, 0, v___x_4675_);
return v___x_4676_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___boxed(lean_object* v_a_4690_, lean_object* v_b_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_, lean_object* v_a_4696_){
_start:
{
lean_object* v_res_4697_; 
v_res_4697_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_4690_, v_b_4691_, v_a_4692_, v_a_4693_, v_a_4694_, v_a_4695_);
lean_dec(v_a_4695_);
lean_dec_ref(v_a_4694_);
lean_dec(v_a_4693_);
lean_dec_ref(v_a_4692_);
return v_res_4697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(lean_object* v_a_4698_, lean_object* v_b_4699_, lean_object* v_a_4700_, lean_object* v_a_4701_, lean_object* v_a_4702_, lean_object* v_a_4703_, lean_object* v_a_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_, lean_object* v_a_4709_, lean_object* v_a_4710_){
_start:
{
lean_object* v___x_4712_; 
v___x_4712_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_4698_, v_b_4699_, v_a_4707_, v_a_4708_, v_a_4709_, v_a_4710_);
return v___x_4712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___boxed(lean_object* v_a_4713_, lean_object* v_b_4714_, lean_object* v_a_4715_, lean_object* v_a_4716_, lean_object* v_a_4717_, lean_object* v_a_4718_, lean_object* v_a_4719_, lean_object* v_a_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_){
_start:
{
lean_object* v_res_4727_; 
v_res_4727_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(v_a_4713_, v_b_4714_, v_a_4715_, v_a_4716_, v_a_4717_, v_a_4718_, v_a_4719_, v_a_4720_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_, v_a_4725_);
lean_dec(v_a_4725_);
lean_dec_ref(v_a_4724_);
lean_dec(v_a_4723_);
lean_dec_ref(v_a_4722_);
lean_dec(v_a_4721_);
lean_dec_ref(v_a_4720_);
lean_dec(v_a_4719_);
lean_dec_ref(v_a_4718_);
lean_dec(v_a_4717_);
lean_dec(v_a_4716_);
lean_dec(v_a_4715_);
return v_res_4727_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(lean_object* v_a_4728_, lean_object* v_b_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_, lean_object* v_a_4732_, lean_object* v_a_4733_, lean_object* v_a_4734_, lean_object* v_a_4735_, lean_object* v_a_4736_, lean_object* v_a_4737_, lean_object* v_a_4738_, lean_object* v_a_4739_, lean_object* v_a_4740_){
_start:
{
uint8_t v___x_4742_; lean_object* v___x_4743_; 
v___x_4742_ = 0;
lean_inc_ref(v_a_4728_);
v___x_4743_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_4728_, v___x_4742_, v_a_4730_, v_a_4731_, v_a_4732_, v_a_4733_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_);
if (lean_obj_tag(v___x_4743_) == 0)
{
lean_object* v_a_4744_; lean_object* v___x_4746_; uint8_t v_isShared_4747_; uint8_t v_isSharedCheck_4783_; 
v_a_4744_ = lean_ctor_get(v___x_4743_, 0);
v_isSharedCheck_4783_ = !lean_is_exclusive(v___x_4743_);
if (v_isSharedCheck_4783_ == 0)
{
v___x_4746_ = v___x_4743_;
v_isShared_4747_ = v_isSharedCheck_4783_;
goto v_resetjp_4745_;
}
else
{
lean_inc(v_a_4744_);
lean_dec(v___x_4743_);
v___x_4746_ = lean_box(0);
v_isShared_4747_ = v_isSharedCheck_4783_;
goto v_resetjp_4745_;
}
v_resetjp_4745_:
{
if (lean_obj_tag(v_a_4744_) == 0)
{
lean_object* v___x_4748_; lean_object* v___x_4750_; 
lean_dec_ref(v_b_4729_);
lean_dec_ref(v_a_4728_);
v___x_4748_ = lean_box(0);
if (v_isShared_4747_ == 0)
{
lean_ctor_set(v___x_4746_, 0, v___x_4748_);
v___x_4750_ = v___x_4746_;
goto v_reusejp_4749_;
}
else
{
lean_object* v_reuseFailAlloc_4751_; 
v_reuseFailAlloc_4751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4751_, 0, v___x_4748_);
v___x_4750_ = v_reuseFailAlloc_4751_;
goto v_reusejp_4749_;
}
v_reusejp_4749_:
{
return v___x_4750_;
}
}
else
{
lean_object* v_val_4752_; lean_object* v___x_4753_; 
lean_del_object(v___x_4746_);
v_val_4752_ = lean_ctor_get(v_a_4744_, 0);
lean_inc(v_val_4752_);
lean_dec_ref_known(v_a_4744_, 1);
lean_inc_ref(v_b_4729_);
v___x_4753_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_4729_, v___x_4742_, v_a_4730_, v_a_4731_, v_a_4732_, v_a_4733_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_);
if (lean_obj_tag(v___x_4753_) == 0)
{
lean_object* v_a_4754_; lean_object* v___x_4756_; uint8_t v_isShared_4757_; uint8_t v_isSharedCheck_4774_; 
v_a_4754_ = lean_ctor_get(v___x_4753_, 0);
v_isSharedCheck_4774_ = !lean_is_exclusive(v___x_4753_);
if (v_isSharedCheck_4774_ == 0)
{
v___x_4756_ = v___x_4753_;
v_isShared_4757_ = v_isSharedCheck_4774_;
goto v_resetjp_4755_;
}
else
{
lean_inc(v_a_4754_);
lean_dec(v___x_4753_);
v___x_4756_ = lean_box(0);
v_isShared_4757_ = v_isSharedCheck_4774_;
goto v_resetjp_4755_;
}
v_resetjp_4755_:
{
if (lean_obj_tag(v_a_4754_) == 0)
{
lean_object* v___x_4758_; lean_object* v___x_4760_; 
lean_dec(v_val_4752_);
lean_dec_ref(v_b_4729_);
lean_dec_ref(v_a_4728_);
v___x_4758_ = lean_box(0);
if (v_isShared_4757_ == 0)
{
lean_ctor_set(v___x_4756_, 0, v___x_4758_);
v___x_4760_ = v___x_4756_;
goto v_reusejp_4759_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v___x_4758_);
v___x_4760_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4759_;
}
v_reusejp_4759_:
{
return v___x_4760_;
}
}
else
{
lean_object* v_val_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; uint8_t v___x_4766_; 
v_val_4762_ = lean_ctor_get(v_a_4754_, 0);
lean_inc_n(v_val_4762_, 2);
lean_dec_ref_known(v_a_4754_, 1);
lean_inc(v_val_4752_);
v___x_4763_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_4763_, 0, v_val_4752_);
lean_ctor_set(v___x_4763_, 1, v_val_4762_);
v___x_4764_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4763_);
v___x_4765_ = lean_box(0);
v___x_4766_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4764_, v___x_4765_);
if (v___x_4766_ == 0)
{
lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; 
lean_del_object(v___x_4756_);
v___x_4767_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4767_, 0, v_a_4728_);
lean_ctor_set(v___x_4767_, 1, v_b_4729_);
lean_ctor_set(v___x_4767_, 2, v_val_4752_);
lean_ctor_set(v___x_4767_, 3, v_val_4762_);
v___x_4768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4768_, 0, v___x_4764_);
lean_ctor_set(v___x_4768_, 1, v___x_4767_);
v___x_4769_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v___x_4768_, v_a_4730_, v_a_4731_, v_a_4732_, v_a_4733_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_);
return v___x_4769_;
}
else
{
lean_object* v___x_4770_; lean_object* v___x_4772_; 
lean_dec(v___x_4764_);
lean_dec(v_val_4762_);
lean_dec(v_val_4752_);
lean_dec_ref(v_b_4729_);
lean_dec_ref(v_a_4728_);
v___x_4770_ = lean_box(0);
if (v_isShared_4757_ == 0)
{
lean_ctor_set(v___x_4756_, 0, v___x_4770_);
v___x_4772_ = v___x_4756_;
goto v_reusejp_4771_;
}
else
{
lean_object* v_reuseFailAlloc_4773_; 
v_reuseFailAlloc_4773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4773_, 0, v___x_4770_);
v___x_4772_ = v_reuseFailAlloc_4773_;
goto v_reusejp_4771_;
}
v_reusejp_4771_:
{
return v___x_4772_;
}
}
}
}
}
else
{
lean_object* v_a_4775_; lean_object* v___x_4777_; uint8_t v_isShared_4778_; uint8_t v_isSharedCheck_4782_; 
lean_dec(v_val_4752_);
lean_dec_ref(v_b_4729_);
lean_dec_ref(v_a_4728_);
v_a_4775_ = lean_ctor_get(v___x_4753_, 0);
v_isSharedCheck_4782_ = !lean_is_exclusive(v___x_4753_);
if (v_isSharedCheck_4782_ == 0)
{
v___x_4777_ = v___x_4753_;
v_isShared_4778_ = v_isSharedCheck_4782_;
goto v_resetjp_4776_;
}
else
{
lean_inc(v_a_4775_);
lean_dec(v___x_4753_);
v___x_4777_ = lean_box(0);
v_isShared_4778_ = v_isSharedCheck_4782_;
goto v_resetjp_4776_;
}
v_resetjp_4776_:
{
lean_object* v___x_4780_; 
if (v_isShared_4778_ == 0)
{
v___x_4780_ = v___x_4777_;
goto v_reusejp_4779_;
}
else
{
lean_object* v_reuseFailAlloc_4781_; 
v_reuseFailAlloc_4781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4781_, 0, v_a_4775_);
v___x_4780_ = v_reuseFailAlloc_4781_;
goto v_reusejp_4779_;
}
v_reusejp_4779_:
{
return v___x_4780_;
}
}
}
}
}
}
else
{
lean_object* v_a_4784_; lean_object* v___x_4786_; uint8_t v_isShared_4787_; uint8_t v_isSharedCheck_4791_; 
lean_dec_ref(v_b_4729_);
lean_dec_ref(v_a_4728_);
v_a_4784_ = lean_ctor_get(v___x_4743_, 0);
v_isSharedCheck_4791_ = !lean_is_exclusive(v___x_4743_);
if (v_isSharedCheck_4791_ == 0)
{
v___x_4786_ = v___x_4743_;
v_isShared_4787_ = v_isSharedCheck_4791_;
goto v_resetjp_4785_;
}
else
{
lean_inc(v_a_4784_);
lean_dec(v___x_4743_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq___boxed(lean_object* v_a_4792_, lean_object* v_b_4793_, lean_object* v_a_4794_, lean_object* v_a_4795_, lean_object* v_a_4796_, lean_object* v_a_4797_, lean_object* v_a_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_, lean_object* v_a_4804_, lean_object* v_a_4805_){
_start:
{
lean_object* v_res_4806_; 
v_res_4806_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(v_a_4792_, v_b_4793_, v_a_4794_, v_a_4795_, v_a_4796_, v_a_4797_, v_a_4798_, v_a_4799_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_, v_a_4804_);
lean_dec(v_a_4804_);
lean_dec_ref(v_a_4803_);
lean_dec(v_a_4802_);
lean_dec_ref(v_a_4801_);
lean_dec(v_a_4800_);
lean_dec_ref(v_a_4799_);
lean_dec(v_a_4798_);
lean_dec_ref(v_a_4797_);
lean_dec(v_a_4796_);
lean_dec(v_a_4795_);
lean_dec(v_a_4794_);
return v_res_4806_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(lean_object* v_a_4807_, lean_object* v_b_4808_, lean_object* v_a_4809_, lean_object* v_a_4810_, lean_object* v_a_4811_, lean_object* v_a_4812_, lean_object* v_a_4813_, lean_object* v_a_4814_, lean_object* v_a_4815_, lean_object* v_a_4816_, lean_object* v_a_4817_, lean_object* v_a_4818_, lean_object* v_a_4819_){
_start:
{
lean_object* v___x_4821_; 
v___x_4821_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_4809_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_);
if (lean_obj_tag(v___x_4821_) == 0)
{
lean_object* v_a_4822_; lean_object* v___x_4823_; 
v_a_4822_ = lean_ctor_get(v___x_4821_, 0);
lean_inc(v_a_4822_);
lean_dec_ref_known(v___x_4821_, 1);
lean_inc_ref(v_a_4807_);
v___x_4823_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_4807_, v_a_4809_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_);
if (lean_obj_tag(v___x_4823_) == 0)
{
lean_object* v_a_4824_; lean_object* v_fst_4825_; lean_object* v___x_4826_; 
v_a_4824_ = lean_ctor_get(v___x_4823_, 0);
lean_inc(v_a_4824_);
lean_dec_ref_known(v___x_4823_, 1);
v_fst_4825_ = lean_ctor_get(v_a_4824_, 0);
lean_inc(v_fst_4825_);
lean_dec(v_a_4824_);
lean_inc_ref(v_b_4808_);
v___x_4826_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_4808_, v_a_4809_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_);
if (lean_obj_tag(v___x_4826_) == 0)
{
lean_object* v_a_4827_; lean_object* v_fst_4828_; lean_object* v___x_4830_; uint8_t v_isShared_4831_; uint8_t v_isSharedCheck_4891_; 
v_a_4827_ = lean_ctor_get(v___x_4826_, 0);
lean_inc(v_a_4827_);
lean_dec_ref_known(v___x_4826_, 1);
v_fst_4828_ = lean_ctor_get(v_a_4827_, 0);
v_isSharedCheck_4891_ = !lean_is_exclusive(v_a_4827_);
if (v_isSharedCheck_4891_ == 0)
{
lean_object* v_unused_4892_; 
v_unused_4892_ = lean_ctor_get(v_a_4827_, 1);
lean_dec(v_unused_4892_);
v___x_4830_ = v_a_4827_;
v_isShared_4831_ = v_isSharedCheck_4891_;
goto v_resetjp_4829_;
}
else
{
lean_inc(v_fst_4828_);
lean_dec(v_a_4827_);
v___x_4830_ = lean_box(0);
v_isShared_4831_ = v_isSharedCheck_4891_;
goto v_resetjp_4829_;
}
v_resetjp_4829_:
{
lean_object* v_id_4832_; lean_object* v_structId_4833_; uint8_t v___x_4834_; lean_object* v___x_4835_; 
v_id_4832_ = lean_ctor_get(v_a_4822_, 0);
lean_inc(v_id_4832_);
v_structId_4833_ = lean_ctor_get(v_a_4822_, 1);
lean_inc(v_structId_4833_);
lean_dec(v_a_4822_);
v___x_4834_ = 0;
v___x_4835_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4825_, v___x_4834_, v_structId_4833_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_);
if (lean_obj_tag(v___x_4835_) == 0)
{
lean_object* v_a_4836_; lean_object* v___x_4838_; uint8_t v_isShared_4839_; uint8_t v_isSharedCheck_4882_; 
v_a_4836_ = lean_ctor_get(v___x_4835_, 0);
v_isSharedCheck_4882_ = !lean_is_exclusive(v___x_4835_);
if (v_isSharedCheck_4882_ == 0)
{
v___x_4838_ = v___x_4835_;
v_isShared_4839_ = v_isSharedCheck_4882_;
goto v_resetjp_4837_;
}
else
{
lean_inc(v_a_4836_);
lean_dec(v___x_4835_);
v___x_4838_ = lean_box(0);
v_isShared_4839_ = v_isSharedCheck_4882_;
goto v_resetjp_4837_;
}
v_resetjp_4837_:
{
if (lean_obj_tag(v_a_4836_) == 0)
{
lean_object* v___x_4840_; lean_object* v___x_4842_; 
lean_dec(v_structId_4833_);
lean_dec(v_id_4832_);
lean_del_object(v___x_4830_);
lean_dec(v_fst_4828_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v___x_4840_ = lean_box(0);
if (v_isShared_4839_ == 0)
{
lean_ctor_set(v___x_4838_, 0, v___x_4840_);
v___x_4842_ = v___x_4838_;
goto v_reusejp_4841_;
}
else
{
lean_object* v_reuseFailAlloc_4843_; 
v_reuseFailAlloc_4843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4843_, 0, v___x_4840_);
v___x_4842_ = v_reuseFailAlloc_4843_;
goto v_reusejp_4841_;
}
v_reusejp_4841_:
{
return v___x_4842_;
}
}
else
{
lean_object* v_val_4844_; lean_object* v___x_4845_; 
lean_del_object(v___x_4838_);
v_val_4844_ = lean_ctor_get(v_a_4836_, 0);
lean_inc(v_val_4844_);
lean_dec_ref_known(v_a_4836_, 1);
v___x_4845_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4828_, v___x_4834_, v_structId_4833_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_);
if (lean_obj_tag(v___x_4845_) == 0)
{
lean_object* v_a_4846_; lean_object* v___x_4848_; uint8_t v_isShared_4849_; uint8_t v_isSharedCheck_4873_; 
v_a_4846_ = lean_ctor_get(v___x_4845_, 0);
v_isSharedCheck_4873_ = !lean_is_exclusive(v___x_4845_);
if (v_isSharedCheck_4873_ == 0)
{
v___x_4848_ = v___x_4845_;
v_isShared_4849_ = v_isSharedCheck_4873_;
goto v_resetjp_4847_;
}
else
{
lean_inc(v_a_4846_);
lean_dec(v___x_4845_);
v___x_4848_ = lean_box(0);
v_isShared_4849_ = v_isSharedCheck_4873_;
goto v_resetjp_4847_;
}
v_resetjp_4847_:
{
if (lean_obj_tag(v_a_4846_) == 0)
{
lean_object* v___x_4850_; lean_object* v___x_4852_; 
lean_dec(v_val_4844_);
lean_dec(v_structId_4833_);
lean_dec(v_id_4832_);
lean_del_object(v___x_4830_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v___x_4850_ = lean_box(0);
if (v_isShared_4849_ == 0)
{
lean_ctor_set(v___x_4848_, 0, v___x_4850_);
v___x_4852_ = v___x_4848_;
goto v_reusejp_4851_;
}
else
{
lean_object* v_reuseFailAlloc_4853_; 
v_reuseFailAlloc_4853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4853_, 0, v___x_4850_);
v___x_4852_ = v_reuseFailAlloc_4853_;
goto v_reusejp_4851_;
}
v_reusejp_4851_:
{
return v___x_4852_;
}
}
else
{
lean_object* v_val_4854_; lean_object* v___x_4856_; 
v_val_4854_ = lean_ctor_get(v_a_4846_, 0);
lean_inc_n(v_val_4854_, 2);
lean_dec_ref_known(v_a_4846_, 1);
lean_inc(v_val_4844_);
if (v_isShared_4831_ == 0)
{
lean_ctor_set_tag(v___x_4830_, 3);
lean_ctor_set(v___x_4830_, 1, v_val_4854_);
lean_ctor_set(v___x_4830_, 0, v_val_4844_);
v___x_4856_ = v___x_4830_;
goto v_reusejp_4855_;
}
else
{
lean_object* v_reuseFailAlloc_4872_; 
v_reuseFailAlloc_4872_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4872_, 0, v_val_4844_);
lean_ctor_set(v_reuseFailAlloc_4872_, 1, v_val_4854_);
v___x_4856_ = v_reuseFailAlloc_4872_;
goto v_reusejp_4855_;
}
v_reusejp_4855_:
{
lean_object* v___x_4857_; lean_object* v___x_4858_; uint8_t v___x_4859_; 
v___x_4857_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4856_);
v___x_4858_ = lean_box(0);
v___x_4859_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4857_, v___x_4858_);
if (v___x_4859_ == 0)
{
lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; 
lean_del_object(v___x_4848_);
lean_inc(v_val_4854_);
lean_inc(v_val_4844_);
lean_inc(v_id_4832_);
lean_inc_ref(v_b_4808_);
lean_inc_ref(v_a_4807_);
v___x_4860_ = lean_alloc_ctor(11, 5, 0);
lean_ctor_set(v___x_4860_, 0, v_a_4807_);
lean_ctor_set(v___x_4860_, 1, v_b_4808_);
lean_ctor_set(v___x_4860_, 2, v_id_4832_);
lean_ctor_set(v___x_4860_, 3, v_val_4844_);
lean_ctor_set(v___x_4860_, 4, v_val_4854_);
lean_inc(v___x_4857_);
v___x_4861_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4861_, 0, v___x_4857_);
lean_ctor_set(v___x_4861_, 1, v___x_4860_);
lean_ctor_set_uint8(v___x_4861_, sizeof(void*)*2, v___x_4834_);
v___x_4862_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_4861_, v_structId_4833_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_);
if (lean_obj_tag(v___x_4862_) == 0)
{
lean_object* v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; 
lean_dec_ref_known(v___x_4862_, 1);
v___x_4863_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_4864_ = l_Lean_Grind_Linarith_Poly_mul(v___x_4857_, v___x_4863_);
v___x_4865_ = lean_alloc_ctor(11, 5, 0);
lean_ctor_set(v___x_4865_, 0, v_b_4808_);
lean_ctor_set(v___x_4865_, 1, v_a_4807_);
lean_ctor_set(v___x_4865_, 2, v_id_4832_);
lean_ctor_set(v___x_4865_, 3, v_val_4854_);
lean_ctor_set(v___x_4865_, 4, v_val_4844_);
v___x_4866_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4866_, 0, v___x_4864_);
lean_ctor_set(v___x_4866_, 1, v___x_4865_);
lean_ctor_set_uint8(v___x_4866_, sizeof(void*)*2, v___x_4834_);
v___x_4867_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_4866_, v_structId_4833_, v_a_4810_, v_a_4811_, v_a_4812_, v_a_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_);
lean_dec(v_structId_4833_);
return v___x_4867_;
}
else
{
lean_dec(v___x_4857_);
lean_dec(v_val_4854_);
lean_dec(v_val_4844_);
lean_dec(v_structId_4833_);
lean_dec(v_id_4832_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
return v___x_4862_;
}
}
else
{
lean_object* v___x_4868_; lean_object* v___x_4870_; 
lean_dec(v___x_4857_);
lean_dec(v_val_4854_);
lean_dec(v_val_4844_);
lean_dec(v_structId_4833_);
lean_dec(v_id_4832_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v___x_4868_ = lean_box(0);
if (v_isShared_4849_ == 0)
{
lean_ctor_set(v___x_4848_, 0, v___x_4868_);
v___x_4870_ = v___x_4848_;
goto v_reusejp_4869_;
}
else
{
lean_object* v_reuseFailAlloc_4871_; 
v_reuseFailAlloc_4871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4871_, 0, v___x_4868_);
v___x_4870_ = v_reuseFailAlloc_4871_;
goto v_reusejp_4869_;
}
v_reusejp_4869_:
{
return v___x_4870_;
}
}
}
}
}
}
else
{
lean_object* v_a_4874_; lean_object* v___x_4876_; uint8_t v_isShared_4877_; uint8_t v_isSharedCheck_4881_; 
lean_dec(v_val_4844_);
lean_dec(v_structId_4833_);
lean_dec(v_id_4832_);
lean_del_object(v___x_4830_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v_a_4874_ = lean_ctor_get(v___x_4845_, 0);
v_isSharedCheck_4881_ = !lean_is_exclusive(v___x_4845_);
if (v_isSharedCheck_4881_ == 0)
{
v___x_4876_ = v___x_4845_;
v_isShared_4877_ = v_isSharedCheck_4881_;
goto v_resetjp_4875_;
}
else
{
lean_inc(v_a_4874_);
lean_dec(v___x_4845_);
v___x_4876_ = lean_box(0);
v_isShared_4877_ = v_isSharedCheck_4881_;
goto v_resetjp_4875_;
}
v_resetjp_4875_:
{
lean_object* v___x_4879_; 
if (v_isShared_4877_ == 0)
{
v___x_4879_ = v___x_4876_;
goto v_reusejp_4878_;
}
else
{
lean_object* v_reuseFailAlloc_4880_; 
v_reuseFailAlloc_4880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4880_, 0, v_a_4874_);
v___x_4879_ = v_reuseFailAlloc_4880_;
goto v_reusejp_4878_;
}
v_reusejp_4878_:
{
return v___x_4879_;
}
}
}
}
}
}
else
{
lean_object* v_a_4883_; lean_object* v___x_4885_; uint8_t v_isShared_4886_; uint8_t v_isSharedCheck_4890_; 
lean_dec(v_structId_4833_);
lean_dec(v_id_4832_);
lean_del_object(v___x_4830_);
lean_dec(v_fst_4828_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v_a_4883_ = lean_ctor_get(v___x_4835_, 0);
v_isSharedCheck_4890_ = !lean_is_exclusive(v___x_4835_);
if (v_isSharedCheck_4890_ == 0)
{
v___x_4885_ = v___x_4835_;
v_isShared_4886_ = v_isSharedCheck_4890_;
goto v_resetjp_4884_;
}
else
{
lean_inc(v_a_4883_);
lean_dec(v___x_4835_);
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
}
else
{
lean_object* v_a_4893_; lean_object* v___x_4895_; uint8_t v_isShared_4896_; uint8_t v_isSharedCheck_4900_; 
lean_dec(v_fst_4825_);
lean_dec(v_a_4822_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v_a_4893_ = lean_ctor_get(v___x_4826_, 0);
v_isSharedCheck_4900_ = !lean_is_exclusive(v___x_4826_);
if (v_isSharedCheck_4900_ == 0)
{
v___x_4895_ = v___x_4826_;
v_isShared_4896_ = v_isSharedCheck_4900_;
goto v_resetjp_4894_;
}
else
{
lean_inc(v_a_4893_);
lean_dec(v___x_4826_);
v___x_4895_ = lean_box(0);
v_isShared_4896_ = v_isSharedCheck_4900_;
goto v_resetjp_4894_;
}
v_resetjp_4894_:
{
lean_object* v___x_4898_; 
if (v_isShared_4896_ == 0)
{
v___x_4898_ = v___x_4895_;
goto v_reusejp_4897_;
}
else
{
lean_object* v_reuseFailAlloc_4899_; 
v_reuseFailAlloc_4899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4899_, 0, v_a_4893_);
v___x_4898_ = v_reuseFailAlloc_4899_;
goto v_reusejp_4897_;
}
v_reusejp_4897_:
{
return v___x_4898_;
}
}
}
}
else
{
lean_object* v_a_4901_; lean_object* v___x_4903_; uint8_t v_isShared_4904_; uint8_t v_isSharedCheck_4908_; 
lean_dec(v_a_4822_);
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v_a_4901_ = lean_ctor_get(v___x_4823_, 0);
v_isSharedCheck_4908_ = !lean_is_exclusive(v___x_4823_);
if (v_isSharedCheck_4908_ == 0)
{
v___x_4903_ = v___x_4823_;
v_isShared_4904_ = v_isSharedCheck_4908_;
goto v_resetjp_4902_;
}
else
{
lean_inc(v_a_4901_);
lean_dec(v___x_4823_);
v___x_4903_ = lean_box(0);
v_isShared_4904_ = v_isSharedCheck_4908_;
goto v_resetjp_4902_;
}
v_resetjp_4902_:
{
lean_object* v___x_4906_; 
if (v_isShared_4904_ == 0)
{
v___x_4906_ = v___x_4903_;
goto v_reusejp_4905_;
}
else
{
lean_object* v_reuseFailAlloc_4907_; 
v_reuseFailAlloc_4907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4907_, 0, v_a_4901_);
v___x_4906_ = v_reuseFailAlloc_4907_;
goto v_reusejp_4905_;
}
v_reusejp_4905_:
{
return v___x_4906_;
}
}
}
}
else
{
lean_object* v_a_4909_; lean_object* v___x_4911_; uint8_t v_isShared_4912_; uint8_t v_isSharedCheck_4916_; 
lean_dec_ref(v_b_4808_);
lean_dec_ref(v_a_4807_);
v_a_4909_ = lean_ctor_get(v___x_4821_, 0);
v_isSharedCheck_4916_ = !lean_is_exclusive(v___x_4821_);
if (v_isSharedCheck_4916_ == 0)
{
v___x_4911_ = v___x_4821_;
v_isShared_4912_ = v_isSharedCheck_4916_;
goto v_resetjp_4910_;
}
else
{
lean_inc(v_a_4909_);
lean_dec(v___x_4821_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27___boxed(lean_object* v_a_4917_, lean_object* v_b_4918_, lean_object* v_a_4919_, lean_object* v_a_4920_, lean_object* v_a_4921_, lean_object* v_a_4922_, lean_object* v_a_4923_, lean_object* v_a_4924_, lean_object* v_a_4925_, lean_object* v_a_4926_, lean_object* v_a_4927_, lean_object* v_a_4928_, lean_object* v_a_4929_, lean_object* v_a_4930_){
_start:
{
lean_object* v_res_4931_; 
v_res_4931_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(v_a_4917_, v_b_4918_, v_a_4919_, v_a_4920_, v_a_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_);
lean_dec(v_a_4929_);
lean_dec_ref(v_a_4928_);
lean_dec(v_a_4927_);
lean_dec_ref(v_a_4926_);
lean_dec(v_a_4925_);
lean_dec_ref(v_a_4924_);
lean_dec(v_a_4923_);
lean_dec_ref(v_a_4922_);
lean_dec(v_a_4921_);
lean_dec(v_a_4920_);
lean_dec(v_a_4919_);
return v_res_4931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(lean_object* v_a_4932_, lean_object* v_b_4933_, lean_object* v_a_4934_, lean_object* v_a_4935_, lean_object* v_a_4936_, lean_object* v_a_4937_, lean_object* v_a_4938_, lean_object* v_a_4939_, lean_object* v_a_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_, lean_object* v_a_4944_){
_start:
{
lean_object* v___x_4946_; 
v___x_4946_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_4934_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_);
if (lean_obj_tag(v___x_4946_) == 0)
{
lean_object* v_a_4947_; lean_object* v___x_4948_; 
v_a_4947_ = lean_ctor_get(v___x_4946_, 0);
lean_inc(v_a_4947_);
lean_dec_ref_known(v___x_4946_, 1);
lean_inc_ref(v_a_4932_);
v___x_4948_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_4932_, v_a_4934_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_);
if (lean_obj_tag(v___x_4948_) == 0)
{
lean_object* v_a_4949_; lean_object* v_fst_4950_; lean_object* v___x_4952_; uint8_t v_isShared_4953_; uint8_t v_isSharedCheck_5026_; 
v_a_4949_ = lean_ctor_get(v___x_4948_, 0);
lean_inc(v_a_4949_);
lean_dec_ref_known(v___x_4948_, 1);
v_fst_4950_ = lean_ctor_get(v_a_4949_, 0);
v_isSharedCheck_5026_ = !lean_is_exclusive(v_a_4949_);
if (v_isSharedCheck_5026_ == 0)
{
lean_object* v_unused_5027_; 
v_unused_5027_ = lean_ctor_get(v_a_4949_, 1);
lean_dec(v_unused_5027_);
v___x_4952_ = v_a_4949_;
v_isShared_4953_ = v_isSharedCheck_5026_;
goto v_resetjp_4951_;
}
else
{
lean_inc(v_fst_4950_);
lean_dec(v_a_4949_);
v___x_4952_ = lean_box(0);
v_isShared_4953_ = v_isSharedCheck_5026_;
goto v_resetjp_4951_;
}
v_resetjp_4951_:
{
lean_object* v___x_4954_; 
lean_inc_ref(v_b_4933_);
v___x_4954_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_4933_, v_a_4934_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_);
if (lean_obj_tag(v___x_4954_) == 0)
{
lean_object* v_a_4955_; lean_object* v_fst_4956_; lean_object* v___x_4958_; uint8_t v_isShared_4959_; uint8_t v_isSharedCheck_5016_; 
v_a_4955_ = lean_ctor_get(v___x_4954_, 0);
lean_inc(v_a_4955_);
lean_dec_ref_known(v___x_4954_, 1);
v_fst_4956_ = lean_ctor_get(v_a_4955_, 0);
v_isSharedCheck_5016_ = !lean_is_exclusive(v_a_4955_);
if (v_isSharedCheck_5016_ == 0)
{
lean_object* v_unused_5017_; 
v_unused_5017_ = lean_ctor_get(v_a_4955_, 1);
lean_dec(v_unused_5017_);
v___x_4958_ = v_a_4955_;
v_isShared_4959_ = v_isSharedCheck_5016_;
goto v_resetjp_4957_;
}
else
{
lean_inc(v_fst_4956_);
lean_dec(v_a_4955_);
v___x_4958_ = lean_box(0);
v_isShared_4959_ = v_isSharedCheck_5016_;
goto v_resetjp_4957_;
}
v_resetjp_4957_:
{
lean_object* v_id_4960_; lean_object* v_structId_4961_; uint8_t v___x_4962_; lean_object* v___x_4963_; 
v_id_4960_ = lean_ctor_get(v_a_4947_, 0);
lean_inc(v_id_4960_);
v_structId_4961_ = lean_ctor_get(v_a_4947_, 1);
lean_inc(v_structId_4961_);
lean_dec(v_a_4947_);
v___x_4962_ = 0;
v___x_4963_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4950_, v___x_4962_, v_structId_4961_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_);
if (lean_obj_tag(v___x_4963_) == 0)
{
lean_object* v_a_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_5007_; 
v_a_4964_ = lean_ctor_get(v___x_4963_, 0);
v_isSharedCheck_5007_ = !lean_is_exclusive(v___x_4963_);
if (v_isSharedCheck_5007_ == 0)
{
v___x_4966_ = v___x_4963_;
v_isShared_4967_ = v_isSharedCheck_5007_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_a_4964_);
lean_dec(v___x_4963_);
v___x_4966_ = lean_box(0);
v_isShared_4967_ = v_isSharedCheck_5007_;
goto v_resetjp_4965_;
}
v_resetjp_4965_:
{
if (lean_obj_tag(v_a_4964_) == 0)
{
lean_object* v___x_4968_; lean_object* v___x_4970_; 
lean_dec(v_structId_4961_);
lean_dec(v_id_4960_);
lean_del_object(v___x_4958_);
lean_dec(v_fst_4956_);
lean_del_object(v___x_4952_);
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v___x_4968_ = lean_box(0);
if (v_isShared_4967_ == 0)
{
lean_ctor_set(v___x_4966_, 0, v___x_4968_);
v___x_4970_ = v___x_4966_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_4971_; 
v_reuseFailAlloc_4971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4971_, 0, v___x_4968_);
v___x_4970_ = v_reuseFailAlloc_4971_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
return v___x_4970_;
}
}
else
{
lean_object* v_val_4972_; lean_object* v___x_4973_; 
lean_del_object(v___x_4966_);
v_val_4972_ = lean_ctor_get(v_a_4964_, 0);
lean_inc(v_val_4972_);
lean_dec_ref_known(v_a_4964_, 1);
v___x_4973_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4956_, v___x_4962_, v_structId_4961_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_);
if (lean_obj_tag(v___x_4973_) == 0)
{
lean_object* v_a_4974_; lean_object* v___x_4976_; uint8_t v_isShared_4977_; uint8_t v_isSharedCheck_4998_; 
v_a_4974_ = lean_ctor_get(v___x_4973_, 0);
v_isSharedCheck_4998_ = !lean_is_exclusive(v___x_4973_);
if (v_isSharedCheck_4998_ == 0)
{
v___x_4976_ = v___x_4973_;
v_isShared_4977_ = v_isSharedCheck_4998_;
goto v_resetjp_4975_;
}
else
{
lean_inc(v_a_4974_);
lean_dec(v___x_4973_);
v___x_4976_ = lean_box(0);
v_isShared_4977_ = v_isSharedCheck_4998_;
goto v_resetjp_4975_;
}
v_resetjp_4975_:
{
if (lean_obj_tag(v_a_4974_) == 0)
{
lean_object* v___x_4978_; lean_object* v___x_4980_; 
lean_dec(v_val_4972_);
lean_dec(v_structId_4961_);
lean_dec(v_id_4960_);
lean_del_object(v___x_4958_);
lean_del_object(v___x_4952_);
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v___x_4978_ = lean_box(0);
if (v_isShared_4977_ == 0)
{
lean_ctor_set(v___x_4976_, 0, v___x_4978_);
v___x_4980_ = v___x_4976_;
goto v_reusejp_4979_;
}
else
{
lean_object* v_reuseFailAlloc_4981_; 
v_reuseFailAlloc_4981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4981_, 0, v___x_4978_);
v___x_4980_ = v_reuseFailAlloc_4981_;
goto v_reusejp_4979_;
}
v_reusejp_4979_:
{
return v___x_4980_;
}
}
else
{
lean_object* v_val_4982_; lean_object* v___x_4984_; 
v_val_4982_ = lean_ctor_get(v_a_4974_, 0);
lean_inc_n(v_val_4982_, 2);
lean_dec_ref_known(v_a_4974_, 1);
lean_inc(v_val_4972_);
if (v_isShared_4959_ == 0)
{
lean_ctor_set_tag(v___x_4958_, 3);
lean_ctor_set(v___x_4958_, 1, v_val_4982_);
lean_ctor_set(v___x_4958_, 0, v_val_4972_);
v___x_4984_ = v___x_4958_;
goto v_reusejp_4983_;
}
else
{
lean_object* v_reuseFailAlloc_4997_; 
v_reuseFailAlloc_4997_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4997_, 0, v_val_4972_);
lean_ctor_set(v_reuseFailAlloc_4997_, 1, v_val_4982_);
v___x_4984_ = v_reuseFailAlloc_4997_;
goto v_reusejp_4983_;
}
v_reusejp_4983_:
{
lean_object* v___x_4985_; lean_object* v___x_4986_; uint8_t v___x_4987_; 
v___x_4985_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4984_);
v___x_4986_ = lean_box(0);
v___x_4987_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4985_, v___x_4986_);
if (v___x_4987_ == 0)
{
lean_object* v___x_4988_; lean_object* v___x_4990_; 
lean_del_object(v___x_4976_);
v___x_4988_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_4988_, 0, v_a_4932_);
lean_ctor_set(v___x_4988_, 1, v_b_4933_);
lean_ctor_set(v___x_4988_, 2, v_id_4960_);
lean_ctor_set(v___x_4988_, 3, v_val_4972_);
lean_ctor_set(v___x_4988_, 4, v_val_4982_);
if (v_isShared_4953_ == 0)
{
lean_ctor_set(v___x_4952_, 1, v___x_4988_);
lean_ctor_set(v___x_4952_, 0, v___x_4985_);
v___x_4990_ = v___x_4952_;
goto v_reusejp_4989_;
}
else
{
lean_object* v_reuseFailAlloc_4992_; 
v_reuseFailAlloc_4992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4992_, 0, v___x_4985_);
lean_ctor_set(v_reuseFailAlloc_4992_, 1, v___x_4988_);
v___x_4990_ = v_reuseFailAlloc_4992_;
goto v_reusejp_4989_;
}
v_reusejp_4989_:
{
lean_object* v___x_4991_; 
v___x_4991_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v___x_4990_, v_structId_4961_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_);
lean_dec(v_structId_4961_);
return v___x_4991_;
}
}
else
{
lean_object* v___x_4993_; lean_object* v___x_4995_; 
lean_dec(v___x_4985_);
lean_dec(v_val_4982_);
lean_dec(v_val_4972_);
lean_dec(v_structId_4961_);
lean_dec(v_id_4960_);
lean_del_object(v___x_4952_);
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v___x_4993_ = lean_box(0);
if (v_isShared_4977_ == 0)
{
lean_ctor_set(v___x_4976_, 0, v___x_4993_);
v___x_4995_ = v___x_4976_;
goto v_reusejp_4994_;
}
else
{
lean_object* v_reuseFailAlloc_4996_; 
v_reuseFailAlloc_4996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4996_, 0, v___x_4993_);
v___x_4995_ = v_reuseFailAlloc_4996_;
goto v_reusejp_4994_;
}
v_reusejp_4994_:
{
return v___x_4995_;
}
}
}
}
}
}
else
{
lean_object* v_a_4999_; lean_object* v___x_5001_; uint8_t v_isShared_5002_; uint8_t v_isSharedCheck_5006_; 
lean_dec(v_val_4972_);
lean_dec(v_structId_4961_);
lean_dec(v_id_4960_);
lean_del_object(v___x_4958_);
lean_del_object(v___x_4952_);
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v_a_4999_ = lean_ctor_get(v___x_4973_, 0);
v_isSharedCheck_5006_ = !lean_is_exclusive(v___x_4973_);
if (v_isSharedCheck_5006_ == 0)
{
v___x_5001_ = v___x_4973_;
v_isShared_5002_ = v_isSharedCheck_5006_;
goto v_resetjp_5000_;
}
else
{
lean_inc(v_a_4999_);
lean_dec(v___x_4973_);
v___x_5001_ = lean_box(0);
v_isShared_5002_ = v_isSharedCheck_5006_;
goto v_resetjp_5000_;
}
v_resetjp_5000_:
{
lean_object* v___x_5004_; 
if (v_isShared_5002_ == 0)
{
v___x_5004_ = v___x_5001_;
goto v_reusejp_5003_;
}
else
{
lean_object* v_reuseFailAlloc_5005_; 
v_reuseFailAlloc_5005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5005_, 0, v_a_4999_);
v___x_5004_ = v_reuseFailAlloc_5005_;
goto v_reusejp_5003_;
}
v_reusejp_5003_:
{
return v___x_5004_;
}
}
}
}
}
}
else
{
lean_object* v_a_5008_; lean_object* v___x_5010_; uint8_t v_isShared_5011_; uint8_t v_isSharedCheck_5015_; 
lean_dec(v_structId_4961_);
lean_dec(v_id_4960_);
lean_del_object(v___x_4958_);
lean_dec(v_fst_4956_);
lean_del_object(v___x_4952_);
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v_a_5008_ = lean_ctor_get(v___x_4963_, 0);
v_isSharedCheck_5015_ = !lean_is_exclusive(v___x_4963_);
if (v_isSharedCheck_5015_ == 0)
{
v___x_5010_ = v___x_4963_;
v_isShared_5011_ = v_isSharedCheck_5015_;
goto v_resetjp_5009_;
}
else
{
lean_inc(v_a_5008_);
lean_dec(v___x_4963_);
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
}
else
{
lean_object* v_a_5018_; lean_object* v___x_5020_; uint8_t v_isShared_5021_; uint8_t v_isSharedCheck_5025_; 
lean_del_object(v___x_4952_);
lean_dec(v_fst_4950_);
lean_dec(v_a_4947_);
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v_a_5018_ = lean_ctor_get(v___x_4954_, 0);
v_isSharedCheck_5025_ = !lean_is_exclusive(v___x_4954_);
if (v_isSharedCheck_5025_ == 0)
{
v___x_5020_ = v___x_4954_;
v_isShared_5021_ = v_isSharedCheck_5025_;
goto v_resetjp_5019_;
}
else
{
lean_inc(v_a_5018_);
lean_dec(v___x_4954_);
v___x_5020_ = lean_box(0);
v_isShared_5021_ = v_isSharedCheck_5025_;
goto v_resetjp_5019_;
}
v_resetjp_5019_:
{
lean_object* v___x_5023_; 
if (v_isShared_5021_ == 0)
{
v___x_5023_ = v___x_5020_;
goto v_reusejp_5022_;
}
else
{
lean_object* v_reuseFailAlloc_5024_; 
v_reuseFailAlloc_5024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5024_, 0, v_a_5018_);
v___x_5023_ = v_reuseFailAlloc_5024_;
goto v_reusejp_5022_;
}
v_reusejp_5022_:
{
return v___x_5023_;
}
}
}
}
}
else
{
lean_object* v_a_5028_; lean_object* v___x_5030_; uint8_t v_isShared_5031_; uint8_t v_isSharedCheck_5035_; 
lean_dec(v_a_4947_);
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v_a_5028_ = lean_ctor_get(v___x_4948_, 0);
v_isSharedCheck_5035_ = !lean_is_exclusive(v___x_4948_);
if (v_isSharedCheck_5035_ == 0)
{
v___x_5030_ = v___x_4948_;
v_isShared_5031_ = v_isSharedCheck_5035_;
goto v_resetjp_5029_;
}
else
{
lean_inc(v_a_5028_);
lean_dec(v___x_4948_);
v___x_5030_ = lean_box(0);
v_isShared_5031_ = v_isSharedCheck_5035_;
goto v_resetjp_5029_;
}
v_resetjp_5029_:
{
lean_object* v___x_5033_; 
if (v_isShared_5031_ == 0)
{
v___x_5033_ = v___x_5030_;
goto v_reusejp_5032_;
}
else
{
lean_object* v_reuseFailAlloc_5034_; 
v_reuseFailAlloc_5034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5034_, 0, v_a_5028_);
v___x_5033_ = v_reuseFailAlloc_5034_;
goto v_reusejp_5032_;
}
v_reusejp_5032_:
{
return v___x_5033_;
}
}
}
}
else
{
lean_object* v_a_5036_; lean_object* v___x_5038_; uint8_t v_isShared_5039_; uint8_t v_isSharedCheck_5043_; 
lean_dec_ref(v_b_4933_);
lean_dec_ref(v_a_4932_);
v_a_5036_ = lean_ctor_get(v___x_4946_, 0);
v_isSharedCheck_5043_ = !lean_is_exclusive(v___x_4946_);
if (v_isSharedCheck_5043_ == 0)
{
v___x_5038_ = v___x_4946_;
v_isShared_5039_ = v_isSharedCheck_5043_;
goto v_resetjp_5037_;
}
else
{
lean_inc(v_a_5036_);
lean_dec(v___x_4946_);
v___x_5038_ = lean_box(0);
v_isShared_5039_ = v_isSharedCheck_5043_;
goto v_resetjp_5037_;
}
v_resetjp_5037_:
{
lean_object* v___x_5041_; 
if (v_isShared_5039_ == 0)
{
v___x_5041_ = v___x_5038_;
goto v_reusejp_5040_;
}
else
{
lean_object* v_reuseFailAlloc_5042_; 
v_reuseFailAlloc_5042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5042_, 0, v_a_5036_);
v___x_5041_ = v_reuseFailAlloc_5042_;
goto v_reusejp_5040_;
}
v_reusejp_5040_:
{
return v___x_5041_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq___boxed(lean_object* v_a_5044_, lean_object* v_b_5045_, lean_object* v_a_5046_, lean_object* v_a_5047_, lean_object* v_a_5048_, lean_object* v_a_5049_, lean_object* v_a_5050_, lean_object* v_a_5051_, lean_object* v_a_5052_, lean_object* v_a_5053_, lean_object* v_a_5054_, lean_object* v_a_5055_, lean_object* v_a_5056_, lean_object* v_a_5057_){
_start:
{
lean_object* v_res_5058_; 
v_res_5058_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(v_a_5044_, v_b_5045_, v_a_5046_, v_a_5047_, v_a_5048_, v_a_5049_, v_a_5050_, v_a_5051_, v_a_5052_, v_a_5053_, v_a_5054_, v_a_5055_, v_a_5056_);
lean_dec(v_a_5056_);
lean_dec_ref(v_a_5055_);
lean_dec(v_a_5054_);
lean_dec_ref(v_a_5053_);
lean_dec(v_a_5052_);
lean_dec_ref(v_a_5051_);
lean_dec(v_a_5050_);
lean_dec_ref(v_a_5049_);
lean_dec(v_a_5048_);
lean_dec(v_a_5047_);
lean_dec(v_a_5046_);
return v_res_5058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq(lean_object* v_a_5059_, lean_object* v_b_5060_, lean_object* v_a_5061_, lean_object* v_a_5062_, lean_object* v_a_5063_, lean_object* v_a_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_){
_start:
{
size_t v___x_5072_; size_t v___x_5073_; uint8_t v___x_5074_; 
v___x_5072_ = lean_ptr_addr(v_a_5059_);
v___x_5073_ = lean_ptr_addr(v_b_5060_);
v___x_5074_ = lean_usize_dec_eq(v___x_5072_, v___x_5073_);
if (v___x_5074_ == 0)
{
lean_object* v___x_5075_; 
v___x_5075_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_5059_, v_b_5060_, v_a_5061_, v_a_5069_);
if (lean_obj_tag(v___x_5075_) == 0)
{
lean_object* v_a_5076_; 
v_a_5076_ = lean_ctor_get(v___x_5075_, 0);
lean_inc(v_a_5076_);
lean_dec_ref_known(v___x_5075_, 1);
if (lean_obj_tag(v_a_5076_) == 0)
{
lean_object* v___x_5077_; 
v___x_5077_ = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_5059_, v_b_5060_, v_a_5061_, v_a_5069_);
if (lean_obj_tag(v___x_5077_) == 0)
{
lean_object* v_a_5078_; lean_object* v___x_5080_; uint8_t v_isShared_5081_; uint8_t v_isSharedCheck_5100_; 
v_a_5078_ = lean_ctor_get(v___x_5077_, 0);
v_isSharedCheck_5100_ = !lean_is_exclusive(v___x_5077_);
if (v_isSharedCheck_5100_ == 0)
{
v___x_5080_ = v___x_5077_;
v_isShared_5081_ = v_isSharedCheck_5100_;
goto v_resetjp_5079_;
}
else
{
lean_inc(v_a_5078_);
lean_dec(v___x_5077_);
v___x_5080_ = lean_box(0);
v_isShared_5081_ = v_isSharedCheck_5100_;
goto v_resetjp_5079_;
}
v_resetjp_5079_:
{
if (lean_obj_tag(v_a_5078_) == 0)
{
lean_object* v___x_5082_; lean_object* v___x_5084_; 
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v___x_5082_ = lean_box(0);
if (v_isShared_5081_ == 0)
{
lean_ctor_set(v___x_5080_, 0, v___x_5082_);
v___x_5084_ = v___x_5080_;
goto v_reusejp_5083_;
}
else
{
lean_object* v_reuseFailAlloc_5085_; 
v_reuseFailAlloc_5085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5085_, 0, v___x_5082_);
v___x_5084_ = v_reuseFailAlloc_5085_;
goto v_reusejp_5083_;
}
v_reusejp_5083_:
{
return v___x_5084_;
}
}
else
{
lean_object* v_val_5086_; lean_object* v___x_5087_; 
lean_del_object(v___x_5080_);
v_val_5086_ = lean_ctor_get(v_a_5078_, 0);
lean_inc(v_val_5086_);
lean_dec_ref_known(v_a_5078_, 1);
v___x_5087_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_val_5086_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
if (lean_obj_tag(v___x_5087_) == 0)
{
lean_object* v_a_5088_; lean_object* v_orderedAddInst_x3f_5089_; 
v_a_5088_ = lean_ctor_get(v___x_5087_, 0);
lean_inc(v_a_5088_);
lean_dec_ref_known(v___x_5087_, 1);
v_orderedAddInst_x3f_5089_ = lean_ctor_get(v_a_5088_, 9);
lean_inc(v_orderedAddInst_x3f_5089_);
lean_dec(v_a_5088_);
if (lean_obj_tag(v_orderedAddInst_x3f_5089_) == 0)
{
lean_object* v___x_5090_; 
v___x_5090_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(v_a_5059_, v_b_5060_, v_val_5086_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
lean_dec(v_val_5086_);
return v___x_5090_;
}
else
{
lean_object* v___x_5091_; 
lean_dec_ref_known(v_orderedAddInst_x3f_5089_, 1);
v___x_5091_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(v_a_5059_, v_b_5060_, v_val_5086_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
lean_dec(v_val_5086_);
return v___x_5091_;
}
}
else
{
lean_object* v_a_5092_; lean_object* v___x_5094_; uint8_t v_isShared_5095_; uint8_t v_isSharedCheck_5099_; 
lean_dec(v_val_5086_);
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v_a_5092_ = lean_ctor_get(v___x_5087_, 0);
v_isSharedCheck_5099_ = !lean_is_exclusive(v___x_5087_);
if (v_isSharedCheck_5099_ == 0)
{
v___x_5094_ = v___x_5087_;
v_isShared_5095_ = v_isSharedCheck_5099_;
goto v_resetjp_5093_;
}
else
{
lean_inc(v_a_5092_);
lean_dec(v___x_5087_);
v___x_5094_ = lean_box(0);
v_isShared_5095_ = v_isSharedCheck_5099_;
goto v_resetjp_5093_;
}
v_resetjp_5093_:
{
lean_object* v___x_5097_; 
if (v_isShared_5095_ == 0)
{
v___x_5097_ = v___x_5094_;
goto v_reusejp_5096_;
}
else
{
lean_object* v_reuseFailAlloc_5098_; 
v_reuseFailAlloc_5098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5098_, 0, v_a_5092_);
v___x_5097_ = v_reuseFailAlloc_5098_;
goto v_reusejp_5096_;
}
v_reusejp_5096_:
{
return v___x_5097_;
}
}
}
}
}
}
else
{
lean_object* v_a_5101_; lean_object* v___x_5103_; uint8_t v_isShared_5104_; uint8_t v_isSharedCheck_5108_; 
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v_a_5101_ = lean_ctor_get(v___x_5077_, 0);
v_isSharedCheck_5108_ = !lean_is_exclusive(v___x_5077_);
if (v_isSharedCheck_5108_ == 0)
{
v___x_5103_ = v___x_5077_;
v_isShared_5104_ = v_isSharedCheck_5108_;
goto v_resetjp_5102_;
}
else
{
lean_inc(v_a_5101_);
lean_dec(v___x_5077_);
v___x_5103_ = lean_box(0);
v_isShared_5104_ = v_isSharedCheck_5108_;
goto v_resetjp_5102_;
}
v_resetjp_5102_:
{
lean_object* v___x_5106_; 
if (v_isShared_5104_ == 0)
{
v___x_5106_ = v___x_5103_;
goto v_reusejp_5105_;
}
else
{
lean_object* v_reuseFailAlloc_5107_; 
v_reuseFailAlloc_5107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5107_, 0, v_a_5101_);
v___x_5106_ = v_reuseFailAlloc_5107_;
goto v_reusejp_5105_;
}
v_reusejp_5105_:
{
return v___x_5106_;
}
}
}
}
else
{
lean_object* v_val_5109_; lean_object* v___x_5110_; 
v_val_5109_ = lean_ctor_get(v_a_5076_, 0);
lean_inc(v_val_5109_);
lean_dec_ref_known(v_a_5076_, 1);
v___x_5110_ = l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(v_val_5109_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
if (lean_obj_tag(v___x_5110_) == 0)
{
lean_object* v_a_5111_; uint8_t v___x_5112_; 
v_a_5111_ = lean_ctor_get(v___x_5110_, 0);
lean_inc(v_a_5111_);
lean_dec_ref_known(v___x_5110_, 1);
v___x_5112_ = lean_unbox(v_a_5111_);
lean_dec(v_a_5111_);
if (v___x_5112_ == 0)
{
lean_object* v___x_5113_; 
v___x_5113_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_5109_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
if (lean_obj_tag(v___x_5113_) == 0)
{
lean_object* v_a_5114_; uint8_t v___x_5115_; 
v_a_5114_ = lean_ctor_get(v___x_5113_, 0);
lean_inc(v_a_5114_);
lean_dec_ref_known(v___x_5113_, 1);
v___x_5115_ = lean_unbox(v_a_5114_);
lean_dec(v_a_5114_);
if (v___x_5115_ == 0)
{
lean_object* v___x_5116_; 
v___x_5116_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(v_a_5059_, v_b_5060_, v_val_5109_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
lean_dec(v_val_5109_);
return v___x_5116_;
}
else
{
lean_object* v___x_5117_; 
lean_dec(v_val_5109_);
v___x_5117_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_5059_, v_b_5060_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
return v___x_5117_;
}
}
else
{
lean_object* v_a_5118_; lean_object* v___x_5120_; uint8_t v_isShared_5121_; uint8_t v_isSharedCheck_5125_; 
lean_dec(v_val_5109_);
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v_a_5118_ = lean_ctor_get(v___x_5113_, 0);
v_isSharedCheck_5125_ = !lean_is_exclusive(v___x_5113_);
if (v_isSharedCheck_5125_ == 0)
{
v___x_5120_ = v___x_5113_;
v_isShared_5121_ = v_isSharedCheck_5125_;
goto v_resetjp_5119_;
}
else
{
lean_inc(v_a_5118_);
lean_dec(v___x_5113_);
v___x_5120_ = lean_box(0);
v_isShared_5121_ = v_isSharedCheck_5125_;
goto v_resetjp_5119_;
}
v_resetjp_5119_:
{
lean_object* v___x_5123_; 
if (v_isShared_5121_ == 0)
{
v___x_5123_ = v___x_5120_;
goto v_reusejp_5122_;
}
else
{
lean_object* v_reuseFailAlloc_5124_; 
v_reuseFailAlloc_5124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5124_, 0, v_a_5118_);
v___x_5123_ = v_reuseFailAlloc_5124_;
goto v_reusejp_5122_;
}
v_reusejp_5122_:
{
return v___x_5123_;
}
}
}
}
else
{
lean_object* v___x_5126_; 
v___x_5126_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_5109_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
if (lean_obj_tag(v___x_5126_) == 0)
{
lean_object* v_a_5127_; uint8_t v___x_5128_; 
v_a_5127_ = lean_ctor_get(v___x_5126_, 0);
lean_inc(v_a_5127_);
lean_dec_ref_known(v___x_5126_, 1);
v___x_5128_ = lean_unbox(v_a_5127_);
lean_dec(v_a_5127_);
if (v___x_5128_ == 0)
{
lean_object* v___x_5129_; 
v___x_5129_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(v_a_5059_, v_b_5060_, v_val_5109_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
lean_dec(v_val_5109_);
return v___x_5129_;
}
else
{
lean_object* v___x_5130_; 
v___x_5130_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(v_a_5059_, v_b_5060_, v_val_5109_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_);
lean_dec(v_val_5109_);
return v___x_5130_;
}
}
else
{
lean_object* v_a_5131_; lean_object* v___x_5133_; uint8_t v_isShared_5134_; uint8_t v_isSharedCheck_5138_; 
lean_dec(v_val_5109_);
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v_a_5131_ = lean_ctor_get(v___x_5126_, 0);
v_isSharedCheck_5138_ = !lean_is_exclusive(v___x_5126_);
if (v_isSharedCheck_5138_ == 0)
{
v___x_5133_ = v___x_5126_;
v_isShared_5134_ = v_isSharedCheck_5138_;
goto v_resetjp_5132_;
}
else
{
lean_inc(v_a_5131_);
lean_dec(v___x_5126_);
v___x_5133_ = lean_box(0);
v_isShared_5134_ = v_isSharedCheck_5138_;
goto v_resetjp_5132_;
}
v_resetjp_5132_:
{
lean_object* v___x_5136_; 
if (v_isShared_5134_ == 0)
{
v___x_5136_ = v___x_5133_;
goto v_reusejp_5135_;
}
else
{
lean_object* v_reuseFailAlloc_5137_; 
v_reuseFailAlloc_5137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5137_, 0, v_a_5131_);
v___x_5136_ = v_reuseFailAlloc_5137_;
goto v_reusejp_5135_;
}
v_reusejp_5135_:
{
return v___x_5136_;
}
}
}
}
}
else
{
lean_object* v_a_5139_; lean_object* v___x_5141_; uint8_t v_isShared_5142_; uint8_t v_isSharedCheck_5146_; 
lean_dec(v_val_5109_);
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v_a_5139_ = lean_ctor_get(v___x_5110_, 0);
v_isSharedCheck_5146_ = !lean_is_exclusive(v___x_5110_);
if (v_isSharedCheck_5146_ == 0)
{
v___x_5141_ = v___x_5110_;
v_isShared_5142_ = v_isSharedCheck_5146_;
goto v_resetjp_5140_;
}
else
{
lean_inc(v_a_5139_);
lean_dec(v___x_5110_);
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
}
else
{
lean_object* v_a_5147_; lean_object* v___x_5149_; uint8_t v_isShared_5150_; uint8_t v_isSharedCheck_5154_; 
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v_a_5147_ = lean_ctor_get(v___x_5075_, 0);
v_isSharedCheck_5154_ = !lean_is_exclusive(v___x_5075_);
if (v_isSharedCheck_5154_ == 0)
{
v___x_5149_ = v___x_5075_;
v_isShared_5150_ = v_isSharedCheck_5154_;
goto v_resetjp_5148_;
}
else
{
lean_inc(v_a_5147_);
lean_dec(v___x_5075_);
v___x_5149_ = lean_box(0);
v_isShared_5150_ = v_isSharedCheck_5154_;
goto v_resetjp_5148_;
}
v_resetjp_5148_:
{
lean_object* v___x_5152_; 
if (v_isShared_5150_ == 0)
{
v___x_5152_ = v___x_5149_;
goto v_reusejp_5151_;
}
else
{
lean_object* v_reuseFailAlloc_5153_; 
v_reuseFailAlloc_5153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5153_, 0, v_a_5147_);
v___x_5152_ = v_reuseFailAlloc_5153_;
goto v_reusejp_5151_;
}
v_reusejp_5151_:
{
return v___x_5152_;
}
}
}
}
else
{
lean_object* v___x_5155_; lean_object* v___x_5156_; 
lean_dec_ref(v_b_5060_);
lean_dec_ref(v_a_5059_);
v___x_5155_ = lean_box(0);
v___x_5156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5156_, 0, v___x_5155_);
return v___x_5156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq___boxed(lean_object* v_a_5157_, lean_object* v_b_5158_, lean_object* v_a_5159_, lean_object* v_a_5160_, lean_object* v_a_5161_, lean_object* v_a_5162_, lean_object* v_a_5163_, lean_object* v_a_5164_, lean_object* v_a_5165_, lean_object* v_a_5166_, lean_object* v_a_5167_, lean_object* v_a_5168_, lean_object* v_a_5169_){
_start:
{
lean_object* v_res_5170_; 
v_res_5170_ = l_Lean_Meta_Grind_Arith_Linear_processNewEq(v_a_5157_, v_b_5158_, v_a_5159_, v_a_5160_, v_a_5161_, v_a_5162_, v_a_5163_, v_a_5164_, v_a_5165_, v_a_5166_, v_a_5167_, v_a_5168_);
lean_dec(v_a_5168_);
lean_dec_ref(v_a_5167_);
lean_dec(v_a_5166_);
lean_dec_ref(v_a_5165_);
lean_dec(v_a_5164_);
lean_dec_ref(v_a_5163_);
lean_dec(v_a_5162_);
lean_dec_ref(v_a_5161_);
lean_dec(v_a_5160_);
lean_dec(v_a_5159_);
return v_res_5170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(lean_object* v_a_5171_, lean_object* v_b_5172_, lean_object* v_a_5173_, lean_object* v_a_5174_, lean_object* v_a_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_, lean_object* v_a_5178_, lean_object* v_a_5179_, lean_object* v_a_5180_, lean_object* v_a_5181_, lean_object* v_a_5182_, lean_object* v_a_5183_){
_start:
{
uint8_t v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; 
v___x_5185_ = 0;
v___x_5186_ = lean_box(v___x_5185_);
lean_inc_ref(v_a_5171_);
v___x_5187_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_5187_, 0, v_a_5171_);
lean_closure_set(v___x_5187_, 1, v___x_5186_);
v___x_5188_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_5187_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_, v_a_5182_, v_a_5183_);
if (lean_obj_tag(v___x_5188_) == 0)
{
lean_object* v_a_5189_; lean_object* v___x_5191_; uint8_t v_isShared_5192_; uint8_t v_isSharedCheck_5290_; 
v_a_5189_ = lean_ctor_get(v___x_5188_, 0);
v_isSharedCheck_5290_ = !lean_is_exclusive(v___x_5188_);
if (v_isSharedCheck_5290_ == 0)
{
v___x_5191_ = v___x_5188_;
v_isShared_5192_ = v_isSharedCheck_5290_;
goto v_resetjp_5190_;
}
else
{
lean_inc(v_a_5189_);
lean_dec(v___x_5188_);
v___x_5191_ = lean_box(0);
v_isShared_5192_ = v_isSharedCheck_5290_;
goto v_resetjp_5190_;
}
v_resetjp_5190_:
{
if (lean_obj_tag(v_a_5189_) == 0)
{
lean_object* v___x_5193_; lean_object* v___x_5195_; 
lean_dec_ref(v_b_5172_);
lean_dec_ref(v_a_5171_);
v___x_5193_ = lean_box(0);
if (v_isShared_5192_ == 0)
{
lean_ctor_set(v___x_5191_, 0, v___x_5193_);
v___x_5195_ = v___x_5191_;
goto v_reusejp_5194_;
}
else
{
lean_object* v_reuseFailAlloc_5196_; 
v_reuseFailAlloc_5196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5196_, 0, v___x_5193_);
v___x_5195_ = v_reuseFailAlloc_5196_;
goto v_reusejp_5194_;
}
v_reusejp_5194_:
{
return v___x_5195_;
}
}
else
{
lean_object* v_val_5197_; lean_object* v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5200_; 
lean_del_object(v___x_5191_);
v_val_5197_ = lean_ctor_get(v_a_5189_, 0);
lean_inc(v_val_5197_);
lean_dec_ref_known(v_a_5189_, 1);
v___x_5198_ = lean_box(v___x_5185_);
lean_inc_ref(v_b_5172_);
v___x_5199_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_5199_, 0, v_b_5172_);
lean_closure_set(v___x_5199_, 1, v___x_5198_);
v___x_5200_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_5199_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_, v_a_5182_, v_a_5183_);
if (lean_obj_tag(v___x_5200_) == 0)
{
lean_object* v_a_5201_; lean_object* v___x_5203_; uint8_t v_isShared_5204_; uint8_t v_isSharedCheck_5281_; 
v_a_5201_ = lean_ctor_get(v___x_5200_, 0);
v_isSharedCheck_5281_ = !lean_is_exclusive(v___x_5200_);
if (v_isSharedCheck_5281_ == 0)
{
v___x_5203_ = v___x_5200_;
v_isShared_5204_ = v_isSharedCheck_5281_;
goto v_resetjp_5202_;
}
else
{
lean_inc(v_a_5201_);
lean_dec(v___x_5200_);
v___x_5203_ = lean_box(0);
v_isShared_5204_ = v_isSharedCheck_5281_;
goto v_resetjp_5202_;
}
v_resetjp_5202_:
{
if (lean_obj_tag(v_a_5201_) == 0)
{
lean_object* v___x_5205_; lean_object* v___x_5207_; 
lean_dec(v_val_5197_);
lean_dec_ref(v_b_5172_);
lean_dec_ref(v_a_5171_);
v___x_5205_ = lean_box(0);
if (v_isShared_5204_ == 0)
{
lean_ctor_set(v___x_5203_, 0, v___x_5205_);
v___x_5207_ = v___x_5203_;
goto v_reusejp_5206_;
}
else
{
lean_object* v_reuseFailAlloc_5208_; 
v_reuseFailAlloc_5208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5208_, 0, v___x_5205_);
v___x_5207_ = v_reuseFailAlloc_5208_;
goto v_reusejp_5206_;
}
v_reusejp_5206_:
{
return v___x_5207_;
}
}
else
{
lean_object* v_val_5209_; lean_object* v___x_5210_; lean_object* v___x_5211_; lean_object* v___x_5212_; lean_object* v___x_5213_; lean_object* v___x_5214_; 
lean_del_object(v___x_5203_);
v_val_5209_ = lean_ctor_get(v_a_5201_, 0);
lean_inc_n(v_val_5209_, 2);
lean_dec_ref_known(v_a_5201_, 1);
lean_inc(v_val_5197_);
v___x_5210_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_5210_, 0, v_val_5197_);
lean_ctor_set(v___x_5210_, 1, v_val_5209_);
v___x_5211_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_5210_);
lean_inc_ref(v_b_5172_);
lean_inc_ref(v_a_5171_);
v___x_5212_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5212_, 0, v_a_5171_);
lean_ctor_set(v___x_5212_, 1, v_b_5172_);
lean_ctor_set(v___x_5212_, 2, v_val_5197_);
lean_ctor_set(v___x_5212_, 3, v_val_5209_);
v___x_5213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5213_, 0, v___x_5211_);
lean_ctor_set(v___x_5213_, 1, v___x_5212_);
v___x_5214_ = l_Lean_Meta_Grind_Arith_Linear_RingDiseqCnstr_cleanupDenominators(v___x_5213_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_, v_a_5182_, v_a_5183_);
if (lean_obj_tag(v___x_5214_) == 0)
{
lean_object* v_a_5215_; lean_object* v_p_5216_; lean_object* v___x_5217_; 
v_a_5215_ = lean_ctor_get(v___x_5214_, 0);
lean_inc(v_a_5215_);
lean_dec_ref_known(v___x_5214_, 1);
v_p_5216_ = lean_ctor_get(v_a_5215_, 0);
v___x_5217_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_5171_, v_a_5174_);
lean_dec_ref(v_a_5171_);
if (lean_obj_tag(v___x_5217_) == 0)
{
lean_object* v_a_5218_; lean_object* v___x_5219_; 
v_a_5218_ = lean_ctor_get(v___x_5217_, 0);
lean_inc(v_a_5218_);
lean_dec_ref_known(v___x_5217_, 1);
v___x_5219_ = l_Lean_Meta_Grind_getGeneration___redArg(v_b_5172_, v_a_5174_);
lean_dec_ref(v_b_5172_);
if (lean_obj_tag(v___x_5219_) == 0)
{
lean_object* v_a_5220_; lean_object* v___y_5222_; uint8_t v___x_5256_; 
v_a_5220_ = lean_ctor_get(v___x_5219_, 0);
lean_inc(v_a_5220_);
lean_dec_ref_known(v___x_5219_, 1);
v___x_5256_ = lean_nat_dec_le(v_a_5218_, v_a_5220_);
if (v___x_5256_ == 0)
{
lean_dec(v_a_5220_);
v___y_5222_ = v_a_5218_;
goto v___jp_5221_;
}
else
{
lean_dec(v_a_5218_);
v___y_5222_ = v_a_5220_;
goto v___jp_5221_;
}
v___jp_5221_:
{
lean_object* v___x_5223_; 
lean_inc_ref(v_p_5216_);
v___x_5223_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_5216_, v___y_5222_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_, v_a_5182_, v_a_5183_);
if (lean_obj_tag(v___x_5223_) == 0)
{
lean_object* v_a_5224_; lean_object* v___x_5225_; 
v_a_5224_ = lean_ctor_get(v___x_5223_, 0);
lean_inc(v_a_5224_);
lean_dec_ref_known(v___x_5223_, 1);
v___x_5225_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_5224_, v___x_5185_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_, v_a_5182_, v_a_5183_);
if (lean_obj_tag(v___x_5225_) == 0)
{
lean_object* v_a_5226_; lean_object* v___x_5228_; uint8_t v_isShared_5229_; uint8_t v_isSharedCheck_5239_; 
v_a_5226_ = lean_ctor_get(v___x_5225_, 0);
v_isSharedCheck_5239_ = !lean_is_exclusive(v___x_5225_);
if (v_isSharedCheck_5239_ == 0)
{
v___x_5228_ = v___x_5225_;
v_isShared_5229_ = v_isSharedCheck_5239_;
goto v_resetjp_5227_;
}
else
{
lean_inc(v_a_5226_);
lean_dec(v___x_5225_);
v___x_5228_ = lean_box(0);
v_isShared_5229_ = v_isSharedCheck_5239_;
goto v_resetjp_5227_;
}
v_resetjp_5227_:
{
if (lean_obj_tag(v_a_5226_) == 0)
{
lean_object* v___x_5230_; lean_object* v___x_5232_; 
lean_dec(v_a_5215_);
v___x_5230_ = lean_box(0);
if (v_isShared_5229_ == 0)
{
lean_ctor_set(v___x_5228_, 0, v___x_5230_);
v___x_5232_ = v___x_5228_;
goto v_reusejp_5231_;
}
else
{
lean_object* v_reuseFailAlloc_5233_; 
v_reuseFailAlloc_5233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5233_, 0, v___x_5230_);
v___x_5232_ = v_reuseFailAlloc_5233_;
goto v_reusejp_5231_;
}
v_reusejp_5231_:
{
return v___x_5232_;
}
}
else
{
lean_object* v_val_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5238_; 
lean_del_object(v___x_5228_);
v_val_5234_ = lean_ctor_get(v_a_5226_, 0);
lean_inc_n(v_val_5234_, 2);
lean_dec_ref_known(v_a_5226_, 1);
v___x_5235_ = l_Lean_Grind_Linarith_Expr_norm(v_val_5234_);
v___x_5236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5236_, 0, v_a_5215_);
lean_ctor_set(v___x_5236_, 1, v_val_5234_);
v___x_5237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5237_, 0, v___x_5235_);
lean_ctor_set(v___x_5237_, 1, v___x_5236_);
v___x_5238_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_5237_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_, v_a_5180_, v_a_5181_, v_a_5182_, v_a_5183_);
return v___x_5238_;
}
}
}
else
{
lean_object* v_a_5240_; lean_object* v___x_5242_; uint8_t v_isShared_5243_; uint8_t v_isSharedCheck_5247_; 
lean_dec(v_a_5215_);
v_a_5240_ = lean_ctor_get(v___x_5225_, 0);
v_isSharedCheck_5247_ = !lean_is_exclusive(v___x_5225_);
if (v_isSharedCheck_5247_ == 0)
{
v___x_5242_ = v___x_5225_;
v_isShared_5243_ = v_isSharedCheck_5247_;
goto v_resetjp_5241_;
}
else
{
lean_inc(v_a_5240_);
lean_dec(v___x_5225_);
v___x_5242_ = lean_box(0);
v_isShared_5243_ = v_isSharedCheck_5247_;
goto v_resetjp_5241_;
}
v_resetjp_5241_:
{
lean_object* v___x_5245_; 
if (v_isShared_5243_ == 0)
{
v___x_5245_ = v___x_5242_;
goto v_reusejp_5244_;
}
else
{
lean_object* v_reuseFailAlloc_5246_; 
v_reuseFailAlloc_5246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5246_, 0, v_a_5240_);
v___x_5245_ = v_reuseFailAlloc_5246_;
goto v_reusejp_5244_;
}
v_reusejp_5244_:
{
return v___x_5245_;
}
}
}
}
else
{
lean_object* v_a_5248_; lean_object* v___x_5250_; uint8_t v_isShared_5251_; uint8_t v_isSharedCheck_5255_; 
lean_dec(v_a_5215_);
v_a_5248_ = lean_ctor_get(v___x_5223_, 0);
v_isSharedCheck_5255_ = !lean_is_exclusive(v___x_5223_);
if (v_isSharedCheck_5255_ == 0)
{
v___x_5250_ = v___x_5223_;
v_isShared_5251_ = v_isSharedCheck_5255_;
goto v_resetjp_5249_;
}
else
{
lean_inc(v_a_5248_);
lean_dec(v___x_5223_);
v___x_5250_ = lean_box(0);
v_isShared_5251_ = v_isSharedCheck_5255_;
goto v_resetjp_5249_;
}
v_resetjp_5249_:
{
lean_object* v___x_5253_; 
if (v_isShared_5251_ == 0)
{
v___x_5253_ = v___x_5250_;
goto v_reusejp_5252_;
}
else
{
lean_object* v_reuseFailAlloc_5254_; 
v_reuseFailAlloc_5254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5254_, 0, v_a_5248_);
v___x_5253_ = v_reuseFailAlloc_5254_;
goto v_reusejp_5252_;
}
v_reusejp_5252_:
{
return v___x_5253_;
}
}
}
}
}
else
{
lean_object* v_a_5257_; lean_object* v___x_5259_; uint8_t v_isShared_5260_; uint8_t v_isSharedCheck_5264_; 
lean_dec(v_a_5218_);
lean_dec(v_a_5215_);
v_a_5257_ = lean_ctor_get(v___x_5219_, 0);
v_isSharedCheck_5264_ = !lean_is_exclusive(v___x_5219_);
if (v_isSharedCheck_5264_ == 0)
{
v___x_5259_ = v___x_5219_;
v_isShared_5260_ = v_isSharedCheck_5264_;
goto v_resetjp_5258_;
}
else
{
lean_inc(v_a_5257_);
lean_dec(v___x_5219_);
v___x_5259_ = lean_box(0);
v_isShared_5260_ = v_isSharedCheck_5264_;
goto v_resetjp_5258_;
}
v_resetjp_5258_:
{
lean_object* v___x_5262_; 
if (v_isShared_5260_ == 0)
{
v___x_5262_ = v___x_5259_;
goto v_reusejp_5261_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v_a_5257_);
v___x_5262_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5261_;
}
v_reusejp_5261_:
{
return v___x_5262_;
}
}
}
}
else
{
lean_object* v_a_5265_; lean_object* v___x_5267_; uint8_t v_isShared_5268_; uint8_t v_isSharedCheck_5272_; 
lean_dec(v_a_5215_);
lean_dec_ref(v_b_5172_);
v_a_5265_ = lean_ctor_get(v___x_5217_, 0);
v_isSharedCheck_5272_ = !lean_is_exclusive(v___x_5217_);
if (v_isSharedCheck_5272_ == 0)
{
v___x_5267_ = v___x_5217_;
v_isShared_5268_ = v_isSharedCheck_5272_;
goto v_resetjp_5266_;
}
else
{
lean_inc(v_a_5265_);
lean_dec(v___x_5217_);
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
else
{
lean_object* v_a_5273_; lean_object* v___x_5275_; uint8_t v_isShared_5276_; uint8_t v_isSharedCheck_5280_; 
lean_dec_ref(v_b_5172_);
lean_dec_ref(v_a_5171_);
v_a_5273_ = lean_ctor_get(v___x_5214_, 0);
v_isSharedCheck_5280_ = !lean_is_exclusive(v___x_5214_);
if (v_isSharedCheck_5280_ == 0)
{
v___x_5275_ = v___x_5214_;
v_isShared_5276_ = v_isSharedCheck_5280_;
goto v_resetjp_5274_;
}
else
{
lean_inc(v_a_5273_);
lean_dec(v___x_5214_);
v___x_5275_ = lean_box(0);
v_isShared_5276_ = v_isSharedCheck_5280_;
goto v_resetjp_5274_;
}
v_resetjp_5274_:
{
lean_object* v___x_5278_; 
if (v_isShared_5276_ == 0)
{
v___x_5278_ = v___x_5275_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5279_; 
v_reuseFailAlloc_5279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5279_, 0, v_a_5273_);
v___x_5278_ = v_reuseFailAlloc_5279_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
return v___x_5278_;
}
}
}
}
}
}
else
{
lean_object* v_a_5282_; lean_object* v___x_5284_; uint8_t v_isShared_5285_; uint8_t v_isSharedCheck_5289_; 
lean_dec(v_val_5197_);
lean_dec_ref(v_b_5172_);
lean_dec_ref(v_a_5171_);
v_a_5282_ = lean_ctor_get(v___x_5200_, 0);
v_isSharedCheck_5289_ = !lean_is_exclusive(v___x_5200_);
if (v_isSharedCheck_5289_ == 0)
{
v___x_5284_ = v___x_5200_;
v_isShared_5285_ = v_isSharedCheck_5289_;
goto v_resetjp_5283_;
}
else
{
lean_inc(v_a_5282_);
lean_dec(v___x_5200_);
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
}
}
else
{
lean_object* v_a_5291_; lean_object* v___x_5293_; uint8_t v_isShared_5294_; uint8_t v_isSharedCheck_5298_; 
lean_dec_ref(v_b_5172_);
lean_dec_ref(v_a_5171_);
v_a_5291_ = lean_ctor_get(v___x_5188_, 0);
v_isSharedCheck_5298_ = !lean_is_exclusive(v___x_5188_);
if (v_isSharedCheck_5298_ == 0)
{
v___x_5293_ = v___x_5188_;
v_isShared_5294_ = v_isSharedCheck_5298_;
goto v_resetjp_5292_;
}
else
{
lean_inc(v_a_5291_);
lean_dec(v___x_5188_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq___boxed(lean_object* v_a_5299_, lean_object* v_b_5300_, lean_object* v_a_5301_, lean_object* v_a_5302_, lean_object* v_a_5303_, lean_object* v_a_5304_, lean_object* v_a_5305_, lean_object* v_a_5306_, lean_object* v_a_5307_, lean_object* v_a_5308_, lean_object* v_a_5309_, lean_object* v_a_5310_, lean_object* v_a_5311_, lean_object* v_a_5312_){
_start:
{
lean_object* v_res_5313_; 
v_res_5313_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(v_a_5299_, v_b_5300_, v_a_5301_, v_a_5302_, v_a_5303_, v_a_5304_, v_a_5305_, v_a_5306_, v_a_5307_, v_a_5308_, v_a_5309_, v_a_5310_, v_a_5311_);
lean_dec(v_a_5311_);
lean_dec_ref(v_a_5310_);
lean_dec(v_a_5309_);
lean_dec_ref(v_a_5308_);
lean_dec(v_a_5307_);
lean_dec_ref(v_a_5306_);
lean_dec(v_a_5305_);
lean_dec_ref(v_a_5304_);
lean_dec(v_a_5303_);
lean_dec(v_a_5302_);
lean_dec(v_a_5301_);
return v_res_5313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(lean_object* v_a_5314_, lean_object* v_b_5315_, lean_object* v_a_5316_, lean_object* v_a_5317_, lean_object* v_a_5318_, lean_object* v_a_5319_, lean_object* v_a_5320_, lean_object* v_a_5321_, lean_object* v_a_5322_, lean_object* v_a_5323_, lean_object* v_a_5324_, lean_object* v_a_5325_, lean_object* v_a_5326_){
_start:
{
uint8_t v___x_5328_; lean_object* v___x_5329_; 
v___x_5328_ = 0;
lean_inc_ref(v_a_5314_);
v___x_5329_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_5314_, v___x_5328_, v_a_5316_, v_a_5317_, v_a_5318_, v_a_5319_, v_a_5320_, v_a_5321_, v_a_5322_, v_a_5323_, v_a_5324_, v_a_5325_, v_a_5326_);
if (lean_obj_tag(v___x_5329_) == 0)
{
lean_object* v_a_5330_; lean_object* v___x_5332_; uint8_t v_isShared_5333_; uint8_t v_isSharedCheck_5363_; 
v_a_5330_ = lean_ctor_get(v___x_5329_, 0);
v_isSharedCheck_5363_ = !lean_is_exclusive(v___x_5329_);
if (v_isSharedCheck_5363_ == 0)
{
v___x_5332_ = v___x_5329_;
v_isShared_5333_ = v_isSharedCheck_5363_;
goto v_resetjp_5331_;
}
else
{
lean_inc(v_a_5330_);
lean_dec(v___x_5329_);
v___x_5332_ = lean_box(0);
v_isShared_5333_ = v_isSharedCheck_5363_;
goto v_resetjp_5331_;
}
v_resetjp_5331_:
{
if (lean_obj_tag(v_a_5330_) == 0)
{
lean_object* v___x_5334_; lean_object* v___x_5336_; 
lean_dec_ref(v_b_5315_);
lean_dec_ref(v_a_5314_);
v___x_5334_ = lean_box(0);
if (v_isShared_5333_ == 0)
{
lean_ctor_set(v___x_5332_, 0, v___x_5334_);
v___x_5336_ = v___x_5332_;
goto v_reusejp_5335_;
}
else
{
lean_object* v_reuseFailAlloc_5337_; 
v_reuseFailAlloc_5337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5337_, 0, v___x_5334_);
v___x_5336_ = v_reuseFailAlloc_5337_;
goto v_reusejp_5335_;
}
v_reusejp_5335_:
{
return v___x_5336_;
}
}
else
{
lean_object* v_val_5338_; lean_object* v___x_5339_; 
lean_del_object(v___x_5332_);
v_val_5338_ = lean_ctor_get(v_a_5330_, 0);
lean_inc(v_val_5338_);
lean_dec_ref_known(v_a_5330_, 1);
lean_inc_ref(v_b_5315_);
v___x_5339_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_5315_, v___x_5328_, v_a_5316_, v_a_5317_, v_a_5318_, v_a_5319_, v_a_5320_, v_a_5321_, v_a_5322_, v_a_5323_, v_a_5324_, v_a_5325_, v_a_5326_);
if (lean_obj_tag(v___x_5339_) == 0)
{
lean_object* v_a_5340_; lean_object* v___x_5342_; uint8_t v_isShared_5343_; uint8_t v_isSharedCheck_5354_; 
v_a_5340_ = lean_ctor_get(v___x_5339_, 0);
v_isSharedCheck_5354_ = !lean_is_exclusive(v___x_5339_);
if (v_isSharedCheck_5354_ == 0)
{
v___x_5342_ = v___x_5339_;
v_isShared_5343_ = v_isSharedCheck_5354_;
goto v_resetjp_5341_;
}
else
{
lean_inc(v_a_5340_);
lean_dec(v___x_5339_);
v___x_5342_ = lean_box(0);
v_isShared_5343_ = v_isSharedCheck_5354_;
goto v_resetjp_5341_;
}
v_resetjp_5341_:
{
if (lean_obj_tag(v_a_5340_) == 0)
{
lean_object* v___x_5344_; lean_object* v___x_5346_; 
lean_dec(v_val_5338_);
lean_dec_ref(v_b_5315_);
lean_dec_ref(v_a_5314_);
v___x_5344_ = lean_box(0);
if (v_isShared_5343_ == 0)
{
lean_ctor_set(v___x_5342_, 0, v___x_5344_);
v___x_5346_ = v___x_5342_;
goto v_reusejp_5345_;
}
else
{
lean_object* v_reuseFailAlloc_5347_; 
v_reuseFailAlloc_5347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5347_, 0, v___x_5344_);
v___x_5346_ = v_reuseFailAlloc_5347_;
goto v_reusejp_5345_;
}
v_reusejp_5345_:
{
return v___x_5346_;
}
}
else
{
lean_object* v_val_5348_; lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; lean_object* v___x_5353_; 
lean_del_object(v___x_5342_);
v_val_5348_ = lean_ctor_get(v_a_5340_, 0);
lean_inc_n(v_val_5348_, 2);
lean_dec_ref_known(v_a_5340_, 1);
lean_inc(v_val_5338_);
v___x_5349_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_5349_, 0, v_val_5338_);
lean_ctor_set(v___x_5349_, 1, v_val_5348_);
v___x_5350_ = l_Lean_Grind_Linarith_Expr_norm(v___x_5349_);
v___x_5351_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5351_, 0, v_a_5314_);
lean_ctor_set(v___x_5351_, 1, v_b_5315_);
lean_ctor_set(v___x_5351_, 2, v_val_5338_);
lean_ctor_set(v___x_5351_, 3, v_val_5348_);
v___x_5352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5352_, 0, v___x_5350_);
lean_ctor_set(v___x_5352_, 1, v___x_5351_);
v___x_5353_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_5352_, v_a_5316_, v_a_5317_, v_a_5318_, v_a_5319_, v_a_5320_, v_a_5321_, v_a_5322_, v_a_5323_, v_a_5324_, v_a_5325_, v_a_5326_);
return v___x_5353_;
}
}
}
else
{
lean_object* v_a_5355_; lean_object* v___x_5357_; uint8_t v_isShared_5358_; uint8_t v_isSharedCheck_5362_; 
lean_dec(v_val_5338_);
lean_dec_ref(v_b_5315_);
lean_dec_ref(v_a_5314_);
v_a_5355_ = lean_ctor_get(v___x_5339_, 0);
v_isSharedCheck_5362_ = !lean_is_exclusive(v___x_5339_);
if (v_isSharedCheck_5362_ == 0)
{
v___x_5357_ = v___x_5339_;
v_isShared_5358_ = v_isSharedCheck_5362_;
goto v_resetjp_5356_;
}
else
{
lean_inc(v_a_5355_);
lean_dec(v___x_5339_);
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
lean_object* v_a_5364_; lean_object* v___x_5366_; uint8_t v_isShared_5367_; uint8_t v_isSharedCheck_5371_; 
lean_dec_ref(v_b_5315_);
lean_dec_ref(v_a_5314_);
v_a_5364_ = lean_ctor_get(v___x_5329_, 0);
v_isSharedCheck_5371_ = !lean_is_exclusive(v___x_5329_);
if (v_isSharedCheck_5371_ == 0)
{
v___x_5366_ = v___x_5329_;
v_isShared_5367_ = v_isSharedCheck_5371_;
goto v_resetjp_5365_;
}
else
{
lean_inc(v_a_5364_);
lean_dec(v___x_5329_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq___boxed(lean_object* v_a_5372_, lean_object* v_b_5373_, lean_object* v_a_5374_, lean_object* v_a_5375_, lean_object* v_a_5376_, lean_object* v_a_5377_, lean_object* v_a_5378_, lean_object* v_a_5379_, lean_object* v_a_5380_, lean_object* v_a_5381_, lean_object* v_a_5382_, lean_object* v_a_5383_, lean_object* v_a_5384_, lean_object* v_a_5385_){
_start:
{
lean_object* v_res_5386_; 
v_res_5386_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(v_a_5372_, v_b_5373_, v_a_5374_, v_a_5375_, v_a_5376_, v_a_5377_, v_a_5378_, v_a_5379_, v_a_5380_, v_a_5381_, v_a_5382_, v_a_5383_, v_a_5384_);
lean_dec(v_a_5384_);
lean_dec_ref(v_a_5383_);
lean_dec(v_a_5382_);
lean_dec_ref(v_a_5381_);
lean_dec(v_a_5380_);
lean_dec_ref(v_a_5379_);
lean_dec(v_a_5378_);
lean_dec_ref(v_a_5377_);
lean_dec(v_a_5376_);
lean_dec(v_a_5375_);
lean_dec(v_a_5374_);
return v_res_5386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(lean_object* v_a_5387_, lean_object* v_b_5388_, lean_object* v_a_5389_, lean_object* v_a_5390_, lean_object* v_a_5391_, lean_object* v_a_5392_, lean_object* v_a_5393_, lean_object* v_a_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_, lean_object* v_a_5397_, lean_object* v_a_5398_, lean_object* v_a_5399_){
_start:
{
lean_object* v___x_5401_; 
v___x_5401_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_);
if (lean_obj_tag(v___x_5401_) == 0)
{
lean_object* v_a_5402_; lean_object* v_addRightCancelInst_x3f_5403_; 
v_a_5402_ = lean_ctor_get(v___x_5401_, 0);
lean_inc(v_a_5402_);
lean_dec_ref_known(v___x_5401_, 1);
v_addRightCancelInst_x3f_5403_ = lean_ctor_get(v_a_5402_, 11);
if (lean_obj_tag(v_addRightCancelInst_x3f_5403_) == 0)
{
lean_object* v___x_5404_; 
lean_dec(v_a_5402_);
v___x_5404_ = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(v_a_5387_, v_b_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_);
return v___x_5404_;
}
else
{
lean_object* v_id_5405_; lean_object* v_structId_5406_; lean_object* v___x_5407_; 
v_id_5405_ = lean_ctor_get(v_a_5402_, 0);
lean_inc(v_id_5405_);
v_structId_5406_ = lean_ctor_get(v_a_5402_, 1);
lean_inc(v_structId_5406_);
lean_dec(v_a_5402_);
lean_inc_ref(v_a_5387_);
v___x_5407_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_5387_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_);
if (lean_obj_tag(v___x_5407_) == 0)
{
lean_object* v_a_5408_; lean_object* v_fst_5409_; lean_object* v___x_5411_; uint8_t v_isShared_5412_; uint8_t v_isSharedCheck_5477_; 
v_a_5408_ = lean_ctor_get(v___x_5407_, 0);
lean_inc(v_a_5408_);
lean_dec_ref_known(v___x_5407_, 1);
v_fst_5409_ = lean_ctor_get(v_a_5408_, 0);
v_isSharedCheck_5477_ = !lean_is_exclusive(v_a_5408_);
if (v_isSharedCheck_5477_ == 0)
{
lean_object* v_unused_5478_; 
v_unused_5478_ = lean_ctor_get(v_a_5408_, 1);
lean_dec(v_unused_5478_);
v___x_5411_ = v_a_5408_;
v_isShared_5412_ = v_isSharedCheck_5477_;
goto v_resetjp_5410_;
}
else
{
lean_inc(v_fst_5409_);
lean_dec(v_a_5408_);
v___x_5411_ = lean_box(0);
v_isShared_5412_ = v_isSharedCheck_5477_;
goto v_resetjp_5410_;
}
v_resetjp_5410_:
{
lean_object* v___x_5413_; 
lean_inc_ref(v_b_5388_);
v___x_5413_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_);
if (lean_obj_tag(v___x_5413_) == 0)
{
lean_object* v_a_5414_; lean_object* v_fst_5415_; lean_object* v___x_5417_; uint8_t v_isShared_5418_; uint8_t v_isSharedCheck_5467_; 
v_a_5414_ = lean_ctor_get(v___x_5413_, 0);
lean_inc(v_a_5414_);
lean_dec_ref_known(v___x_5413_, 1);
v_fst_5415_ = lean_ctor_get(v_a_5414_, 0);
v_isSharedCheck_5467_ = !lean_is_exclusive(v_a_5414_);
if (v_isSharedCheck_5467_ == 0)
{
lean_object* v_unused_5468_; 
v_unused_5468_ = lean_ctor_get(v_a_5414_, 1);
lean_dec(v_unused_5468_);
v___x_5417_ = v_a_5414_;
v_isShared_5418_ = v_isSharedCheck_5467_;
goto v_resetjp_5416_;
}
else
{
lean_inc(v_fst_5415_);
lean_dec(v_a_5414_);
v___x_5417_ = lean_box(0);
v_isShared_5418_ = v_isSharedCheck_5467_;
goto v_resetjp_5416_;
}
v_resetjp_5416_:
{
uint8_t v___x_5419_; lean_object* v___x_5420_; 
v___x_5419_ = 0;
v___x_5420_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_5409_, v___x_5419_, v_structId_5406_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_);
if (lean_obj_tag(v___x_5420_) == 0)
{
lean_object* v_a_5421_; lean_object* v___x_5423_; uint8_t v_isShared_5424_; uint8_t v_isSharedCheck_5458_; 
v_a_5421_ = lean_ctor_get(v___x_5420_, 0);
v_isSharedCheck_5458_ = !lean_is_exclusive(v___x_5420_);
if (v_isSharedCheck_5458_ == 0)
{
v___x_5423_ = v___x_5420_;
v_isShared_5424_ = v_isSharedCheck_5458_;
goto v_resetjp_5422_;
}
else
{
lean_inc(v_a_5421_);
lean_dec(v___x_5420_);
v___x_5423_ = lean_box(0);
v_isShared_5424_ = v_isSharedCheck_5458_;
goto v_resetjp_5422_;
}
v_resetjp_5422_:
{
if (lean_obj_tag(v_a_5421_) == 0)
{
lean_object* v___x_5425_; lean_object* v___x_5427_; 
lean_del_object(v___x_5417_);
lean_dec(v_fst_5415_);
lean_del_object(v___x_5411_);
lean_dec(v_structId_5406_);
lean_dec(v_id_5405_);
lean_dec_ref(v_b_5388_);
lean_dec_ref(v_a_5387_);
v___x_5425_ = lean_box(0);
if (v_isShared_5424_ == 0)
{
lean_ctor_set(v___x_5423_, 0, v___x_5425_);
v___x_5427_ = v___x_5423_;
goto v_reusejp_5426_;
}
else
{
lean_object* v_reuseFailAlloc_5428_; 
v_reuseFailAlloc_5428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5428_, 0, v___x_5425_);
v___x_5427_ = v_reuseFailAlloc_5428_;
goto v_reusejp_5426_;
}
v_reusejp_5426_:
{
return v___x_5427_;
}
}
else
{
lean_object* v_val_5429_; lean_object* v___x_5430_; 
lean_del_object(v___x_5423_);
v_val_5429_ = lean_ctor_get(v_a_5421_, 0);
lean_inc(v_val_5429_);
lean_dec_ref_known(v_a_5421_, 1);
v___x_5430_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_5415_, v___x_5419_, v_structId_5406_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_);
if (lean_obj_tag(v___x_5430_) == 0)
{
lean_object* v_a_5431_; lean_object* v___x_5433_; uint8_t v_isShared_5434_; uint8_t v_isSharedCheck_5449_; 
v_a_5431_ = lean_ctor_get(v___x_5430_, 0);
v_isSharedCheck_5449_ = !lean_is_exclusive(v___x_5430_);
if (v_isSharedCheck_5449_ == 0)
{
v___x_5433_ = v___x_5430_;
v_isShared_5434_ = v_isSharedCheck_5449_;
goto v_resetjp_5432_;
}
else
{
lean_inc(v_a_5431_);
lean_dec(v___x_5430_);
v___x_5433_ = lean_box(0);
v_isShared_5434_ = v_isSharedCheck_5449_;
goto v_resetjp_5432_;
}
v_resetjp_5432_:
{
if (lean_obj_tag(v_a_5431_) == 0)
{
lean_object* v___x_5435_; lean_object* v___x_5437_; 
lean_dec(v_val_5429_);
lean_del_object(v___x_5417_);
lean_del_object(v___x_5411_);
lean_dec(v_structId_5406_);
lean_dec(v_id_5405_);
lean_dec_ref(v_b_5388_);
lean_dec_ref(v_a_5387_);
v___x_5435_ = lean_box(0);
if (v_isShared_5434_ == 0)
{
lean_ctor_set(v___x_5433_, 0, v___x_5435_);
v___x_5437_ = v___x_5433_;
goto v_reusejp_5436_;
}
else
{
lean_object* v_reuseFailAlloc_5438_; 
v_reuseFailAlloc_5438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5438_, 0, v___x_5435_);
v___x_5437_ = v_reuseFailAlloc_5438_;
goto v_reusejp_5436_;
}
v_reusejp_5436_:
{
return v___x_5437_;
}
}
else
{
lean_object* v_val_5439_; lean_object* v___x_5441_; 
lean_del_object(v___x_5433_);
v_val_5439_ = lean_ctor_get(v_a_5431_, 0);
lean_inc_n(v_val_5439_, 2);
lean_dec_ref_known(v_a_5431_, 1);
lean_inc(v_val_5429_);
if (v_isShared_5418_ == 0)
{
lean_ctor_set_tag(v___x_5417_, 3);
lean_ctor_set(v___x_5417_, 1, v_val_5439_);
lean_ctor_set(v___x_5417_, 0, v_val_5429_);
v___x_5441_ = v___x_5417_;
goto v_reusejp_5440_;
}
else
{
lean_object* v_reuseFailAlloc_5448_; 
v_reuseFailAlloc_5448_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5448_, 0, v_val_5429_);
lean_ctor_set(v_reuseFailAlloc_5448_, 1, v_val_5439_);
v___x_5441_ = v_reuseFailAlloc_5448_;
goto v_reusejp_5440_;
}
v_reusejp_5440_:
{
lean_object* v___x_5442_; lean_object* v___x_5443_; lean_object* v___x_5445_; 
v___x_5442_ = l_Lean_Grind_Linarith_Expr_norm(v___x_5441_);
v___x_5443_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_5443_, 0, v_a_5387_);
lean_ctor_set(v___x_5443_, 1, v_b_5388_);
lean_ctor_set(v___x_5443_, 2, v_id_5405_);
lean_ctor_set(v___x_5443_, 3, v_val_5429_);
lean_ctor_set(v___x_5443_, 4, v_val_5439_);
if (v_isShared_5412_ == 0)
{
lean_ctor_set(v___x_5411_, 1, v___x_5443_);
lean_ctor_set(v___x_5411_, 0, v___x_5442_);
v___x_5445_ = v___x_5411_;
goto v_reusejp_5444_;
}
else
{
lean_object* v_reuseFailAlloc_5447_; 
v_reuseFailAlloc_5447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5447_, 0, v___x_5442_);
lean_ctor_set(v_reuseFailAlloc_5447_, 1, v___x_5443_);
v___x_5445_ = v_reuseFailAlloc_5447_;
goto v_reusejp_5444_;
}
v_reusejp_5444_:
{
lean_object* v___x_5446_; 
v___x_5446_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_5445_, v_structId_5406_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_, v_a_5399_);
lean_dec(v_structId_5406_);
return v___x_5446_;
}
}
}
}
}
else
{
lean_object* v_a_5450_; lean_object* v___x_5452_; uint8_t v_isShared_5453_; uint8_t v_isSharedCheck_5457_; 
lean_dec(v_val_5429_);
lean_del_object(v___x_5417_);
lean_del_object(v___x_5411_);
lean_dec(v_structId_5406_);
lean_dec(v_id_5405_);
lean_dec_ref(v_b_5388_);
lean_dec_ref(v_a_5387_);
v_a_5450_ = lean_ctor_get(v___x_5430_, 0);
v_isSharedCheck_5457_ = !lean_is_exclusive(v___x_5430_);
if (v_isSharedCheck_5457_ == 0)
{
v___x_5452_ = v___x_5430_;
v_isShared_5453_ = v_isSharedCheck_5457_;
goto v_resetjp_5451_;
}
else
{
lean_inc(v_a_5450_);
lean_dec(v___x_5430_);
v___x_5452_ = lean_box(0);
v_isShared_5453_ = v_isSharedCheck_5457_;
goto v_resetjp_5451_;
}
v_resetjp_5451_:
{
lean_object* v___x_5455_; 
if (v_isShared_5453_ == 0)
{
v___x_5455_ = v___x_5452_;
goto v_reusejp_5454_;
}
else
{
lean_object* v_reuseFailAlloc_5456_; 
v_reuseFailAlloc_5456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5456_, 0, v_a_5450_);
v___x_5455_ = v_reuseFailAlloc_5456_;
goto v_reusejp_5454_;
}
v_reusejp_5454_:
{
return v___x_5455_;
}
}
}
}
}
}
else
{
lean_object* v_a_5459_; lean_object* v___x_5461_; uint8_t v_isShared_5462_; uint8_t v_isSharedCheck_5466_; 
lean_del_object(v___x_5417_);
lean_dec(v_fst_5415_);
lean_del_object(v___x_5411_);
lean_dec(v_structId_5406_);
lean_dec(v_id_5405_);
lean_dec_ref(v_b_5388_);
lean_dec_ref(v_a_5387_);
v_a_5459_ = lean_ctor_get(v___x_5420_, 0);
v_isSharedCheck_5466_ = !lean_is_exclusive(v___x_5420_);
if (v_isSharedCheck_5466_ == 0)
{
v___x_5461_ = v___x_5420_;
v_isShared_5462_ = v_isSharedCheck_5466_;
goto v_resetjp_5460_;
}
else
{
lean_inc(v_a_5459_);
lean_dec(v___x_5420_);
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
}
else
{
lean_object* v_a_5469_; lean_object* v___x_5471_; uint8_t v_isShared_5472_; uint8_t v_isSharedCheck_5476_; 
lean_del_object(v___x_5411_);
lean_dec(v_fst_5409_);
lean_dec(v_structId_5406_);
lean_dec(v_id_5405_);
lean_dec_ref(v_b_5388_);
lean_dec_ref(v_a_5387_);
v_a_5469_ = lean_ctor_get(v___x_5413_, 0);
v_isSharedCheck_5476_ = !lean_is_exclusive(v___x_5413_);
if (v_isSharedCheck_5476_ == 0)
{
v___x_5471_ = v___x_5413_;
v_isShared_5472_ = v_isSharedCheck_5476_;
goto v_resetjp_5470_;
}
else
{
lean_inc(v_a_5469_);
lean_dec(v___x_5413_);
v___x_5471_ = lean_box(0);
v_isShared_5472_ = v_isSharedCheck_5476_;
goto v_resetjp_5470_;
}
v_resetjp_5470_:
{
lean_object* v___x_5474_; 
if (v_isShared_5472_ == 0)
{
v___x_5474_ = v___x_5471_;
goto v_reusejp_5473_;
}
else
{
lean_object* v_reuseFailAlloc_5475_; 
v_reuseFailAlloc_5475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5475_, 0, v_a_5469_);
v___x_5474_ = v_reuseFailAlloc_5475_;
goto v_reusejp_5473_;
}
v_reusejp_5473_:
{
return v___x_5474_;
}
}
}
}
}
else
{
lean_object* v_a_5479_; lean_object* v___x_5481_; uint8_t v_isShared_5482_; uint8_t v_isSharedCheck_5486_; 
lean_dec(v_structId_5406_);
lean_dec(v_id_5405_);
lean_dec_ref(v_b_5388_);
lean_dec_ref(v_a_5387_);
v_a_5479_ = lean_ctor_get(v___x_5407_, 0);
v_isSharedCheck_5486_ = !lean_is_exclusive(v___x_5407_);
if (v_isSharedCheck_5486_ == 0)
{
v___x_5481_ = v___x_5407_;
v_isShared_5482_ = v_isSharedCheck_5486_;
goto v_resetjp_5480_;
}
else
{
lean_inc(v_a_5479_);
lean_dec(v___x_5407_);
v___x_5481_ = lean_box(0);
v_isShared_5482_ = v_isSharedCheck_5486_;
goto v_resetjp_5480_;
}
v_resetjp_5480_:
{
lean_object* v___x_5484_; 
if (v_isShared_5482_ == 0)
{
v___x_5484_ = v___x_5481_;
goto v_reusejp_5483_;
}
else
{
lean_object* v_reuseFailAlloc_5485_; 
v_reuseFailAlloc_5485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5485_, 0, v_a_5479_);
v___x_5484_ = v_reuseFailAlloc_5485_;
goto v_reusejp_5483_;
}
v_reusejp_5483_:
{
return v___x_5484_;
}
}
}
}
}
else
{
lean_object* v_a_5487_; lean_object* v___x_5489_; uint8_t v_isShared_5490_; uint8_t v_isSharedCheck_5494_; 
lean_dec_ref(v_b_5388_);
lean_dec_ref(v_a_5387_);
v_a_5487_ = lean_ctor_get(v___x_5401_, 0);
v_isSharedCheck_5494_ = !lean_is_exclusive(v___x_5401_);
if (v_isSharedCheck_5494_ == 0)
{
v___x_5489_ = v___x_5401_;
v_isShared_5490_ = v_isSharedCheck_5494_;
goto v_resetjp_5488_;
}
else
{
lean_inc(v_a_5487_);
lean_dec(v___x_5401_);
v___x_5489_ = lean_box(0);
v_isShared_5490_ = v_isSharedCheck_5494_;
goto v_resetjp_5488_;
}
v_resetjp_5488_:
{
lean_object* v___x_5492_; 
if (v_isShared_5490_ == 0)
{
v___x_5492_ = v___x_5489_;
goto v_reusejp_5491_;
}
else
{
lean_object* v_reuseFailAlloc_5493_; 
v_reuseFailAlloc_5493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5493_, 0, v_a_5487_);
v___x_5492_ = v_reuseFailAlloc_5493_;
goto v_reusejp_5491_;
}
v_reusejp_5491_:
{
return v___x_5492_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq___boxed(lean_object* v_a_5495_, lean_object* v_b_5496_, lean_object* v_a_5497_, lean_object* v_a_5498_, lean_object* v_a_5499_, lean_object* v_a_5500_, lean_object* v_a_5501_, lean_object* v_a_5502_, lean_object* v_a_5503_, lean_object* v_a_5504_, lean_object* v_a_5505_, lean_object* v_a_5506_, lean_object* v_a_5507_, lean_object* v_a_5508_){
_start:
{
lean_object* v_res_5509_; 
v_res_5509_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(v_a_5495_, v_b_5496_, v_a_5497_, v_a_5498_, v_a_5499_, v_a_5500_, v_a_5501_, v_a_5502_, v_a_5503_, v_a_5504_, v_a_5505_, v_a_5506_, v_a_5507_);
lean_dec(v_a_5507_);
lean_dec_ref(v_a_5506_);
lean_dec(v_a_5505_);
lean_dec_ref(v_a_5504_);
lean_dec(v_a_5503_);
lean_dec_ref(v_a_5502_);
lean_dec(v_a_5501_);
lean_dec_ref(v_a_5500_);
lean_dec(v_a_5499_);
lean_dec(v_a_5498_);
lean_dec(v_a_5497_);
return v_res_5509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(lean_object* v_a_5510_, lean_object* v_b_5511_, lean_object* v_a_5512_, lean_object* v_a_5513_, lean_object* v_a_5514_, lean_object* v_a_5515_, lean_object* v_a_5516_, lean_object* v_a_5517_, lean_object* v_a_5518_, lean_object* v_a_5519_, lean_object* v_a_5520_, lean_object* v_a_5521_){
_start:
{
lean_object* v___x_5523_; 
v___x_5523_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_5510_, v_b_5511_, v_a_5512_, v_a_5520_);
if (lean_obj_tag(v___x_5523_) == 0)
{
lean_object* v_a_5524_; 
v_a_5524_ = lean_ctor_get(v___x_5523_, 0);
lean_inc(v_a_5524_);
lean_dec_ref_known(v___x_5523_, 1);
if (lean_obj_tag(v_a_5524_) == 0)
{
lean_object* v___x_5525_; 
v___x_5525_ = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_5510_, v_b_5511_, v_a_5512_, v_a_5520_);
if (lean_obj_tag(v___x_5525_) == 0)
{
lean_object* v_a_5526_; lean_object* v___x_5528_; uint8_t v_isShared_5529_; uint8_t v_isSharedCheck_5536_; 
v_a_5526_ = lean_ctor_get(v___x_5525_, 0);
v_isSharedCheck_5536_ = !lean_is_exclusive(v___x_5525_);
if (v_isSharedCheck_5536_ == 0)
{
v___x_5528_ = v___x_5525_;
v_isShared_5529_ = v_isSharedCheck_5536_;
goto v_resetjp_5527_;
}
else
{
lean_inc(v_a_5526_);
lean_dec(v___x_5525_);
v___x_5528_ = lean_box(0);
v_isShared_5529_ = v_isSharedCheck_5536_;
goto v_resetjp_5527_;
}
v_resetjp_5527_:
{
if (lean_obj_tag(v_a_5526_) == 0)
{
lean_object* v___x_5530_; lean_object* v___x_5532_; 
lean_dec_ref(v_b_5511_);
lean_dec_ref(v_a_5510_);
v___x_5530_ = lean_box(0);
if (v_isShared_5529_ == 0)
{
lean_ctor_set(v___x_5528_, 0, v___x_5530_);
v___x_5532_ = v___x_5528_;
goto v_reusejp_5531_;
}
else
{
lean_object* v_reuseFailAlloc_5533_; 
v_reuseFailAlloc_5533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5533_, 0, v___x_5530_);
v___x_5532_ = v_reuseFailAlloc_5533_;
goto v_reusejp_5531_;
}
v_reusejp_5531_:
{
return v___x_5532_;
}
}
else
{
lean_object* v_val_5534_; lean_object* v___x_5535_; 
lean_del_object(v___x_5528_);
v_val_5534_ = lean_ctor_get(v_a_5526_, 0);
lean_inc(v_val_5534_);
lean_dec_ref_known(v_a_5526_, 1);
v___x_5535_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(v_a_5510_, v_b_5511_, v_val_5534_, v_a_5512_, v_a_5513_, v_a_5514_, v_a_5515_, v_a_5516_, v_a_5517_, v_a_5518_, v_a_5519_, v_a_5520_, v_a_5521_);
lean_dec(v_val_5534_);
return v___x_5535_;
}
}
}
else
{
lean_object* v_a_5537_; lean_object* v___x_5539_; uint8_t v_isShared_5540_; uint8_t v_isSharedCheck_5544_; 
lean_dec_ref(v_b_5511_);
lean_dec_ref(v_a_5510_);
v_a_5537_ = lean_ctor_get(v___x_5525_, 0);
v_isSharedCheck_5544_ = !lean_is_exclusive(v___x_5525_);
if (v_isSharedCheck_5544_ == 0)
{
v___x_5539_ = v___x_5525_;
v_isShared_5540_ = v_isSharedCheck_5544_;
goto v_resetjp_5538_;
}
else
{
lean_inc(v_a_5537_);
lean_dec(v___x_5525_);
v___x_5539_ = lean_box(0);
v_isShared_5540_ = v_isSharedCheck_5544_;
goto v_resetjp_5538_;
}
v_resetjp_5538_:
{
lean_object* v___x_5542_; 
if (v_isShared_5540_ == 0)
{
v___x_5542_ = v___x_5539_;
goto v_reusejp_5541_;
}
else
{
lean_object* v_reuseFailAlloc_5543_; 
v_reuseFailAlloc_5543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5543_, 0, v_a_5537_);
v___x_5542_ = v_reuseFailAlloc_5543_;
goto v_reusejp_5541_;
}
v_reusejp_5541_:
{
return v___x_5542_;
}
}
}
}
else
{
lean_object* v_val_5545_; lean_object* v___x_5546_; 
v_val_5545_ = lean_ctor_get(v_a_5524_, 0);
lean_inc(v_val_5545_);
lean_dec_ref_known(v_a_5524_, 1);
v___x_5546_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_5545_, v_a_5512_, v_a_5513_, v_a_5514_, v_a_5515_, v_a_5516_, v_a_5517_, v_a_5518_, v_a_5519_, v_a_5520_, v_a_5521_);
if (lean_obj_tag(v___x_5546_) == 0)
{
lean_object* v_a_5547_; uint8_t v___x_5548_; 
v_a_5547_ = lean_ctor_get(v___x_5546_, 0);
lean_inc(v_a_5547_);
lean_dec_ref_known(v___x_5546_, 1);
v___x_5548_ = lean_unbox(v_a_5547_);
lean_dec(v_a_5547_);
if (v___x_5548_ == 0)
{
lean_object* v___x_5549_; 
v___x_5549_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(v_a_5510_, v_b_5511_, v_val_5545_, v_a_5512_, v_a_5513_, v_a_5514_, v_a_5515_, v_a_5516_, v_a_5517_, v_a_5518_, v_a_5519_, v_a_5520_, v_a_5521_);
lean_dec(v_val_5545_);
return v___x_5549_;
}
else
{
lean_object* v___x_5550_; 
v___x_5550_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(v_a_5510_, v_b_5511_, v_val_5545_, v_a_5512_, v_a_5513_, v_a_5514_, v_a_5515_, v_a_5516_, v_a_5517_, v_a_5518_, v_a_5519_, v_a_5520_, v_a_5521_);
lean_dec(v_val_5545_);
return v___x_5550_;
}
}
else
{
lean_object* v_a_5551_; lean_object* v___x_5553_; uint8_t v_isShared_5554_; uint8_t v_isSharedCheck_5558_; 
lean_dec(v_val_5545_);
lean_dec_ref(v_b_5511_);
lean_dec_ref(v_a_5510_);
v_a_5551_ = lean_ctor_get(v___x_5546_, 0);
v_isSharedCheck_5558_ = !lean_is_exclusive(v___x_5546_);
if (v_isSharedCheck_5558_ == 0)
{
v___x_5553_ = v___x_5546_;
v_isShared_5554_ = v_isSharedCheck_5558_;
goto v_resetjp_5552_;
}
else
{
lean_inc(v_a_5551_);
lean_dec(v___x_5546_);
v___x_5553_ = lean_box(0);
v_isShared_5554_ = v_isSharedCheck_5558_;
goto v_resetjp_5552_;
}
v_resetjp_5552_:
{
lean_object* v___x_5556_; 
if (v_isShared_5554_ == 0)
{
v___x_5556_ = v___x_5553_;
goto v_reusejp_5555_;
}
else
{
lean_object* v_reuseFailAlloc_5557_; 
v_reuseFailAlloc_5557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5557_, 0, v_a_5551_);
v___x_5556_ = v_reuseFailAlloc_5557_;
goto v_reusejp_5555_;
}
v_reusejp_5555_:
{
return v___x_5556_;
}
}
}
}
}
else
{
lean_object* v_a_5559_; lean_object* v___x_5561_; uint8_t v_isShared_5562_; uint8_t v_isSharedCheck_5566_; 
lean_dec_ref(v_b_5511_);
lean_dec_ref(v_a_5510_);
v_a_5559_ = lean_ctor_get(v___x_5523_, 0);
v_isSharedCheck_5566_ = !lean_is_exclusive(v___x_5523_);
if (v_isSharedCheck_5566_ == 0)
{
v___x_5561_ = v___x_5523_;
v_isShared_5562_ = v_isSharedCheck_5566_;
goto v_resetjp_5560_;
}
else
{
lean_inc(v_a_5559_);
lean_dec(v___x_5523_);
v___x_5561_ = lean_box(0);
v_isShared_5562_ = v_isSharedCheck_5566_;
goto v_resetjp_5560_;
}
v_resetjp_5560_:
{
lean_object* v___x_5564_; 
if (v_isShared_5562_ == 0)
{
v___x_5564_ = v___x_5561_;
goto v_reusejp_5563_;
}
else
{
lean_object* v_reuseFailAlloc_5565_; 
v_reuseFailAlloc_5565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5565_, 0, v_a_5559_);
v___x_5564_ = v_reuseFailAlloc_5565_;
goto v_reusejp_5563_;
}
v_reusejp_5563_:
{
return v___x_5564_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewDiseq___boxed(lean_object* v_a_5567_, lean_object* v_b_5568_, lean_object* v_a_5569_, lean_object* v_a_5570_, lean_object* v_a_5571_, lean_object* v_a_5572_, lean_object* v_a_5573_, lean_object* v_a_5574_, lean_object* v_a_5575_, lean_object* v_a_5576_, lean_object* v_a_5577_, lean_object* v_a_5578_, lean_object* v_a_5579_){
_start:
{
lean_object* v_res_5580_; 
v_res_5580_ = l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(v_a_5567_, v_b_5568_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_, v_a_5575_, v_a_5576_, v_a_5577_, v_a_5578_);
lean_dec(v_a_5578_);
lean_dec_ref(v_a_5577_);
lean_dec(v_a_5576_);
lean_dec_ref(v_a_5575_);
lean_dec(v_a_5574_);
lean_dec_ref(v_a_5573_);
lean_dec(v_a_5572_);
lean_dec_ref(v_a_5571_);
lean_dec(v_a_5570_);
lean_dec(v_a_5569_);
return v_res_5580_;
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
