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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_combine(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Grind_Linarith_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setInconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_RingEqCnstr_cleanupDenominators(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Grind_CommRing_Poly_toIntModuleExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_reify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Expr_norm(lean_object*);
uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_RingDiseqCnstr_cleanupDenominators(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_ofNatModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_propagateImpEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__3_value),LEAN_SCALAR_PTR_LITERAL(206, 233, 164, 186, 216, 210, 242, 163)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind linarith` internal error, structure is not an ordered int module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`grind linarith` internal error, structure is not an ordered module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__1_value),LEAN_SCALAR_PTR_LITERAL(96, 234, 54, 186, 23, 232, 175, 83)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_processNewEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(lean_object* v_k_3_, lean_object* v_x_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v___x_19_; 
v___x_17_ = l_Lean_instInhabitedExpr;
v___x_18_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_19_ = lean_int_dec_eq(v_k_3_, v___x_18_);
if (v___x_19_ == 0)
{
lean_object* v___y_20_; uint8_t v___y_21_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
v___y_20_ = _res.v0;
v___y_21_ = _res.v1;
}
if (v___y_21_ == 0)
{
lean_object* v___y_22_; uint8_t v___y_23_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
v___y_22_ = _res.v0;
v___y_23_ = _res.v1;
}
if (v___y_23_ == 0)
{
lean_object* v_vars_24_; lean_object* v_zsmulFn_25_; lean_object* v_size_26_; lean_object* v___x_27_; lean_object* v___y_29_; uint8_t v___x_32_; 
v_vars_24_ = lean_ctor_get(v___y_22_, 30);
lean_inc_ref(v_vars_24_);
lean_dec(v___y_22_);
v_zsmulFn_25_ = lean_ctor_get(v___y_20_, 23);
lean_inc_ref(v_zsmulFn_25_);
lean_dec(v___y_20_);
v_size_26_ = lean_ctor_get(v_vars_24_, 2);
v___x_27_ = l_Lean_mkIntLit(v_k_3_);
v___x_32_ = lean_nat_dec_lt(v_x_4_, v_size_26_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; 
lean_dec_ref(v_vars_24_);
v___x_33_ = l_outOfBounds___redArg(v___x_17_);
v___y_29_ = v___x_33_;
goto v___jp_28_;
}
else
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_PersistentArray_get_x21___redArg(v___x_17_, v_vars_24_, v_x_4_);
lean_dec_ref(v_vars_24_);
v___y_29_ = v___x_34_;
goto v___jp_28_;
}
v___jp_28_:
{
lean_object* v___x_30_; uint8_t v_tag_31_; 
v___x_30_ = l_Lean_mkAppB(v_zsmulFn_25_, v___x_27_, v___y_29_);
v_tag_31_ = 0;
struct lean_results_1 _res = {v___x_30_, v_tag_31_};
return _res;
}
}
else
{
uint8_t v_tag_35_; 
lean_dec(v___y_20_);
v_tag_35_ = 1;
struct lean_results_1 _res = {v___y_22_, v_tag_35_};
return _res;
}
}
else
{
uint8_t v_tag_36_; 
v_tag_36_ = 1;
struct lean_results_1 _res = {v___y_20_, v_tag_36_};
return _res;
}
}
else
{
lean_object* v___y_37_; uint8_t v___y_38_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
lean_object* v_vars_39_; lean_object* v_size_40_; uint8_t v___x_41_; 
v_vars_39_ = lean_ctor_get(v___y_37_, 30);
lean_inc_ref(v_vars_39_);
lean_dec(v___y_37_);
v_size_40_ = lean_ctor_get(v_vars_39_, 2);
v___x_41_ = lean_nat_dec_lt(v_x_4_, v_size_40_);
if (v___x_41_ == 0)
{
lean_object* v___x_42_; uint8_t v_tag_43_; 
lean_dec_ref(v_vars_39_);
v___x_42_ = l_outOfBounds___redArg(v___x_17_);
v_tag_43_ = 0;
struct lean_results_1 _res = {v___x_42_, v_tag_43_};
return _res;
}
else
{
lean_object* v___x_44_; uint8_t v_tag_45_; 
v___x_44_ = l_Lean_PersistentArray_get_x21___redArg(v___x_17_, v_vars_39_, v_x_4_);
lean_dec_ref(v_vars_39_);
v_tag_45_ = 0;
struct lean_results_1 _res = {v___x_44_, v_tag_45_};
return _res;
}
}
else
{
uint8_t v_tag_46_; 
v_tag_46_ = 1;
struct lean_results_1 _res = {v___y_37_, v_tag_46_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___boxed(lean_object* v_k_47_, lean_object* v_x_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_47_, v_x_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec(v___y_50_);
lean_dec(v___y_49_);
lean_dec(v_x_48_);
lean_dec(v_k_47_);
return v_res_61_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(lean_object* v_p_62_, lean_object* v_acc_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
if (!lean_is_scalar(v_p_62_))
{
lean_object* v_k_77_; lean_object* v_v_78_; lean_object* v_p_79_; lean_object* v___y_80_; uint8_t v___y_81_; 
v_k_77_ = lean_ctor_get(v_p_62_, 0);
v_v_78_ = lean_ctor_get(v_p_62_, 1);
v_p_79_ = lean_ctor_get(v_p_62_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
v___y_80_ = _res.v0;
v___y_81_ = _res.v1;
}
if (v___y_81_ == 0)
{
lean_object* v___y_82_; uint8_t v___y_83_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_77_, v_v_78_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
lean_object* v_addFn_84_; lean_object* v___x_85_; 
v_addFn_84_ = lean_ctor_get(v___y_80_, 22);
lean_inc_ref(v_addFn_84_);
lean_dec(v___y_80_);
v___x_85_ = l_Lean_mkAppB(v_addFn_84_, v_acc_63_, v___y_82_);
v_p_62_ = v_p_79_;
v_acc_63_ = v___x_85_;
goto _start;
}
else
{
lean_dec(v___y_80_);
lean_dec_ref(v_acc_63_);
struct lean_results_1 _res = {v___y_82_, v___y_83_};
return _res;
}
}
else
{
uint8_t v_tag_88_; 
lean_dec_ref(v_acc_63_);
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_80_, v_tag_88_};
return _res;
}
}
else
{
uint8_t v_tag_76_; 
v_tag_76_ = 0;
struct lean_results_1 _res = {v_acc_63_, v_tag_76_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1___boxed(lean_object* v_p_89_, lean_object* v_acc_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(v_p_89_, v_acc_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec(v___y_92_);
lean_dec(v___y_91_);
lean_dec(v_p_89_);
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(lean_object* v_p_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
if (!lean_is_scalar(v_p_104_))
{
lean_object* v_k_122_; lean_object* v_v_123_; lean_object* v_p_124_; lean_object* v___y_125_; uint8_t v___y_126_; 
v_k_122_ = lean_ctor_get(v_p_104_, 0);
v_v_123_ = lean_ctor_get(v_p_104_, 1);
v_p_124_ = lean_ctor_get(v_p_104_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0(v_k_122_, v_v_123_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
if (v___y_126_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__1(v_p_124_, v___y_125_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
}
else
{
struct lean_results_1 _res = {v___y_125_, v___y_126_};
return _res;
}
}
else
{
lean_object* v___y_117_; uint8_t v___y_118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
lean_object* v_zero_119_; uint8_t v_tag_120_; 
v_zero_119_ = lean_ctor_get(v___y_117_, 17);
lean_inc_ref(v_zero_119_);
lean_dec(v___y_117_);
v_tag_120_ = 0;
struct lean_results_1 _res = {v_zero_119_, v_tag_120_};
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
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0___boxed(lean_object* v_p_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
lean_object* v_res_142_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
lean_dec(v___y_140_);
lean_dec_ref(v___y_139_);
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec(v___y_131_);
lean_dec(v___y_130_);
lean_dec(v_p_129_);
return v_res_142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(lean_object* v_a_146_, lean_object* v_b_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
lean_object* v___y_160_; uint8_t v___y_161_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (v___y_161_ == 0)
{
lean_object* v_type_162_; lean_object* v_u_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v_tag_170_; 
v_type_162_ = lean_ctor_get(v___y_160_, 2);
lean_inc_ref(v_type_162_);
v_u_163_ = lean_ctor_get(v___y_160_, 3);
lean_inc(v_u_163_);
lean_dec(v___y_160_);
v___x_164_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___closed__1));
v___x_165_ = l_Lean_Level_succ___override(v_u_163_);
v___x_166_ = lean_box(0);
v___x_167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_165_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
v___x_168_ = l_Lean_mkConst(v___x_164_, v___x_167_);
v___x_169_ = l_Lean_mkApp3(v___x_168_, v_type_162_, v_a_146_, v_b_147_);
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_169_, v_tag_170_};
return _res;
}
else
{
uint8_t v_tag_171_; 
lean_dec_ref(v_b_147_);
lean_dec_ref(v_a_146_);
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_160_, v_tag_171_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3___boxed(lean_object* v_a_172_, lean_object* v_b_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(v_a_172_, v_b_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_);
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
lean_dec(v___y_176_);
lean_dec(v___y_175_);
lean_dec(v___y_174_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(lean_object* v_c_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
lean_object* v_p_200_; lean_object* v___y_201_; uint8_t v___y_202_; 
v_p_200_ = lean_ctor_get(v_c_187_, 0);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_200_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
if (v___y_202_ == 0)
{
lean_object* v___y_203_; uint8_t v___y_204_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
v___y_203_ = _res.v0;
v___y_204_ = _res.v1;
}
if (v___y_204_ == 0)
{
lean_object* v_ofNatZero_205_; 
v_ofNatZero_205_ = lean_ctor_get(v___y_203_, 18);
lean_inc_ref(v_ofNatZero_205_);
lean_dec(v___y_203_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(v___y_201_, v_ofNatZero_205_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
}
else
{
uint8_t v_tag_208_; 
lean_dec(v___y_201_);
v_tag_208_ = 1;
struct lean_results_1 _res = {v___y_203_, v_tag_208_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_201_, v___y_202_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1___boxed(lean_object* v_c_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v___y_220_);
lean_dec_ref(v___y_219_);
lean_dec(v___y_218_);
lean_dec_ref(v___y_217_);
lean_dec(v___y_216_);
lean_dec_ref(v___y_215_);
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec(v___y_211_);
lean_dec(v___y_210_);
lean_dec_ref(v_c_209_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(lean_object* v_msgData_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
lean_object* v___x_229_; lean_object* v_env_230_; uint8_t v___x_231_; lean_object* v_env_232_; lean_object* v___x_233_; lean_object* v_toCold_234_; lean_object* v_mctx_235_; lean_object* v_lctx_236_; lean_object* v_options_237_; lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v_tag_240_; 
v___x_229_ = lean_st_ref_get(v___y_227_);
v_env_230_ = lean_ctor_get(v___x_229_, 0);
lean_inc_ref(v_env_230_);
lean_dec(v___x_229_);
v___x_231_ = 0;
v_env_232_ = l_Lean_Environment_setRecordingDeps(v_env_230_, v___x_231_);
v___x_233_ = lean_st_ref_get(v___y_225_);
v_toCold_234_ = lean_ctor_get(v___y_226_, 0);
v_mctx_235_ = lean_ctor_get(v___x_233_, 0);
lean_inc_ref(v_mctx_235_);
lean_dec(v___x_233_);
v_lctx_236_ = lean_ctor_get(v___y_224_, 2);
v_options_237_ = lean_ctor_get(v_toCold_234_, 2);
lean_inc_ref(v_options_237_);
lean_inc_ref(v_lctx_236_);
v___x_238_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_238_, 0, v_env_232_);
lean_ctor_set(v___x_238_, 1, v_mctx_235_);
lean_ctor_set(v___x_238_, 2, v_lctx_236_);
lean_ctor_set(v___x_238_, 3, v_options_237_);
v___x_239_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v_msgData_223_);
v_tag_240_ = 0;
struct lean_results_1 _res = {v___x_239_, v_tag_240_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5___boxed(lean_object* v_msgData_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msgData_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v___y_245_);
lean_dec_ref(v___y_244_);
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(lean_object* v_cls_251_, lean_object* v_msg_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_ref_258_; lean_object* v___y_259_; uint8_t v___y_260_; lean_object* v___x_261_; lean_object* v_traceState_262_; lean_object* v_env_263_; lean_object* v_nextMacroScope_264_; lean_object* v_ngen_265_; lean_object* v_auxDeclNGen_266_; lean_object* v_cache_267_; lean_object* v_recordedDeps_268_; lean_object* v_messages_269_; lean_object* v_infoState_270_; lean_object* v_snapshotTasks_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_299_; 
v_ref_258_ = lean_ctor_get(v___y_255_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msg_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
v___x_261_ = lean_st_ref_take(v___y_256_);
v_traceState_262_ = lean_ctor_get(v___x_261_, 4);
v_env_263_ = lean_ctor_get(v___x_261_, 0);
v_nextMacroScope_264_ = lean_ctor_get(v___x_261_, 1);
v_ngen_265_ = lean_ctor_get(v___x_261_, 2);
v_auxDeclNGen_266_ = lean_ctor_get(v___x_261_, 3);
v_cache_267_ = lean_ctor_get(v___x_261_, 5);
v_recordedDeps_268_ = lean_ctor_get(v___x_261_, 6);
v_messages_269_ = lean_ctor_get(v___x_261_, 7);
v_infoState_270_ = lean_ctor_get(v___x_261_, 8);
v_snapshotTasks_271_ = lean_ctor_get(v___x_261_, 9);
v_isSharedCheck_299_ = !lean_is_exclusive(v___x_261_);
if (v_isSharedCheck_299_ == 0)
{
v___x_273_ = v___x_261_;
v_isShared_274_ = v_isSharedCheck_299_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_snapshotTasks_271_);
lean_inc(v_infoState_270_);
lean_inc(v_messages_269_);
lean_inc(v_recordedDeps_268_);
lean_inc(v_cache_267_);
lean_inc(v_traceState_262_);
lean_inc(v_auxDeclNGen_266_);
lean_inc(v_ngen_265_);
lean_inc(v_nextMacroScope_264_);
lean_inc(v_env_263_);
lean_dec(v___x_261_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_299_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
uint64_t v_tid_275_; lean_object* v_traces_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_298_; 
v_tid_275_ = lean_ctor_get_uint64(v_traceState_262_, sizeof(void*)*1);
v_traces_276_ = lean_ctor_get(v_traceState_262_, 0);
v_isSharedCheck_298_ = !lean_is_exclusive(v_traceState_262_);
if (v_isSharedCheck_298_ == 0)
{
v___x_278_ = v_traceState_262_;
v_isShared_279_ = v_isSharedCheck_298_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_traces_276_);
lean_dec(v_traceState_262_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_298_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_280_; lean_object* v___x_281_; double v___x_282_; uint8_t v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_291_; 
v___x_280_ = lean_box(0);
v___x_281_ = lean_box(0);
v___x_282_ = lean_float_of_bits(0ULL);
v___x_283_ = 0;
v___x_284_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__0));
v___x_285_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_285_, 0, v_cls_251_);
lean_ctor_set(v___x_285_, 1, v___x_281_);
lean_ctor_set(v___x_285_, 2, v___x_284_);
lean_ctor_set_float(v___x_285_, sizeof(void*)*3, v___x_282_);
lean_ctor_set_float(v___x_285_, sizeof(void*)*3 + 8, v___x_282_);
lean_ctor_set_uint8(v___x_285_, sizeof(void*)*3 + 16, v___x_283_);
v___x_286_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___closed__1));
v___x_287_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_287_, 0, v___x_285_);
lean_ctor_set(v___x_287_, 1, v___y_259_);
lean_ctor_set(v___x_287_, 2, v___x_286_);
lean_inc(v_ref_258_);
v___x_288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_288_, 0, v_ref_258_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
v___x_289_ = l_Lean_PersistentArray_push___redArg(v_traces_276_, v___x_288_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 0, v___x_289_);
v___x_291_ = v___x_278_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_289_);
lean_ctor_set_uint64(v_reuseFailAlloc_297_, sizeof(void*)*1, v_tid_275_);
v___x_291_ = v_reuseFailAlloc_297_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
lean_object* v___x_293_; 
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 4, v___x_291_);
v___x_293_ = v___x_273_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_env_263_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_nextMacroScope_264_);
lean_ctor_set(v_reuseFailAlloc_296_, 2, v_ngen_265_);
lean_ctor_set(v_reuseFailAlloc_296_, 3, v_auxDeclNGen_266_);
lean_ctor_set(v_reuseFailAlloc_296_, 4, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_296_, 5, v_cache_267_);
lean_ctor_set(v_reuseFailAlloc_296_, 6, v_recordedDeps_268_);
lean_ctor_set(v_reuseFailAlloc_296_, 7, v_messages_269_);
lean_ctor_set(v_reuseFailAlloc_296_, 8, v_infoState_270_);
lean_ctor_set(v_reuseFailAlloc_296_, 9, v_snapshotTasks_271_);
v___x_293_ = v_reuseFailAlloc_296_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
lean_object* v___x_294_; uint8_t v_tag_295_; 
v___x_294_ = lean_st_ref_put(v___y_256_, v___x_293_);
v_tag_295_ = 0;
struct lean_results_1 _res = {v___x_280_, v_tag_295_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg___boxed(lean_object* v_cls_300_, lean_object* v_msg_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_){
_start:
{
lean_object* v_res_307_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_300_, v_msg_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_);
v_res_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_307_, 0, _res.v0);
}
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
return v_res_307_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_320_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_321_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_322_ = l_Lean_Name_append(v___x_321_, v___x_320_);
return v___x_322_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_324_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__8));
v___x_325_ = l_Lean_stringToMessageData(v___x_324_);
return v___x_325_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(lean_object* v_p_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v___y_339_; uint8_t v___y_340_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v___y_339_ = _res.v0;
v___y_340_ = _res.v1;
}
if (v___y_340_ == 0)
{
if (lean_obj_tag(v___y_339_) == 1)
{
lean_object* v_val_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_419_; 
v_val_341_ = lean_ctor_get(v___y_339_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___y_339_);
if (v_isSharedCheck_419_ == 0)
{
v___x_343_ = v___y_339_;
v_isShared_344_ = v_isSharedCheck_419_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_val_341_);
lean_dec(v___y_339_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_419_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v_snd_345_; lean_object* v_snd_346_; lean_object* v_toCold_347_; lean_object* v_options_348_; lean_object* v_fst_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_417_; 
v_snd_345_ = lean_ctor_get(v_val_341_, 1);
lean_inc(v_snd_345_);
v_snd_346_ = lean_ctor_get(v_snd_345_, 1);
lean_inc(v_snd_346_);
v_toCold_347_ = lean_ctor_get(v_a_336_, 0);
v_options_348_ = lean_ctor_get(v_toCold_347_, 2);
v_fst_349_ = lean_ctor_get(v_val_341_, 0);
v_isSharedCheck_417_ = !lean_is_exclusive(v_val_341_);
if (v_isSharedCheck_417_ == 0)
{
lean_object* v_unused_418_; 
v_unused_418_ = lean_ctor_get(v_val_341_, 1);
lean_dec(v_unused_418_);
v___x_351_ = v_val_341_;
v_isShared_352_ = v_isSharedCheck_417_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_fst_349_);
lean_dec(v_val_341_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_417_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v_fst_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_415_; 
v_fst_353_ = lean_ctor_get(v_snd_345_, 0);
v_isSharedCheck_415_ = !lean_is_exclusive(v_snd_345_);
if (v_isSharedCheck_415_ == 0)
{
lean_object* v_unused_416_; 
v_unused_416_ = lean_ctor_get(v_snd_345_, 1);
lean_dec(v_unused_416_);
v___x_355_ = v_snd_345_;
v_isShared_356_ = v_isSharedCheck_415_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_fst_353_);
lean_dec(v_snd_345_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_415_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v_p_357_; lean_object* v_inheritedTraceOptions_358_; uint8_t v_hasTrace_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v_p_357_ = lean_ctor_get(v_snd_346_, 0);
v_inheritedTraceOptions_358_ = lean_ctor_get(v_toCold_347_, 11);
v_hasTrace_359_ = lean_ctor_get_uint8(v_options_348_, sizeof(void*)*1);
v___x_360_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_357_, v_fst_353_);
lean_inc(v_p_326_);
v___x_361_ = l_Lean_Grind_Linarith_Poly_mul(v_p_326_, v___x_360_);
v___x_362_ = lean_int_neg(v_fst_349_);
lean_inc(v_p_357_);
v___x_363_ = l_Lean_Grind_Linarith_Poly_mul(v_p_357_, v___x_362_);
lean_dec(v___x_362_);
v___x_364_ = l_Lean_Grind_Linarith_Poly_combine(v___x_361_, v___x_363_);
if (v_hasTrace_359_ == 0)
{
lean_dec(v___x_360_);
lean_dec(v_fst_349_);
lean_dec(v_p_326_);
goto v___jp_365_;
}
else
{
lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_376_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_377_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_378_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_358_, v_options_348_, v___x_377_);
if (v___x_378_ == 0)
{
lean_dec(v___x_360_);
lean_dec(v_fst_349_);
lean_dec(v_p_326_);
goto v___jp_365_;
}
else
{
lean_object* v___y_379_; uint8_t v___y_380_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
lean_dec(v_p_326_);
if (v___y_380_ == 0)
{
lean_object* v___y_381_; uint8_t v___y_382_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_353_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
if (v___y_382_ == 0)
{
lean_object* v___y_383_; uint8_t v___y_384_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_snd_346_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v___y_383_ = _res.v0;
v___y_384_ = _res.v1;
}
if (v___y_384_ == 0)
{
lean_object* v___y_385_; uint8_t v___y_386_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v___x_364_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v___y_385_ = _res.v0;
v___y_386_ = _res.v1;
}
if (v___y_386_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___y_408_; uint8_t v___y_409_; 
v___x_387_ = l_Lean_MessageData_ofExpr(v___y_379_);
v___x_388_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_389_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_387_);
lean_ctor_set(v___x_389_, 1, v___x_388_);
v___x_390_ = l_Int_repr(v_fst_349_);
lean_dec(v_fst_349_);
v___x_391_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
v___x_392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
v___x_393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_389_);
lean_ctor_set(v___x_393_, 1, v___x_392_);
v___x_394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_394_, 0, v___x_393_);
lean_ctor_set(v___x_394_, 1, v___x_388_);
v___x_395_ = l_Lean_MessageData_ofExpr(v___y_381_);
v___x_396_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_396_, 0, v___x_394_);
lean_ctor_set(v___x_396_, 1, v___x_395_);
v___x_397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v___x_388_);
v___x_398_ = l_Lean_MessageData_ofExpr(v___y_383_);
v___x_399_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_397_);
lean_ctor_set(v___x_399_, 1, v___x_398_);
v___x_400_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set(v___x_400_, 1, v___x_388_);
v___x_401_ = l_Int_repr(v___x_360_);
lean_dec(v___x_360_);
v___x_402_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
v___x_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
v___x_404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_400_);
lean_ctor_set(v___x_404_, 1, v___x_403_);
v___x_405_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_405_, 0, v___x_404_);
lean_ctor_set(v___x_405_, 1, v___x_388_);
v___x_406_ = l_Lean_MessageData_ofExpr(v___y_385_);
v___x_407_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_405_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_376_, v___x_407_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
if (v___y_409_ == 0)
{
lean_dec(v___y_408_);
goto v___jp_365_;
}
else
{
uint8_t v_tag_410_; 
lean_dec(v___x_364_);
lean_del_object(v___x_355_);
lean_dec(v_fst_353_);
lean_del_object(v___x_351_);
lean_dec(v_snd_346_);
lean_del_object(v___x_343_);
v_tag_410_ = 1;
struct lean_results_1 _res = {v___y_408_, v_tag_410_};
return _res;
}
}
else
{
uint8_t v_tag_411_; 
lean_dec(v___y_383_);
lean_dec(v___y_381_);
lean_dec(v___y_379_);
lean_dec(v___x_364_);
lean_dec(v___x_360_);
lean_del_object(v___x_355_);
lean_dec(v_fst_353_);
lean_del_object(v___x_351_);
lean_dec(v_fst_349_);
lean_dec(v_snd_346_);
lean_del_object(v___x_343_);
v_tag_411_ = 1;
struct lean_results_1 _res = {v___y_385_, v_tag_411_};
return _res;
}
}
else
{
uint8_t v_tag_412_; 
lean_dec(v___y_381_);
lean_dec(v___y_379_);
lean_dec(v___x_364_);
lean_dec(v___x_360_);
lean_del_object(v___x_355_);
lean_dec(v_fst_353_);
lean_del_object(v___x_351_);
lean_dec(v_fst_349_);
lean_dec(v_snd_346_);
lean_del_object(v___x_343_);
v_tag_412_ = 1;
struct lean_results_1 _res = {v___y_383_, v_tag_412_};
return _res;
}
}
else
{
uint8_t v_tag_413_; 
lean_dec(v___y_379_);
lean_dec(v___x_364_);
lean_dec(v___x_360_);
lean_del_object(v___x_355_);
lean_dec(v_fst_353_);
lean_del_object(v___x_351_);
lean_dec(v_fst_349_);
lean_dec(v_snd_346_);
lean_del_object(v___x_343_);
v_tag_413_ = 1;
struct lean_results_1 _res = {v___y_381_, v_tag_413_};
return _res;
}
}
else
{
uint8_t v_tag_414_; 
lean_dec(v___x_364_);
lean_dec(v___x_360_);
lean_del_object(v___x_355_);
lean_dec(v_fst_353_);
lean_del_object(v___x_351_);
lean_dec(v_fst_349_);
lean_dec(v_snd_346_);
lean_del_object(v___x_343_);
v_tag_414_ = 1;
struct lean_results_1 _res = {v___y_379_, v_tag_414_};
return _res;
}
}
}
v___jp_365_:
{
lean_object* v___x_367_; 
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 1, v___x_364_);
lean_ctor_set(v___x_355_, 0, v_snd_346_);
v___x_367_ = v___x_355_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_snd_346_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v___x_364_);
v___x_367_ = v_reuseFailAlloc_375_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
lean_object* v___x_369_; 
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 1, v___x_367_);
lean_ctor_set(v___x_351_, 0, v_fst_353_);
v___x_369_ = v___x_351_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_fst_353_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v___x_367_);
v___x_369_ = v_reuseFailAlloc_374_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_371_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 0, v___x_369_);
v___x_371_ = v___x_343_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_369_);
v___x_371_ = v_reuseFailAlloc_373_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
uint8_t v_tag_372_; 
v_tag_372_ = 0;
struct lean_results_1 _res = {v___x_371_, v_tag_372_};
return _res;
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
lean_object* v___x_420_; uint8_t v_tag_421_; 
lean_dec(v___y_339_);
lean_dec(v_p_326_);
v___x_420_ = lean_box(0);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___x_420_, v_tag_421_};
return _res;
}
}
else
{
uint8_t v_tag_422_; 
lean_dec(v_p_326_);
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_339_, v_tag_422_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___boxed(lean_object* v_p_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(v_p_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_a_430_);
lean_dec_ref(v_a_429_);
lean_dec(v_a_428_);
lean_dec_ref(v_a_427_);
lean_dec(v_a_426_);
lean_dec(v_a_425_);
lean_dec(v_a_424_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(lean_object* v_cls_437_, lean_object* v_msg_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_437_, v_msg_438_, v___y_446_, v___y_447_, v___y_448_, v___y_449_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___boxed(lean_object* v_cls_453_, lean_object* v_msg_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2(v_cls_453_, v_msg_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec(v___y_456_);
lean_dec(v___y_455_);
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(lean_object* v_c_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_){
_start:
{
lean_object* v_p_481_; lean_object* v___y_482_; uint8_t v___y_483_; 
v_p_481_ = lean_ctor_get(v_c_468_, 0);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_481_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
lean_object* v___y_484_; uint8_t v___y_485_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
if (v___y_485_ == 0)
{
lean_object* v_ofNatZero_486_; lean_object* v___y_487_; uint8_t v___y_488_; 
v_ofNatZero_486_ = lean_ctor_get(v___y_484_, 18);
lean_inc_ref(v_ofNatZero_486_);
lean_dec(v___y_484_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1_spec__3(v___y_482_, v_ofNatZero_486_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
if (v___y_488_ == 0)
{
lean_object* v___x_489_; uint8_t v_tag_490_; 
v___x_489_ = l_Lean_mkNot(v___y_487_);
v_tag_490_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_490_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_487_, v___y_488_};
return _res;
}
}
else
{
uint8_t v_tag_491_; 
lean_dec(v___y_482_);
v_tag_491_ = 1;
struct lean_results_1 _res = {v___y_484_, v_tag_491_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_482_, v___y_483_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0___boxed(lean_object* v_c_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_){
_start:
{
lean_object* v_res_505_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_);
v_res_505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_505_, 0, _res.v0);
}
lean_dec(v___y_503_);
lean_dec_ref(v___y_502_);
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec(v___y_495_);
lean_dec(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v_c_492_);
return v_res_505_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_unsigned_to_nat(0u);
v___x_507_ = lean_nat_to_int(v___x_506_);
return v___x_507_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2(void){
_start:
{
lean_object* v_cls_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v_cls_512_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_513_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_514_ = l_Lean_Name_append(v___x_513_, v_cls_512_);
return v___x_514_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(lean_object* v_a_515_, lean_object* v_x_516_, lean_object* v_c_u2081_517_, lean_object* v_b_518_, lean_object* v_c_u2082_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_){
_start:
{
lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v_toCold_571_; lean_object* v_options_572_; uint8_t v_hasTrace_573_; 
v_toCold_571_ = lean_ctor_get(v_a_529_, 0);
v_options_572_ = lean_ctor_get(v_toCold_571_, 2);
v_hasTrace_573_ = lean_ctor_get_uint8(v_options_572_, sizeof(void*)*1);
if (v_hasTrace_573_ == 0)
{
v___y_533_ = v_a_520_;
v___y_534_ = v_a_521_;
v___y_535_ = v_a_522_;
v___y_536_ = v_a_523_;
v___y_537_ = v_a_524_;
v___y_538_ = v_a_525_;
v___y_539_ = v_a_526_;
v___y_540_ = v_a_527_;
v___y_541_ = v_a_528_;
v___y_542_ = v_a_529_;
v___y_543_ = v_a_530_;
goto v___jp_532_;
}
else
{
lean_object* v_inheritedTraceOptions_574_; lean_object* v_cls_575_; lean_object* v___x_576_; uint8_t v___x_577_; 
v_inheritedTraceOptions_574_ = lean_ctor_get(v_toCold_571_, 11);
v_cls_575_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_576_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2);
v___x_577_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_574_, v_options_572_, v___x_576_);
if (v___x_577_ == 0)
{
v___y_533_ = v_a_520_;
v___y_534_ = v_a_521_;
v___y_535_ = v_a_522_;
v___y_536_ = v_a_523_;
v___y_537_ = v_a_524_;
v___y_538_ = v_a_525_;
v___y_539_ = v_a_526_;
v___y_540_ = v_a_527_;
v___y_541_ = v_a_528_;
v___y_542_ = v_a_529_;
v___y_543_ = v_a_530_;
goto v___jp_532_;
}
else
{
lean_object* v___y_578_; uint8_t v___y_579_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_516_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
lean_object* v___y_580_; uint8_t v___y_581_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_u2081_517_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
if (v___y_581_ == 0)
{
lean_object* v___y_582_; uint8_t v___y_583_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_u2082_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
v___y_582_ = _res.v0;
v___y_583_ = _res.v1;
}
if (v___y_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___y_592_; uint8_t v___y_593_; 
v___x_584_ = l_Lean_MessageData_ofExpr(v___y_578_);
v___x_585_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_584_);
lean_ctor_set(v___x_586_, 1, v___x_585_);
v___x_587_ = l_Lean_MessageData_ofExpr(v___y_580_);
v___x_588_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_586_);
lean_ctor_set(v___x_588_, 1, v___x_587_);
v___x_589_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_589_, 0, v___x_588_);
lean_ctor_set(v___x_589_, 1, v___x_585_);
v___x_590_ = l_Lean_MessageData_ofExpr(v___y_582_);
v___x_591_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_589_);
lean_ctor_set(v___x_591_, 1, v___x_590_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_575_, v___x_591_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
v___y_592_ = _res.v0;
v___y_593_ = _res.v1;
}
if (v___y_593_ == 0)
{
lean_dec(v___y_592_);
v___y_533_ = v_a_520_;
v___y_534_ = v_a_521_;
v___y_535_ = v_a_522_;
v___y_536_ = v_a_523_;
v___y_537_ = v_a_524_;
v___y_538_ = v_a_525_;
v___y_539_ = v_a_526_;
v___y_540_ = v_a_527_;
v___y_541_ = v_a_528_;
v___y_542_ = v_a_529_;
v___y_543_ = v_a_530_;
goto v___jp_532_;
}
else
{
uint8_t v_tag_594_; 
lean_dec_ref(v_c_u2082_519_);
lean_dec(v_b_518_);
lean_dec_ref(v_c_u2081_517_);
v_tag_594_ = 1;
struct lean_results_1 _res = {v___y_592_, v_tag_594_};
return _res;
}
}
else
{
uint8_t v_tag_595_; 
lean_dec(v___y_580_);
lean_dec(v___y_578_);
lean_dec_ref(v_c_u2082_519_);
lean_dec(v_b_518_);
lean_dec_ref(v_c_u2081_517_);
v_tag_595_ = 1;
struct lean_results_1 _res = {v___y_582_, v_tag_595_};
return _res;
}
}
else
{
uint8_t v_tag_596_; 
lean_dec(v___y_578_);
lean_dec_ref(v_c_u2082_519_);
lean_dec(v_b_518_);
lean_dec_ref(v_c_u2081_517_);
v_tag_596_ = 1;
struct lean_results_1 _res = {v___y_580_, v_tag_596_};
return _res;
}
}
else
{
uint8_t v_tag_597_; 
lean_dec_ref(v_c_u2082_519_);
lean_dec(v_b_518_);
lean_dec_ref(v_c_u2081_517_);
v_tag_597_ = 1;
struct lean_results_1 _res = {v___y_578_, v_tag_597_};
return _res;
}
}
}
v___jp_532_:
{
lean_object* v_p_544_; lean_object* v_p_545_; lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v_p_544_ = lean_ctor_get(v_c_u2081_517_, 0);
v_p_545_ = lean_ctor_get(v_c_u2082_519_, 0);
v___x_546_ = lean_int_emod(v_b_518_, v_a_515_);
v___x_547_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_548_ = lean_int_dec_eq(v___x_546_, v___x_547_);
lean_dec(v___x_546_);
if (v___x_548_ == 0)
{
lean_object* v___y_549_; uint8_t v___y_550_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
if (v___y_550_ == 0)
{
uint8_t v___x_551_; 
v___x_551_ = lean_unbox(v___y_549_);
lean_dec(v___y_549_);
if (v___x_551_ == 0)
{
lean_object* v___x_552_; uint8_t v_tag_553_; 
lean_dec_ref(v_c_u2082_519_);
lean_dec(v_b_518_);
lean_dec_ref(v_c_u2081_517_);
v___x_552_ = lean_box(0);
v_tag_553_ = 0;
struct lean_results_1 _res = {v___x_552_, v_tag_553_};
return _res;
}
else
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v_tag_561_; 
lean_inc(v_p_544_);
v___x_554_ = l_Lean_Grind_Linarith_Poly_mul(v_p_544_, v_b_518_);
v___x_555_ = lean_int_neg(v_a_515_);
lean_inc(v_p_545_);
v___x_556_ = l_Lean_Grind_Linarith_Poly_mul(v_p_545_, v___x_555_);
v___x_557_ = l_Lean_Grind_Linarith_Poly_combine(v___x_554_, v___x_556_);
v___x_558_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v___x_558_, 0, v___x_555_);
lean_ctor_set(v___x_558_, 1, v_b_518_);
lean_ctor_set(v___x_558_, 2, v_c_u2081_517_);
lean_ctor_set(v___x_558_, 3, v_c_u2082_519_);
v___x_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_559_, 0, v___x_557_);
lean_ctor_set(v___x_559_, 1, v___x_558_);
v___x_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
v_tag_561_ = 0;
struct lean_results_1 _res = {v___x_560_, v_tag_561_};
return _res;
}
}
else
{
uint8_t v_tag_562_; 
lean_dec_ref(v_c_u2082_519_);
lean_dec(v_b_518_);
lean_dec_ref(v_c_u2081_517_);
v_tag_562_ = 1;
struct lean_results_1 _res = {v___y_549_, v_tag_562_};
return _res;
}
}
else
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v_tag_570_; 
v___x_563_ = lean_int_neg(v_b_518_);
lean_dec(v_b_518_);
v___x_564_ = lean_int_ediv(v___x_563_, v_a_515_);
lean_dec(v___x_563_);
lean_inc(v_p_544_);
v___x_565_ = l_Lean_Grind_Linarith_Poly_mul(v_p_544_, v___x_564_);
lean_inc(v_p_545_);
v___x_566_ = l_Lean_Grind_Linarith_Poly_combine(v___x_565_, v_p_545_);
v___x_567_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_567_, 0, v___x_564_);
lean_ctor_set(v___x_567_, 1, v_c_u2081_517_);
lean_ctor_set(v___x_567_, 2, v_c_u2082_519_);
v___x_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_566_);
lean_ctor_set(v___x_568_, 1, v___x_567_);
v___x_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v___x_569_, v_tag_570_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___boxed(lean_object** _args){
lean_object* v_a_598_ = _args[0];
lean_object* v_x_599_ = _args[1];
lean_object* v_c_u2081_600_ = _args[2];
lean_object* v_b_601_ = _args[3];
lean_object* v_c_u2082_602_ = _args[4];
lean_object* v_a_603_ = _args[5];
lean_object* v_a_604_ = _args[6];
lean_object* v_a_605_ = _args[7];
lean_object* v_a_606_ = _args[8];
lean_object* v_a_607_ = _args[9];
lean_object* v_a_608_ = _args[10];
lean_object* v_a_609_ = _args[11];
lean_object* v_a_610_ = _args[12];
lean_object* v_a_611_ = _args[13];
lean_object* v_a_612_ = _args[14];
lean_object* v_a_613_ = _args[15];
lean_object* v_a_614_ = _args[16];
_start:
{
lean_object* v_res_615_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v_a_598_, v_x_599_, v_c_u2081_600_, v_b_601_, v_c_u2082_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_);
v_res_615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_615_, 0, _res.v0);
}
lean_dec(v_a_613_);
lean_dec_ref(v_a_612_);
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_a_609_);
lean_dec_ref(v_a_608_);
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec(v_a_604_);
lean_dec(v_a_603_);
lean_dec(v_x_599_);
lean_dec(v_a_598_);
return v_res_615_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(lean_object* v_a_616_, lean_object* v_b_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v___y_621_; uint8_t v___y_622_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_a_616_, v_a_618_, v_a_619_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
if (v___y_622_ == 0)
{
if (lean_obj_tag(v___y_621_) == 1)
{
lean_object* v_val_623_; lean_object* v___y_624_; uint8_t v___y_625_; 
v_val_623_ = lean_ctor_get(v___y_621_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_b_617_, v_a_618_, v_a_619_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
if (v___y_625_ == 0)
{
if (lean_obj_tag(v___y_624_) == 1)
{
lean_object* v_val_626_; uint8_t v___x_627_; 
v_val_626_ = lean_ctor_get(v___y_624_, 0);
lean_inc(v_val_626_);
lean_dec_ref_known(v___y_624_, 1);
v___x_627_ = lean_nat_dec_eq(v_val_623_, v_val_626_);
lean_dec(v_val_626_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; uint8_t v_tag_629_; 
lean_dec_ref_known(v___y_621_, 1);
v___x_628_ = lean_box(0);
v_tag_629_ = 0;
struct lean_results_1 _res = {v___x_628_, v_tag_629_};
return _res;
}
else
{
uint8_t v_tag_630_; 
v_tag_630_ = 0;
struct lean_results_1 _res = {v___y_621_, v_tag_630_};
return _res;
}
}
else
{
lean_object* v___x_631_; uint8_t v_tag_632_; 
lean_dec(v___y_624_);
lean_dec_ref_known(v___y_621_, 1);
v___x_631_ = lean_box(0);
v_tag_632_ = 0;
struct lean_results_1 _res = {v___x_631_, v_tag_632_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_621_, 1);
struct lean_results_1 _res = {v___y_624_, v___y_625_};
return _res;
}
}
else
{
lean_object* v___x_633_; uint8_t v_tag_634_; 
lean_dec(v___y_621_);
v___x_633_ = lean_box(0);
v_tag_634_ = 0;
struct lean_results_1 _res = {v___x_633_, v_tag_634_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_621_, v___y_622_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg___boxed(lean_object* v_a_635_, lean_object* v_b_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_){
_start:
{
lean_object* v_res_640_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_635_, v_b_636_, v_a_637_, v_a_638_);
v_res_640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_640_, 0, _res.v0);
}
lean_dec_ref(v_a_638_);
lean_dec(v_a_637_);
lean_dec_ref(v_b_636_);
lean_dec_ref(v_a_635_);
return v_res_640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(lean_object* v_a_641_, lean_object* v_b_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_641_, v_b_642_, v_a_643_, v_a_651_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___boxed(lean_object* v_a_656_, lean_object* v_b_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v_res_669_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f(v_a_656_, v_b_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_);
v_res_669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_669_, 0, _res.v0);
}
lean_dec(v_a_667_);
lean_dec_ref(v_a_666_);
lean_dec(v_a_665_);
lean_dec_ref(v_a_664_);
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
lean_dec(v_a_659_);
lean_dec(v_a_658_);
lean_dec_ref(v_b_657_);
lean_dec_ref(v_a_656_);
return v_res_669_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_671_ = lean_int_neg(v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(lean_object* v_a_672_, lean_object* v_b_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_){
_start:
{
uint8_t v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___y_689_; uint8_t v___y_690_; 
v___x_686_ = 0;
v___x_687_ = lean_box(v___x_686_);
lean_inc_ref(v_a_672_);
v___x_688_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_688_, 0, v_a_672_);
lean_closure_set(v___x_688_, 1, v___x_687_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_688_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_689_ = _res.v0;
v___y_690_ = _res.v1;
}
if (v___y_690_ == 0)
{
if (lean_obj_tag(v___y_689_) == 1)
{
lean_object* v_val_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___y_694_; uint8_t v___y_695_; 
v_val_691_ = lean_ctor_get(v___y_689_, 0);
lean_inc(v_val_691_);
lean_dec_ref_known(v___y_689_, 1);
v___x_692_ = lean_box(v___x_686_);
lean_inc_ref(v_b_673_);
v___x_693_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_693_, 0, v_b_673_);
lean_closure_set(v___x_693_, 1, v___x_692_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_693_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
if (v___y_695_ == 0)
{
if (lean_obj_tag(v___y_694_) == 1)
{
lean_object* v_val_696_; lean_object* v___y_697_; uint8_t v___y_698_; 
v_val_696_ = lean_ctor_get(v___y_694_, 0);
lean_inc(v_val_696_);
lean_dec_ref_known(v___y_694_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_a_672_, v_a_675_);
v___y_697_ = _res.v0;
v___y_698_ = _res.v1;
}
if (v___y_698_ == 0)
{
lean_object* v___y_699_; uint8_t v___y_700_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_b_673_, v_a_675_);
v___y_699_ = _res.v0;
v___y_700_ = _res.v1;
}
if (v___y_700_ == 0)
{
lean_object* v___y_702_; uint8_t v___x_753_; 
v___x_753_ = lean_nat_dec_le(v___y_697_, v___y_699_);
if (v___x_753_ == 0)
{
lean_dec(v___y_699_);
v___y_702_ = v___y_697_;
goto v___jp_701_;
}
else
{
lean_dec(v___y_697_);
v___y_702_ = v___y_699_;
goto v___jp_701_;
}
v___jp_701_:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___y_707_; uint8_t v___y_708_; 
lean_inc(v_val_696_);
lean_inc(v_val_691_);
v___x_703_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_703_, 0, v_val_691_);
lean_ctor_set(v___x_703_, 1, v_val_696_);
v___x_704_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_703_);
v___x_705_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_705_, 0, v_a_672_);
lean_ctor_set(v___x_705_, 1, v_b_673_);
lean_ctor_set(v___x_705_, 2, v_val_691_);
lean_ctor_set(v___x_705_, 3, v_val_696_);
v___x_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_706_, 0, v___x_704_);
lean_ctor_set(v___x_706_, 1, v___x_705_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_RingEqCnstr_cleanupDenominators(v___x_706_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
lean_object* v_p_709_; lean_object* v___y_710_; uint8_t v___y_711_; 
v_p_709_ = lean_ctor_get(v___y_707_, 0);
lean_inc(v___y_702_);
lean_inc_ref(v_p_709_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_709_, v___y_702_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_object* v___y_712_; uint8_t v___y_713_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v___y_710_, v___x_686_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_712_ = _res.v0;
v___y_713_ = _res.v1;
}
if (v___y_713_ == 0)
{
if (lean_obj_tag(v___y_712_) == 1)
{
lean_object* v_val_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_747_; 
v_val_714_ = lean_ctor_get(v___y_712_, 0);
v_isSharedCheck_747_ = !lean_is_exclusive(v___y_712_);
if (v_isSharedCheck_747_ == 0)
{
v___x_716_ = v___y_712_;
v_isShared_717_ = v_isSharedCheck_747_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_val_714_);
lean_dec(v___y_712_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_747_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
lean_inc(v_val_714_);
v___x_718_ = l_Lean_Grind_Linarith_Expr_norm(v_val_714_);
v___x_719_ = lean_box(0);
v___x_720_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
lean_inc(v___y_707_);
v___x_721_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_721_, 0, v___y_707_);
lean_ctor_set(v___x_721_, 1, v_val_714_);
lean_inc(v___x_718_);
v___x_722_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_722_, 0, v___x_718_);
lean_ctor_set(v___x_722_, 1, v___x_721_);
lean_ctor_set_uint8(v___x_722_, sizeof(void*)*2, v___x_686_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_722_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_728_; 
lean_dec(v___y_723_);
v___x_725_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
lean_inc_ref(v_p_709_);
v___x_726_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_725_, v_p_709_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___y_707_);
v___x_728_ = v___x_716_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v___y_707_);
v___x_728_ = v_reuseFailAlloc_744_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___y_731_; uint8_t v___y_732_; 
lean_inc_ref(v___x_726_);
v___x_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_729_, 0, v___x_726_);
lean_ctor_set(v___x_729_, 1, v___x_728_);
v___x_730_ = l_Lean_Grind_Linarith_Poly_mul(v___x_718_, v___x_725_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v___x_726_, v___y_702_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_731_ = _res.v0;
v___y_732_ = _res.v1;
}
if (v___y_732_ == 0)
{
lean_object* v___y_733_; uint8_t v___y_734_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v___y_731_, v___x_686_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
if (v___y_734_ == 0)
{
if (lean_obj_tag(v___y_733_) == 1)
{
lean_object* v_val_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v_val_735_ = lean_ctor_get(v___y_733_, 0);
lean_inc(v_val_735_);
lean_dec_ref_known(v___y_733_, 1);
v___x_736_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_736_, 0, v___x_729_);
lean_ctor_set(v___x_736_, 1, v_val_735_);
v___x_737_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_737_, 0, v___x_730_);
lean_ctor_set(v___x_737_, 1, v___x_736_);
lean_ctor_set_uint8(v___x_737_, sizeof(void*)*2, v___x_686_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_737_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
}
else
{
lean_object* v___x_740_; uint8_t v_tag_741_; 
lean_dec(v___y_733_);
lean_dec(v___x_730_);
lean_dec_ref_known(v___x_729_, 2);
v___x_740_ = lean_box(0);
v_tag_741_ = 0;
struct lean_results_1 _res = {v___x_740_, v_tag_741_};
return _res;
}
}
else
{
uint8_t v_tag_742_; 
lean_dec(v___x_730_);
lean_dec_ref_known(v___x_729_, 2);
v_tag_742_ = 1;
struct lean_results_1 _res = {v___y_733_, v_tag_742_};
return _res;
}
}
else
{
uint8_t v_tag_743_; 
lean_dec(v___x_730_);
lean_dec_ref_known(v___x_729_, 2);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_731_, v_tag_743_};
return _res;
}
}
}
else
{
lean_dec(v___x_718_);
lean_del_object(v___x_716_);
lean_dec(v___y_707_);
lean_dec(v___y_702_);
struct lean_results_1 _res = {v___y_723_, v___y_724_};
return _res;
}
}
else
{
lean_object* v___x_745_; uint8_t v_tag_746_; 
lean_dec(v___x_718_);
lean_del_object(v___x_716_);
lean_dec(v_val_714_);
lean_dec(v___y_707_);
lean_dec(v___y_702_);
v___x_745_ = lean_box(0);
v_tag_746_ = 0;
struct lean_results_1 _res = {v___x_745_, v_tag_746_};
return _res;
}
}
}
else
{
lean_object* v___x_748_; uint8_t v_tag_749_; 
lean_dec(v___y_712_);
lean_dec(v___y_707_);
lean_dec(v___y_702_);
v___x_748_ = lean_box(0);
v_tag_749_ = 0;
struct lean_results_1 _res = {v___x_748_, v_tag_749_};
return _res;
}
}
else
{
uint8_t v_tag_750_; 
lean_dec(v___y_707_);
lean_dec(v___y_702_);
v_tag_750_ = 1;
struct lean_results_1 _res = {v___y_712_, v_tag_750_};
return _res;
}
}
else
{
uint8_t v_tag_751_; 
lean_dec(v___y_707_);
lean_dec(v___y_702_);
v_tag_751_ = 1;
struct lean_results_1 _res = {v___y_710_, v_tag_751_};
return _res;
}
}
else
{
uint8_t v_tag_752_; 
lean_dec(v___y_702_);
v_tag_752_ = 1;
struct lean_results_1 _res = {v___y_707_, v_tag_752_};
return _res;
}
}
}
else
{
uint8_t v_tag_754_; 
lean_dec(v___y_697_);
lean_dec(v_val_696_);
lean_dec(v_val_691_);
lean_dec_ref(v_b_673_);
lean_dec_ref(v_a_672_);
v_tag_754_ = 1;
struct lean_results_1 _res = {v___y_699_, v_tag_754_};
return _res;
}
}
else
{
uint8_t v_tag_755_; 
lean_dec(v_val_696_);
lean_dec(v_val_691_);
lean_dec_ref(v_b_673_);
lean_dec_ref(v_a_672_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___y_697_, v_tag_755_};
return _res;
}
}
else
{
lean_object* v___x_756_; uint8_t v_tag_757_; 
lean_dec(v___y_694_);
lean_dec(v_val_691_);
lean_dec_ref(v_b_673_);
lean_dec_ref(v_a_672_);
v___x_756_ = lean_box(0);
v_tag_757_ = 0;
struct lean_results_1 _res = {v___x_756_, v_tag_757_};
return _res;
}
}
else
{
uint8_t v_tag_758_; 
lean_dec(v_val_691_);
lean_dec_ref(v_b_673_);
lean_dec_ref(v_a_672_);
v_tag_758_ = 1;
struct lean_results_1 _res = {v___y_694_, v_tag_758_};
return _res;
}
}
else
{
lean_object* v___x_759_; uint8_t v_tag_760_; 
lean_dec(v___y_689_);
lean_dec_ref(v_b_673_);
lean_dec_ref(v_a_672_);
v___x_759_ = lean_box(0);
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
}
else
{
uint8_t v_tag_761_; 
lean_dec_ref(v_b_673_);
lean_dec_ref(v_a_672_);
v_tag_761_ = 1;
struct lean_results_1 _res = {v___y_689_, v_tag_761_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___boxed(lean_object* v_a_762_, lean_object* v_b_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_){
_start:
{
lean_object* v_res_776_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(v_a_762_, v_b_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_);
v_res_776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_776_, 0, _res.v0);
}
lean_dec(v_a_774_);
lean_dec_ref(v_a_773_);
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
lean_dec(v_a_766_);
lean_dec(v_a_765_);
lean_dec(v_a_764_);
return v_res_776_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(lean_object* v_a_777_, lean_object* v_b_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_){
_start:
{
uint8_t v___x_791_; lean_object* v___y_792_; uint8_t v___y_793_; 
v___x_791_ = 0;
lean_inc_ref(v_a_777_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_777_, v___x_791_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_);
v___y_792_ = _res.v0;
v___y_793_ = _res.v1;
}
if (v___y_793_ == 0)
{
if (lean_obj_tag(v___y_792_) == 1)
{
lean_object* v_val_794_; lean_object* v___y_795_; uint8_t v___y_796_; 
v_val_794_ = lean_ctor_get(v___y_792_, 0);
lean_inc(v_val_794_);
lean_dec_ref_known(v___y_792_, 1);
lean_inc_ref(v_b_778_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_778_, v___x_791_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
if (v___y_796_ == 0)
{
if (lean_obj_tag(v___y_795_) == 1)
{
lean_object* v_val_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; 
v_val_797_ = lean_ctor_get(v___y_795_, 0);
lean_inc_n(v_val_797_, 2);
lean_dec_ref_known(v___y_795_, 1);
lean_inc(v_val_794_);
v___x_798_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_798_, 0, v_val_794_);
lean_ctor_set(v___x_798_, 1, v_val_797_);
v___x_799_ = l_Lean_Grind_Linarith_Expr_norm(v___x_798_);
v___x_800_ = lean_box(0);
v___x_801_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_799_, v___x_800_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___y_804_; uint8_t v___y_805_; 
lean_inc(v_val_797_);
lean_inc(v_val_794_);
lean_inc_ref(v_b_778_);
lean_inc_ref(v_a_777_);
v___x_802_ = lean_alloc_ctor(10, 4, 0);
lean_ctor_set(v___x_802_, 0, v_a_777_);
lean_ctor_set(v___x_802_, 1, v_b_778_);
lean_ctor_set(v___x_802_, 2, v_val_794_);
lean_ctor_set(v___x_802_, 3, v_val_797_);
lean_inc(v___x_799_);
v___x_803_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_803_, 0, v___x_799_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
lean_ctor_set_uint8(v___x_803_, sizeof(void*)*2, v___x_791_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_803_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
lean_dec(v___y_804_);
v___x_806_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_807_ = l_Lean_Grind_Linarith_Poly_mul(v___x_799_, v___x_806_);
v___x_808_ = lean_alloc_ctor(10, 4, 0);
lean_ctor_set(v___x_808_, 0, v_b_778_);
lean_ctor_set(v___x_808_, 1, v_a_777_);
lean_ctor_set(v___x_808_, 2, v_val_797_);
lean_ctor_set(v___x_808_, 3, v_val_794_);
v___x_809_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_809_, 0, v___x_807_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
lean_ctor_set_uint8(v___x_809_, sizeof(void*)*2, v___x_791_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_809_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_, v_a_789_);
}
else
{
lean_dec(v___x_799_);
lean_dec(v_val_797_);
lean_dec(v_val_794_);
lean_dec_ref(v_b_778_);
lean_dec_ref(v_a_777_);
struct lean_results_1 _res = {v___y_804_, v___y_805_};
return _res;
}
}
else
{
lean_object* v___x_812_; uint8_t v_tag_813_; 
lean_dec(v___x_799_);
lean_dec(v_val_797_);
lean_dec(v_val_794_);
lean_dec_ref(v_b_778_);
lean_dec_ref(v_a_777_);
v___x_812_ = lean_box(0);
v_tag_813_ = 0;
struct lean_results_1 _res = {v___x_812_, v_tag_813_};
return _res;
}
}
else
{
lean_object* v___x_814_; uint8_t v_tag_815_; 
lean_dec(v___y_795_);
lean_dec(v_val_794_);
lean_dec_ref(v_b_778_);
lean_dec_ref(v_a_777_);
v___x_814_ = lean_box(0);
v_tag_815_ = 0;
struct lean_results_1 _res = {v___x_814_, v_tag_815_};
return _res;
}
}
else
{
uint8_t v_tag_816_; 
lean_dec(v_val_794_);
lean_dec_ref(v_b_778_);
lean_dec_ref(v_a_777_);
v_tag_816_ = 1;
struct lean_results_1 _res = {v___y_795_, v_tag_816_};
return _res;
}
}
else
{
lean_object* v___x_817_; uint8_t v_tag_818_; 
lean_dec(v___y_792_);
lean_dec_ref(v_b_778_);
lean_dec_ref(v_a_777_);
v___x_817_ = lean_box(0);
v_tag_818_ = 0;
struct lean_results_1 _res = {v___x_817_, v_tag_818_};
return _res;
}
}
else
{
uint8_t v_tag_819_; 
lean_dec_ref(v_b_778_);
lean_dec_ref(v_a_777_);
v_tag_819_ = 1;
struct lean_results_1 _res = {v___y_792_, v_tag_819_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27___boxed(lean_object* v_a_820_, lean_object* v_b_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(v_a_820_, v_b_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_, v_a_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v_a_832_);
lean_dec_ref(v_a_831_);
lean_dec(v_a_830_);
lean_dec_ref(v_a_829_);
lean_dec(v_a_828_);
lean_dec_ref(v_a_827_);
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec(v_a_823_);
lean_dec(v_a_822_);
return v_res_834_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0(void){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_835_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(lean_object* v_msg_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v___x_849_; lean_object* v___f_850_; lean_object* v___x_2521__overap_851_; lean_object* v___x_852_; 
v___x_849_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___closed__0);
v___f_850_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_850_, 0, v___x_849_);
v___x_2521__overap_851_ = lean_panic_fn_borrowed(v___f_850_, v_msg_836_);
lean_dec_ref(v___f_850_);
lean_inc(v___y_847_);
lean_inc_ref(v___y_846_);
lean_inc(v___y_845_);
lean_inc_ref(v___y_844_);
lean_inc(v___y_843_);
lean_inc_ref(v___y_842_);
lean_inc(v___y_841_);
lean_inc_ref(v___y_840_);
lean_inc(v___y_839_);
lean_inc(v___y_838_);
lean_inc(v___y_837_);
v___x_852_ = lean_apply_12(v___x_2521__overap_851_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_852_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_852_);
lean_dec_ref(v___x_852_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0___boxed(lean_object* v_msg_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
lean_object* v_res_866_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(v_msg_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec(v___y_855_);
lean_dec(v___y_854_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__1(lean_object* v_a_867_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = lean_nat_to_int(v_a_867_);
return v___x_868_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3(void){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_872_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__2));
v___x_873_ = lean_unsigned_to_nat(42u);
v___x_874_ = lean_unsigned_to_nat(87u);
v___x_875_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__1));
v___x_876_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__0));
v___x_877_ = l_mkPanicMessageWithDecl(v___x_876_, v___x_875_, v___x_874_, v___x_873_, v___x_872_);
return v___x_877_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(lean_object* v_c_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_){
_start:
{
lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v_c_894_; lean_object* v_c_900_; lean_object* v_p_901_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_938_; uint8_t v___y_939_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
uint8_t v___x_940_; 
v___x_940_ = lean_unbox(v___y_938_);
lean_dec(v___y_938_);
if (v___x_940_ == 0)
{
lean_object* v_p_941_; 
v_p_941_ = lean_ctor_get(v_c_878_, 0);
lean_inc(v_p_941_);
v_c_900_ = v_c_878_;
v_p_901_ = v_p_941_;
v___y_902_ = v_a_879_;
v___y_903_ = v_a_880_;
v___y_904_ = v_a_881_;
v___y_905_ = v_a_882_;
v___y_906_ = v_a_883_;
v___y_907_ = v_a_884_;
v___y_908_ = v_a_885_;
v___y_909_ = v_a_886_;
v___y_910_ = v_a_887_;
v___y_911_ = v_a_888_;
v___y_912_ = v_a_889_;
goto v___jp_899_;
}
else
{
lean_object* v_p_942_; lean_object* v___x_943_; lean_object* v___x_944_; uint8_t v___x_945_; 
v_p_942_ = lean_ctor_get(v_c_878_, 0);
v___x_943_ = l_Lean_Grind_Linarith_Poly_gcdCoeffs(v_p_942_);
v___x_944_ = lean_unsigned_to_nat(1u);
v___x_945_ = lean_nat_dec_eq(v___x_943_, v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
lean_inc(v___x_943_);
v___x_946_ = lean_nat_to_int(v___x_943_);
lean_inc(v_p_942_);
v___x_947_ = l_Lean_Grind_Linarith_Poly_div(v_p_942_, v___x_946_);
lean_dec(v___x_946_);
v___x_948_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_948_, 0, v___x_943_);
lean_ctor_set(v___x_948_, 1, v_c_878_);
lean_inc(v___x_947_);
v___x_949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_949_, 0, v___x_947_);
lean_ctor_set(v___x_949_, 1, v___x_948_);
v_c_900_ = v___x_949_;
v_p_901_ = v___x_947_;
v___y_902_ = v_a_879_;
v___y_903_ = v_a_880_;
v___y_904_ = v_a_881_;
v___y_905_ = v_a_882_;
v___y_906_ = v_a_883_;
v___y_907_ = v_a_884_;
v___y_908_ = v_a_885_;
v___y_909_ = v_a_886_;
v___y_910_ = v_a_887_;
v___y_911_ = v_a_888_;
v___y_912_ = v_a_889_;
goto v___jp_899_;
}
else
{
lean_inc(v_p_942_);
lean_dec(v___x_943_);
v_c_900_ = v_c_878_;
v_p_901_ = v_p_942_;
v___y_902_ = v_a_879_;
v___y_903_ = v_a_880_;
v___y_904_ = v_a_881_;
v___y_905_ = v_a_882_;
v___y_906_ = v_a_883_;
v___y_907_ = v_a_884_;
v___y_908_ = v_a_885_;
v___y_909_ = v_a_886_;
v___y_910_ = v_a_887_;
v___y_911_ = v_a_888_;
v___y_912_ = v_a_889_;
goto v___jp_899_;
}
}
}
else
{
uint8_t v_tag_950_; 
lean_dec_ref(v_c_878_);
v_tag_950_ = 1;
struct lean_results_1 _res = {v___y_938_, v_tag_950_};
return _res;
}
v___jp_891_:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v_tag_898_; 
v___x_895_ = lean_nat_abs(v___y_893_);
lean_dec(v___y_893_);
v___x_896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_896_, 0, v___y_892_);
lean_ctor_set(v___x_896_, 1, v_c_894_);
v___x_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_895_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
v_tag_898_ = 0;
struct lean_results_1 _res = {v___x_897_, v_tag_898_};
return _res;
}
v___jp_899_:
{
lean_object* v___x_913_; 
lean_inc(v_p_901_);
v___x_913_ = l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(v_p_901_);
if (lean_obj_tag(v___x_913_) == 1)
{
lean_object* v_val_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_934_; 
v_val_914_ = lean_ctor_get(v___x_913_, 0);
v_isSharedCheck_934_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_934_ == 0)
{
v___x_916_ = v___x_913_;
v_isShared_917_ = v_isSharedCheck_934_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_val_914_);
lean_dec(v___x_913_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_934_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v_fst_918_; lean_object* v_snd_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_933_; 
v_fst_918_ = lean_ctor_get(v_val_914_, 0);
v_snd_919_ = lean_ctor_get(v_val_914_, 1);
v_isSharedCheck_933_ = !lean_is_exclusive(v_val_914_);
if (v_isSharedCheck_933_ == 0)
{
v___x_921_ = v_val_914_;
v_isShared_922_ = v_isSharedCheck_933_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_snd_919_);
lean_inc(v_fst_918_);
lean_dec(v_val_914_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_933_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_923_; uint8_t v___x_924_; 
v___x_923_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_924_ = lean_int_dec_lt(v_fst_918_, v___x_923_);
if (v___x_924_ == 0)
{
lean_del_object(v___x_921_);
lean_del_object(v___x_916_);
lean_dec(v_p_901_);
v___y_892_ = v_snd_919_;
v___y_893_ = v_fst_918_;
v_c_894_ = v_c_900_;
goto v___jp_891_;
}
else
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_925_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_926_ = l_Lean_Grind_Linarith_Poly_mul(v_p_901_, v___x_925_);
if (v_isShared_917_ == 0)
{
lean_ctor_set_tag(v___x_916_, 3);
lean_ctor_set(v___x_916_, 0, v_c_900_);
v___x_928_ = v___x_916_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_c_900_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 1, v___x_928_);
lean_ctor_set(v___x_921_, 0, v___x_926_);
v___x_930_ = v___x_921_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v___x_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
v___y_892_ = v_snd_919_;
v___y_893_ = v_fst_918_;
v_c_894_ = v___x_930_;
goto v___jp_891_;
}
}
}
}
}
}
else
{
lean_object* v___x_935_; 
lean_dec(v___x_913_);
lean_dec(v_p_901_);
lean_dec_ref(v_c_900_);
v___x_935_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm_spec__0(v___x_935_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm___boxed(lean_object* v_c_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_){
_start:
{
lean_object* v_res_964_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(v_c_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v_res_964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_964_, 0, _res.v0);
}
lean_dec(v_a_962_);
lean_dec_ref(v_a_961_);
lean_dec(v_a_960_);
lean_dec_ref(v_a_959_);
lean_dec(v_a_958_);
lean_dec_ref(v_a_957_);
lean_dec(v_a_956_);
lean_dec_ref(v_a_955_);
lean_dec(v_a_954_);
lean_dec(v_a_953_);
lean_dec(v_a_952_);
return v_res_964_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = l_Lean_maxRecDepthErrorMessage;
v___x_971_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_971_, 0, v___x_970_);
return v___x_971_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__3);
v___x_973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
return v___x_973_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_974_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__4);
v___x_975_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__2));
v___x_976_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
lean_ctor_set(v___x_976_, 1, v___x_974_);
return v___x_976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(lean_object* v_ref_977_){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; uint8_t v_tag_981_; 
v___x_979_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___closed__5);
v___x_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_980_, 0, v_ref_977_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v_tag_981_ = 1;
struct lean_results_1 _res = {v___x_980_, v_tag_981_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg___boxed(lean_object* v_ref_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_res_984_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_982_);
v_res_984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_984_, 0, _res.v0);
}
return v_res_984_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(lean_object* v_00_u03b1_985_, lean_object* v_ref_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_986_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___boxed(lean_object* v_00_u03b1_1001_, lean_object* v_ref_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_){
_start:
{
lean_object* v_res_1015_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0(v_00_u03b1_1001_, v_ref_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_);
v_res_1015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1015_, 0, _res.v0);
}
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
lean_dec(v___y_1005_);
lean_dec(v___y_1004_);
lean_dec(v___y_1003_);
return v_res_1015_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(lean_object* v_c_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_){
_start:
{
lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v_toCold_1048_; lean_object* v_p_1049_; lean_object* v_currRecDepth_1050_; lean_object* v_ref_1051_; uint16_t v_optionFlags_1052_; uint8_t v_suppressElabErrors_1053_; uint8_t v_checkDeprecated_1054_; uint8_t v_isRecordingDeps_1055_; lean_object* v_options_1056_; lean_object* v_maxRecDepth_1057_; lean_object* v_inheritedTraceOptions_1058_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v_toCold_1048_ = lean_ctor_get(v_a_1026_, 0);
lean_inc_ref(v_toCold_1048_);
v_p_1049_ = lean_ctor_get(v_c_1016_, 0);
v_currRecDepth_1050_ = lean_ctor_get(v_a_1026_, 1);
lean_inc(v_currRecDepth_1050_);
v_ref_1051_ = lean_ctor_get(v_a_1026_, 2);
lean_inc(v_ref_1051_);
v_optionFlags_1052_ = lean_ctor_get_uint16(v_a_1026_, sizeof(void*)*3);
v_suppressElabErrors_1053_ = lean_ctor_get_uint8(v_a_1026_, sizeof(void*)*3 + 2);
v_checkDeprecated_1054_ = lean_ctor_get_uint8(v_a_1026_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1055_ = lean_ctor_get_uint8(v_a_1026_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_1026_);
v_options_1056_ = lean_ctor_get(v_toCold_1048_, 2);
lean_inc_ref(v_options_1056_);
v_maxRecDepth_1057_ = lean_ctor_get(v_toCold_1048_, 3);
v_inheritedTraceOptions_1058_ = lean_ctor_get(v_toCold_1048_, 11);
lean_inc_ref(v_inheritedTraceOptions_1058_);
v___x_1112_ = lean_unsigned_to_nat(0u);
v___x_1113_ = lean_nat_dec_eq(v_maxRecDepth_1057_, v___x_1112_);
if (v___x_1113_ == 0)
{
uint8_t v___x_1114_; 
v___x_1114_ = lean_nat_dec_eq(v_currRecDepth_1050_, v_maxRecDepth_1057_);
if (v___x_1114_ == 0)
{
goto v___jp_1059_;
}
else
{
lean_dec_ref(v_inheritedTraceOptions_1058_);
lean_dec_ref(v_options_1056_);
lean_dec(v_currRecDepth_1050_);
lean_dec_ref(v_toCold_1048_);
lean_dec_ref(v_c_1016_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_1051_);
}
}
else
{
goto v___jp_1059_;
}
v___jp_1029_:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1044_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_1044_, 0, v___y_1030_);
lean_ctor_set(v___x_1044_, 1, v___y_1032_);
lean_ctor_set(v___x_1044_, 2, v_c_1016_);
v___x_1045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___y_1031_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v_c_1016_ = v___x_1045_;
v_a_1017_ = v___y_1033_;
v_a_1018_ = v___y_1034_;
v_a_1019_ = v___y_1035_;
v_a_1020_ = v___y_1036_;
v_a_1021_ = v___y_1037_;
v_a_1022_ = v___y_1038_;
v_a_1023_ = v___y_1039_;
v_a_1024_ = v___y_1040_;
v_a_1025_ = v___y_1041_;
v_a_1026_ = v___y_1042_;
v_a_1027_ = v___y_1043_;
goto _start;
}
v___jp_1059_:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___y_1063_; uint8_t v___y_1064_; 
v___x_1060_ = lean_unsigned_to_nat(1u);
v___x_1061_ = lean_nat_add(v_currRecDepth_1050_, v___x_1060_);
lean_dec(v_currRecDepth_1050_);
v___x_1062_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1062_, 0, v_toCold_1048_);
lean_ctor_set(v___x_1062_, 1, v___x_1061_);
lean_ctor_set(v___x_1062_, 2, v_ref_1051_);
lean_ctor_set_uint16(v___x_1062_, sizeof(void*)*3, v_optionFlags_1052_);
lean_ctor_set_uint8(v___x_1062_, sizeof(void*)*3 + 2, v_suppressElabErrors_1053_);
lean_ctor_set_uint8(v___x_1062_, sizeof(void*)*3 + 3, v_checkDeprecated_1054_);
lean_ctor_set_uint8(v___x_1062_, sizeof(void*)*3 + 4, v_isRecordingDeps_1055_);
lean_inc(v_p_1049_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar(v_p_1049_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v___x_1062_, v_a_1027_);
v___y_1063_ = _res.v0;
v___y_1064_ = _res.v1;
}
if (v___y_1064_ == 0)
{
if (lean_obj_tag(v___y_1063_) == 1)
{
lean_object* v_val_1065_; lean_object* v_snd_1066_; uint8_t v_hasTrace_1067_; 
v_val_1065_ = lean_ctor_get(v___y_1063_, 0);
lean_inc(v_val_1065_);
lean_dec_ref_known(v___y_1063_, 1);
v_snd_1066_ = lean_ctor_get(v_val_1065_, 1);
lean_inc(v_snd_1066_);
v_hasTrace_1067_ = lean_ctor_get_uint8(v_options_1056_, sizeof(void*)*1);
if (v_hasTrace_1067_ == 0)
{
lean_object* v_fst_1068_; lean_object* v_fst_1069_; lean_object* v_snd_1070_; 
lean_dec_ref(v_inheritedTraceOptions_1058_);
lean_dec_ref(v_options_1056_);
v_fst_1068_ = lean_ctor_get(v_val_1065_, 0);
lean_inc(v_fst_1068_);
lean_dec(v_val_1065_);
v_fst_1069_ = lean_ctor_get(v_snd_1066_, 0);
lean_inc(v_fst_1069_);
v_snd_1070_ = lean_ctor_get(v_snd_1066_, 1);
lean_inc(v_snd_1070_);
lean_dec(v_snd_1066_);
v___y_1030_ = v_fst_1068_;
v___y_1031_ = v_snd_1070_;
v___y_1032_ = v_fst_1069_;
v___y_1033_ = v_a_1017_;
v___y_1034_ = v_a_1018_;
v___y_1035_ = v_a_1019_;
v___y_1036_ = v_a_1020_;
v___y_1037_ = v_a_1021_;
v___y_1038_ = v_a_1022_;
v___y_1039_ = v_a_1023_;
v___y_1040_ = v_a_1024_;
v___y_1041_ = v_a_1025_;
v___y_1042_ = v___x_1062_;
v___y_1043_ = v_a_1027_;
goto v___jp_1029_;
}
else
{
lean_object* v_fst_1071_; lean_object* v___x_1073_; uint8_t v_isShared_1074_; uint8_t v_isSharedCheck_1108_; 
v_fst_1071_ = lean_ctor_get(v_val_1065_, 0);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_val_1065_);
if (v_isSharedCheck_1108_ == 0)
{
lean_object* v_unused_1109_; 
v_unused_1109_ = lean_ctor_get(v_val_1065_, 1);
lean_dec(v_unused_1109_);
v___x_1073_ = v_val_1065_;
v_isShared_1074_ = v_isSharedCheck_1108_;
goto v_resetjp_1072_;
}
else
{
lean_inc(v_fst_1071_);
lean_dec(v_val_1065_);
v___x_1073_ = lean_box(0);
v_isShared_1074_ = v_isSharedCheck_1108_;
goto v_resetjp_1072_;
}
v_resetjp_1072_:
{
lean_object* v_fst_1075_; lean_object* v_snd_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1107_; 
v_fst_1075_ = lean_ctor_get(v_snd_1066_, 0);
v_snd_1076_ = lean_ctor_get(v_snd_1066_, 1);
v_isSharedCheck_1107_ = !lean_is_exclusive(v_snd_1066_);
if (v_isSharedCheck_1107_ == 0)
{
v___x_1078_ = v_snd_1066_;
v_isShared_1079_ = v_isSharedCheck_1107_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_snd_1076_);
lean_inc(v_fst_1075_);
lean_dec(v_snd_1066_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1107_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_1081_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_1082_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1058_, v_options_1056_, v___x_1081_);
lean_dec_ref(v_options_1056_);
lean_dec_ref(v_inheritedTraceOptions_1058_);
if (v___x_1082_ == 0)
{
lean_del_object(v___x_1078_);
lean_del_object(v___x_1073_);
v___y_1030_ = v_fst_1071_;
v___y_1031_ = v_snd_1076_;
v___y_1032_ = v_fst_1075_;
v___y_1033_ = v_a_1017_;
v___y_1034_ = v_a_1018_;
v___y_1035_ = v_a_1019_;
v___y_1036_ = v_a_1020_;
v___y_1037_ = v_a_1021_;
v___y_1038_ = v_a_1022_;
v___y_1039_ = v_a_1023_;
v___y_1040_ = v_a_1024_;
v___y_1041_ = v_a_1025_;
v___y_1042_ = v___x_1062_;
v___y_1043_ = v_a_1027_;
goto v___jp_1029_;
}
else
{
lean_object* v___y_1083_; uint8_t v___y_1084_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_1071_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v___x_1062_, v_a_1027_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
if (v___y_1084_ == 0)
{
lean_object* v___y_1085_; uint8_t v___y_1086_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v___x_1062_, v_a_1027_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
if (v___y_1086_ == 0)
{
lean_object* v___y_1087_; uint8_t v___y_1088_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_fst_1075_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v___x_1062_, v_a_1027_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
if (v___y_1088_ == 0)
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1092_; 
v___x_1089_ = l_Lean_MessageData_ofExpr(v___y_1083_);
v___x_1090_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
if (v_isShared_1079_ == 0)
{
lean_ctor_set_tag(v___x_1078_, 8);
lean_ctor_set(v___x_1078_, 1, v___x_1090_);
lean_ctor_set(v___x_1078_, 0, v___x_1089_);
v___x_1092_ = v___x_1078_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_1089_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v___x_1090_);
v___x_1092_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
lean_object* v___x_1093_; lean_object* v___x_1095_; 
v___x_1093_ = l_Lean_MessageData_ofExpr(v___y_1085_);
if (v_isShared_1074_ == 0)
{
lean_ctor_set_tag(v___x_1073_, 8);
lean_ctor_set(v___x_1073_, 1, v___x_1093_);
lean_ctor_set(v___x_1073_, 0, v___x_1092_);
v___x_1095_ = v___x_1073_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1092_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v___x_1093_);
v___x_1095_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___y_1099_; uint8_t v___y_1100_; 
v___x_1096_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1096_, 0, v___x_1095_);
lean_ctor_set(v___x_1096_, 1, v___x_1090_);
v___x_1097_ = l_Lean_MessageData_ofExpr(v___y_1087_);
v___x_1098_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_1080_, v___x_1098_, v_a_1024_, v_a_1025_, v___x_1062_, v_a_1027_);
v___y_1099_ = _res.v0;
v___y_1100_ = _res.v1;
}
if (v___y_1100_ == 0)
{
lean_dec(v___y_1099_);
v___y_1030_ = v_fst_1071_;
v___y_1031_ = v_snd_1076_;
v___y_1032_ = v_fst_1075_;
v___y_1033_ = v_a_1017_;
v___y_1034_ = v_a_1018_;
v___y_1035_ = v_a_1019_;
v___y_1036_ = v_a_1020_;
v___y_1037_ = v_a_1021_;
v___y_1038_ = v_a_1022_;
v___y_1039_ = v_a_1023_;
v___y_1040_ = v_a_1024_;
v___y_1041_ = v_a_1025_;
v___y_1042_ = v___x_1062_;
v___y_1043_ = v_a_1027_;
goto v___jp_1029_;
}
else
{
uint8_t v_tag_1101_; 
lean_dec(v_snd_1076_);
lean_dec(v_fst_1075_);
lean_dec(v_fst_1071_);
lean_dec_ref_known(v___x_1062_, 3);
lean_dec_ref(v_c_1016_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1099_, v_tag_1101_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1104_; 
lean_dec(v___y_1085_);
lean_dec(v___y_1083_);
lean_del_object(v___x_1078_);
lean_dec(v_snd_1076_);
lean_dec(v_fst_1075_);
lean_del_object(v___x_1073_);
lean_dec(v_fst_1071_);
lean_dec_ref_known(v___x_1062_, 3);
lean_dec_ref(v_c_1016_);
v_tag_1104_ = 1;
struct lean_results_1 _res = {v___y_1087_, v_tag_1104_};
return _res;
}
}
else
{
uint8_t v_tag_1105_; 
lean_dec(v___y_1083_);
lean_del_object(v___x_1078_);
lean_dec(v_snd_1076_);
lean_dec(v_fst_1075_);
lean_del_object(v___x_1073_);
lean_dec(v_fst_1071_);
lean_dec_ref_known(v___x_1062_, 3);
lean_dec_ref(v_c_1016_);
v_tag_1105_ = 1;
struct lean_results_1 _res = {v___y_1085_, v_tag_1105_};
return _res;
}
}
else
{
uint8_t v_tag_1106_; 
lean_del_object(v___x_1078_);
lean_dec(v_snd_1076_);
lean_dec(v_fst_1075_);
lean_del_object(v___x_1073_);
lean_dec(v_fst_1071_);
lean_dec_ref_known(v___x_1062_, 3);
lean_dec_ref(v_c_1016_);
v_tag_1106_ = 1;
struct lean_results_1 _res = {v___y_1083_, v_tag_1106_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1110_; 
lean_dec(v___y_1063_);
lean_dec_ref_known(v___x_1062_, 3);
lean_dec_ref(v_inheritedTraceOptions_1058_);
lean_dec_ref(v_options_1056_);
v_tag_1110_ = 0;
struct lean_results_1 _res = {v_c_1016_, v_tag_1110_};
return _res;
}
}
else
{
uint8_t v_tag_1111_; 
lean_dec_ref_known(v___x_1062_, 3);
lean_dec_ref(v_inheritedTraceOptions_1058_);
lean_dec_ref(v_options_1056_);
lean_dec_ref(v_c_1016_);
v_tag_1111_ = 1;
struct lean_results_1 _res = {v___y_1063_, v_tag_1111_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts___boxed(lean_object* v_c_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_){
_start:
{
lean_object* v_res_1130_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(v_c_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_);
v_res_1130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1130_, 0, _res.v0);
}
lean_dec(v_a_1128_);
lean_dec(v_a_1126_);
lean_dec_ref(v_a_1125_);
lean_dec(v_a_1124_);
lean_dec_ref(v_a_1123_);
lean_dec(v_a_1122_);
lean_dec_ref(v_a_1121_);
lean_dec(v_a_1120_);
lean_dec(v_a_1119_);
lean_dec(v_a_1118_);
return v_res_1130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_msg_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_ref_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; lean_object* v___x_1140_; uint8_t v_tag_1141_; 
v_ref_1137_ = lean_ctor_get(v___y_1134_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2_spec__5(v_msg_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
lean_inc(v_ref_1137_);
v___x_1140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1140_, 0, v_ref_1137_);
lean_ctor_set(v___x_1140_, 1, v___y_1138_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___x_1140_, v_tag_1141_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_msg_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v_res_1148_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v_msg_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_);
v_res_1148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1148_, 0, _res.v0);
}
lean_dec(v___y_1146_);
lean_dec_ref(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
return v_res_1148_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__0));
v___x_1151_ = l_Lean_stringToMessageData(v___x_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
lean_object* v___y_1164_; uint8_t v___y_1165_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
v___y_1164_ = _res.v0;
v___y_1165_ = _res.v1;
}
if (v___y_1165_ == 0)
{
lean_object* v_leFn_x3f_1166_; 
v_leFn_x3f_1166_ = lean_ctor_get(v___y_1164_, 20);
lean_inc(v_leFn_x3f_1166_);
lean_dec(v___y_1164_);
if (lean_obj_tag(v_leFn_x3f_1166_) == 1)
{
lean_object* v_val_1167_; uint8_t v_tag_1168_; 
v_val_1167_ = lean_ctor_get(v_leFn_x3f_1166_, 0);
lean_inc(v_val_1167_);
lean_dec_ref_known(v_leFn_x3f_1166_, 1);
v_tag_1168_ = 0;
struct lean_results_1 _res = {v_val_1167_, v_tag_1168_};
return _res;
}
else
{
lean_object* v___x_1169_; 
lean_dec(v_leFn_x3f_1166_);
v___x_1169_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1169_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
}
}
else
{
uint8_t v_tag_1172_; 
v_tag_1172_ = 1;
struct lean_results_1 _res = {v___y_1164_, v_tag_1172_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1___boxed(lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v_res_1185_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_);
v_res_1185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1185_, 0, _res.v0);
}
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec_ref(v___y_1178_);
lean_dec(v___y_1177_);
lean_dec_ref(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec(v___y_1173_);
return v_res_1185_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__0));
v___x_1188_ = l_Lean_stringToMessageData(v___x_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v___y_1201_; uint8_t v___y_1202_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
if (v___y_1202_ == 0)
{
lean_object* v_ltFn_x3f_1203_; 
v_ltFn_x3f_1203_ = lean_ctor_get(v___y_1201_, 21);
lean_inc(v_ltFn_x3f_1203_);
lean_dec(v___y_1201_);
if (lean_obj_tag(v_ltFn_x3f_1203_) == 1)
{
lean_object* v_val_1204_; uint8_t v_tag_1205_; 
v_val_1204_ = lean_ctor_get(v_ltFn_x3f_1203_, 0);
lean_inc(v_val_1204_);
lean_dec_ref_known(v_ltFn_x3f_1203_, 1);
v_tag_1205_ = 0;
struct lean_results_1 _res = {v_val_1204_, v_tag_1205_};
return _res;
}
else
{
lean_object* v___x_1206_; 
lean_dec(v_ltFn_x3f_1203_);
v___x_1206_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1206_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
}
}
else
{
uint8_t v_tag_1209_; 
v_tag_1209_ = 1;
struct lean_results_1 _res = {v___y_1201_, v_tag_1209_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2___boxed(lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v_res_1222_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
v_res_1222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1222_, 0, _res.v0);
}
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_dec(v___y_1218_);
lean_dec_ref(v___y_1217_);
lean_dec(v___y_1216_);
lean_dec_ref(v___y_1215_);
lean_dec(v___y_1214_);
lean_dec_ref(v___y_1213_);
lean_dec(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec(v___y_1210_);
return v_res_1222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(lean_object* v_p_1223_, uint8_t v_strict_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
if (v_strict_1224_ == 0)
{
lean_object* v___y_1237_; uint8_t v___y_1238_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1(v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v___y_1237_ = _res.v0;
v___y_1238_ = _res.v1;
}
if (v___y_1238_ == 0)
{
lean_object* v___y_1239_; uint8_t v___y_1240_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_1223_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v___y_1239_ = _res.v0;
v___y_1240_ = _res.v1;
}
if (v___y_1240_ == 0)
{
lean_object* v___y_1241_; uint8_t v___y_1242_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
lean_object* v_ofNatZero_1243_; lean_object* v___x_1244_; uint8_t v_tag_1245_; 
v_ofNatZero_1243_ = lean_ctor_get(v___y_1241_, 18);
lean_inc_ref(v_ofNatZero_1243_);
lean_dec(v___y_1241_);
v___x_1244_ = l_Lean_mkAppB(v___y_1237_, v___y_1239_, v_ofNatZero_1243_);
v_tag_1245_ = 0;
struct lean_results_1 _res = {v___x_1244_, v_tag_1245_};
return _res;
}
else
{
uint8_t v_tag_1246_; 
lean_dec(v___y_1239_);
lean_dec(v___y_1237_);
v_tag_1246_ = 1;
struct lean_results_1 _res = {v___y_1241_, v_tag_1246_};
return _res;
}
}
else
{
lean_dec(v___y_1237_);
struct lean_results_1 _res = {v___y_1239_, v___y_1240_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1237_, v___y_1238_};
return _res;
}
}
else
{
lean_object* v___y_1247_; uint8_t v___y_1248_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__2(v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v___y_1247_ = _res.v0;
v___y_1248_ = _res.v1;
}
if (v___y_1248_ == 0)
{
lean_object* v___y_1249_; uint8_t v___y_1250_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0(v_p_1223_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v___y_1249_ = _res.v0;
v___y_1250_ = _res.v1;
}
if (v___y_1250_ == 0)
{
lean_object* v___y_1251_; uint8_t v___y_1252_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v___y_1251_ = _res.v0;
v___y_1252_ = _res.v1;
}
if (v___y_1252_ == 0)
{
lean_object* v_ofNatZero_1253_; lean_object* v___x_1254_; uint8_t v_tag_1255_; 
v_ofNatZero_1253_ = lean_ctor_get(v___y_1251_, 18);
lean_inc_ref(v_ofNatZero_1253_);
lean_dec(v___y_1251_);
v___x_1254_ = l_Lean_mkAppB(v___y_1247_, v___y_1249_, v_ofNatZero_1253_);
v_tag_1255_ = 0;
struct lean_results_1 _res = {v___x_1254_, v_tag_1255_};
return _res;
}
else
{
uint8_t v_tag_1256_; 
lean_dec(v___y_1249_);
lean_dec(v___y_1247_);
v_tag_1256_ = 1;
struct lean_results_1 _res = {v___y_1251_, v_tag_1256_};
return _res;
}
}
else
{
lean_dec(v___y_1247_);
struct lean_results_1 _res = {v___y_1249_, v___y_1250_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1247_, v___y_1248_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0___boxed(lean_object* v_p_1257_, lean_object* v_strict_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
uint8_t v_strict_boxed_1271_; lean_object* v_res_1272_; 
v_strict_boxed_1271_ = lean_unbox(v_strict_1258_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(v_p_1257_, v_strict_boxed_1271_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
v_res_1272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1272_, 0, _res.v0);
}
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
lean_dec(v___y_1263_);
lean_dec_ref(v___y_1262_);
lean_dec(v___y_1261_);
lean_dec(v___y_1260_);
lean_dec(v___y_1259_);
lean_dec(v_p_1257_);
return v_res_1272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(lean_object* v_c_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_p_1286_; uint8_t v_strict_1287_; 
v_p_1286_ = lean_ctor_get(v_c_1273_, 0);
v_strict_1287_ = lean_ctor_get_uint8(v_c_1273_, sizeof(void*)*2);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0(v_p_1286_, v_strict_1287_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0___boxed(lean_object* v_c_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
lean_object* v_res_1303_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(v_c_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1298_);
lean_dec(v___y_1297_);
lean_dec_ref(v___y_1296_);
lean_dec(v___y_1295_);
lean_dec_ref(v___y_1294_);
lean_dec(v___y_1293_);
lean_dec(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v_c_1290_);
return v_res_1303_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(lean_object* v_a_1304_, lean_object* v_x_1305_, lean_object* v_c_u2081_1306_, lean_object* v_b_1307_, lean_object* v_c_u2082_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_){
_start:
{
lean_object* v_toCold_1321_; lean_object* v_options_1322_; lean_object* v_p_1323_; lean_object* v_p_1324_; uint8_t v_strict_1325_; lean_object* v_inheritedTraceOptions_1326_; uint8_t v_hasTrace_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v_p_1332_; 
v_toCold_1321_ = lean_ctor_get(v_a_1318_, 0);
v_options_1322_ = lean_ctor_get(v_toCold_1321_, 2);
v_p_1323_ = lean_ctor_get(v_c_u2081_1306_, 0);
v_p_1324_ = lean_ctor_get(v_c_u2082_1308_, 0);
v_strict_1325_ = lean_ctor_get_uint8(v_c_u2082_1308_, sizeof(void*)*2);
v_inheritedTraceOptions_1326_ = lean_ctor_get(v_toCold_1321_, 11);
v_hasTrace_1327_ = lean_ctor_get_uint8(v_options_1322_, sizeof(void*)*1);
v___x_1328_ = lean_nat_to_int(v_a_1304_);
lean_inc(v_p_1324_);
v___x_1329_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1324_, v___x_1328_);
lean_dec(v___x_1328_);
v___x_1330_ = lean_int_neg(v_b_1307_);
lean_inc(v_p_1323_);
v___x_1331_ = l_Lean_Grind_Linarith_Poly_mul(v_p_1323_, v___x_1330_);
lean_dec(v___x_1330_);
v_p_1332_ = l_Lean_Grind_Linarith_Poly_combine(v___x_1329_, v___x_1331_);
if (v_hasTrace_1327_ == 0)
{
goto v___jp_1333_;
}
else
{
lean_object* v_cls_1337_; lean_object* v___x_1338_; uint8_t v___x_1339_; 
v_cls_1337_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__1));
v___x_1338_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__2);
v___x_1339_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1326_, v_options_1322_, v___x_1338_);
if (v___x_1339_ == 0)
{
goto v___jp_1333_;
}
else
{
lean_object* v___y_1340_; uint8_t v___y_1341_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_1305_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1340_ = _res.v0;
v___y_1341_ = _res.v1;
}
if (v___y_1341_ == 0)
{
lean_object* v___y_1342_; uint8_t v___y_1343_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_u2081_1306_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1342_ = _res.v0;
v___y_1343_ = _res.v1;
}
if (v___y_1343_ == 0)
{
lean_object* v___y_1344_; uint8_t v___y_1345_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0(v_c_u2082_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___y_1354_; uint8_t v___y_1355_; 
v___x_1346_ = l_Lean_MessageData_ofExpr(v___y_1340_);
v___x_1347_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_1348_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1346_);
lean_ctor_set(v___x_1348_, 1, v___x_1347_);
v___x_1349_ = l_Lean_MessageData_ofExpr(v___y_1342_);
v___x_1350_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1348_);
lean_ctor_set(v___x_1350_, 1, v___x_1349_);
v___x_1351_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
lean_ctor_set(v___x_1351_, 1, v___x_1347_);
v___x_1352_ = l_Lean_MessageData_ofExpr(v___y_1344_);
v___x_1353_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1351_);
lean_ctor_set(v___x_1353_, 1, v___x_1352_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_1337_, v___x_1353_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
lean_dec(v___y_1354_);
goto v___jp_1333_;
}
else
{
uint8_t v_tag_1356_; 
lean_dec(v_p_1332_);
lean_dec_ref(v_c_u2082_1308_);
lean_dec_ref(v_c_u2081_1306_);
lean_dec(v_x_1305_);
v_tag_1356_ = 1;
struct lean_results_1 _res = {v___y_1354_, v_tag_1356_};
return _res;
}
}
else
{
uint8_t v_tag_1357_; 
lean_dec(v___y_1342_);
lean_dec(v___y_1340_);
lean_dec(v_p_1332_);
lean_dec_ref(v_c_u2082_1308_);
lean_dec_ref(v_c_u2081_1306_);
lean_dec(v_x_1305_);
v_tag_1357_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1357_};
return _res;
}
}
else
{
uint8_t v_tag_1358_; 
lean_dec(v___y_1340_);
lean_dec(v_p_1332_);
lean_dec_ref(v_c_u2082_1308_);
lean_dec_ref(v_c_u2081_1306_);
lean_dec(v_x_1305_);
v_tag_1358_ = 1;
struct lean_results_1 _res = {v___y_1342_, v_tag_1358_};
return _res;
}
}
else
{
uint8_t v_tag_1359_; 
lean_dec(v_p_1332_);
lean_dec_ref(v_c_u2082_1308_);
lean_dec_ref(v_c_u2081_1306_);
lean_dec(v_x_1305_);
v_tag_1359_ = 1;
struct lean_results_1 _res = {v___y_1340_, v_tag_1359_};
return _res;
}
}
}
v___jp_1333_:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; uint8_t v_tag_1336_; 
v___x_1334_ = lean_alloc_ctor(13, 3, 0);
lean_ctor_set(v___x_1334_, 0, v_x_1305_);
lean_ctor_set(v___x_1334_, 1, v_c_u2081_1306_);
lean_ctor_set(v___x_1334_, 2, v_c_u2082_1308_);
v___x_1335_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1335_, 0, v_p_1332_);
lean_ctor_set(v___x_1335_, 1, v___x_1334_);
lean_ctor_set_uint8(v___x_1335_, sizeof(void*)*2, v_strict_1325_);
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1335_, v_tag_1336_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq___boxed(lean_object** _args){
lean_object* v_a_1360_ = _args[0];
lean_object* v_x_1361_ = _args[1];
lean_object* v_c_u2081_1362_ = _args[2];
lean_object* v_b_1363_ = _args[3];
lean_object* v_c_u2082_1364_ = _args[4];
lean_object* v_a_1365_ = _args[5];
lean_object* v_a_1366_ = _args[6];
lean_object* v_a_1367_ = _args[7];
lean_object* v_a_1368_ = _args[8];
lean_object* v_a_1369_ = _args[9];
lean_object* v_a_1370_ = _args[10];
lean_object* v_a_1371_ = _args[11];
lean_object* v_a_1372_ = _args[12];
lean_object* v_a_1373_ = _args[13];
lean_object* v_a_1374_ = _args[14];
lean_object* v_a_1375_ = _args[15];
lean_object* v_a_1376_ = _args[16];
_start:
{
lean_object* v_res_1377_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(v_a_1360_, v_x_1361_, v_c_u2081_1362_, v_b_1363_, v_c_u2082_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_, v_a_1374_, v_a_1375_);
v_res_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1377_, 0, _res.v0);
}
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
lean_dec(v_a_1373_);
lean_dec_ref(v_a_1372_);
lean_dec(v_a_1371_);
lean_dec_ref(v_a_1370_);
lean_dec(v_a_1369_);
lean_dec_ref(v_a_1368_);
lean_dec(v_a_1367_);
lean_dec(v_a_1366_);
lean_dec(v_a_1365_);
lean_dec(v_b_1363_);
return v_res_1377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1378_, lean_object* v_msg_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___redArg(v_msg_1379_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1394_, lean_object* v_msg_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_res_1408_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1394_, v_msg_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
v_res_1408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1408_, 0, _res.v0);
}
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec(v___y_1397_);
lean_dec(v___y_1396_);
return v_res_1408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(lean_object* v_a_1417_, lean_object* v_x_1418_, lean_object* v_c_u2081_1419_, lean_object* v_as_1420_, size_t v_sz_1421_, size_t v_i_1422_, lean_object* v_b_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
uint8_t v___x_1436_; 
v___x_1436_ = lean_usize_dec_lt(v_i_1422_, v_sz_1421_);
if (v___x_1436_ == 0)
{
uint8_t v_tag_1437_; 
lean_dec_ref(v_c_u2081_1419_);
lean_dec(v_x_1418_);
lean_dec(v_a_1417_);
v_tag_1437_ = 0;
struct lean_results_1 _res = {v_b_1423_, v_tag_1437_};
return _res;
}
else
{
lean_object* v_a_1438_; lean_object* v_fst_1439_; lean_object* v_snd_1440_; lean_object* v___x_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
lean_dec_ref(v_b_1423_);
v_a_1438_ = lean_array_uget_borrowed(v_as_1420_, v_i_1422_);
v_fst_1439_ = lean_ctor_get(v_a_1438_, 0);
v_snd_1440_ = lean_ctor_get(v_a_1438_, 1);
v___x_1441_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
lean_inc(v_snd_1440_);
lean_inc_ref(v_c_u2081_1419_);
lean_inc(v_x_1418_);
lean_inc(v_a_1417_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_IneqCnstr_applyEq(v_a_1417_, v_x_1418_, v_c_u2081_1419_, v_fst_1439_, v_snd_1440_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___y_1444_; uint8_t v___y_1445_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___y_1442_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v___y_1444_ = _res.v0;
v___y_1445_ = _res.v1;
}
if (v___y_1445_ == 0)
{
lean_object* v___y_1446_; uint8_t v___y_1447_; 
lean_dec(v___y_1444_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v___y_1446_ = _res.v0;
v___y_1447_ = _res.v1;
}
if (v___y_1447_ == 0)
{
uint8_t v___x_1448_; 
v___x_1448_ = lean_unbox(v___y_1446_);
lean_dec(v___y_1446_);
if (v___x_1448_ == 0)
{
size_t v___x_1449_; size_t v___x_1450_; 
v___x_1449_ = ((size_t)1ULL);
v___x_1450_ = lean_usize_add(v_i_1422_, v___x_1449_);
v_i_1422_ = v___x_1450_;
v_b_1423_ = v___x_1441_;
goto _start;
}
else
{
lean_object* v___x_1453_; uint8_t v_tag_1454_; 
lean_dec_ref(v_c_u2081_1419_);
lean_dec(v_x_1418_);
lean_dec(v_a_1417_);
v___x_1453_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2));
v_tag_1454_ = 0;
struct lean_results_1 _res = {v___x_1453_, v_tag_1454_};
return _res;
}
}
else
{
uint8_t v_tag_1455_; 
lean_dec_ref(v_c_u2081_1419_);
lean_dec(v_x_1418_);
lean_dec(v_a_1417_);
v_tag_1455_ = 1;
struct lean_results_1 _res = {v___y_1446_, v_tag_1455_};
return _res;
}
}
else
{
uint8_t v_tag_1456_; 
lean_dec_ref(v_c_u2081_1419_);
lean_dec(v_x_1418_);
lean_dec(v_a_1417_);
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1444_, v_tag_1456_};
return _res;
}
}
else
{
uint8_t v_tag_1457_; 
lean_dec_ref(v_c_u2081_1419_);
lean_dec(v_x_1418_);
lean_dec(v_a_1417_);
v_tag_1457_ = 1;
struct lean_results_1 _res = {v___y_1442_, v_tag_1457_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___boxed(lean_object** _args){
lean_object* v_a_1458_ = _args[0];
lean_object* v_x_1459_ = _args[1];
lean_object* v_c_u2081_1460_ = _args[2];
lean_object* v_as_1461_ = _args[3];
lean_object* v_sz_1462_ = _args[4];
lean_object* v_i_1463_ = _args[5];
lean_object* v_b_1464_ = _args[6];
lean_object* v___y_1465_ = _args[7];
lean_object* v___y_1466_ = _args[8];
lean_object* v___y_1467_ = _args[9];
lean_object* v___y_1468_ = _args[10];
lean_object* v___y_1469_ = _args[11];
lean_object* v___y_1470_ = _args[12];
lean_object* v___y_1471_ = _args[13];
lean_object* v___y_1472_ = _args[14];
lean_object* v___y_1473_ = _args[15];
lean_object* v___y_1474_ = _args[16];
lean_object* v___y_1475_ = _args[17];
lean_object* v___y_1476_ = _args[18];
_start:
{
size_t v_sz_boxed_1477_; size_t v_i_boxed_1478_; lean_object* v_res_1479_; 
v_sz_boxed_1477_ = lean_unbox_usize(v_sz_1462_);
lean_dec(v_sz_1462_);
v_i_boxed_1478_ = lean_unbox_usize(v_i_1463_);
lean_dec(v_i_1463_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(v_a_1458_, v_x_1459_, v_c_u2081_1460_, v_as_1461_, v_sz_boxed_1477_, v_i_boxed_1478_, v_b_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v_res_1479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1479_, 0, _res.v0);
}
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1471_);
lean_dec_ref(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec(v___y_1465_);
lean_dec_ref(v_as_1461_);
return v_res_1479_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(lean_object* v_a_1480_, lean_object* v_x_1481_, lean_object* v_c_u2081_1482_, lean_object* v_todo_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; size_t v_sz_1498_; size_t v___x_1499_; lean_object* v___y_1500_; uint8_t v___y_1501_; 
v___x_1496_ = lean_box(0);
v___x_1497_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
v_sz_1498_ = lean_array_size(v_todo_1483_);
v___x_1499_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0(v_a_1480_, v_x_1481_, v_c_u2081_1482_, v_todo_1483_, v_sz_1498_, v___x_1499_, v___x_1497_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
if (v___y_1501_ == 0)
{
lean_object* v_fst_1502_; 
v_fst_1502_ = lean_ctor_get(v___y_1500_, 0);
lean_inc(v_fst_1502_);
lean_dec(v___y_1500_);
if (!lean_is_scalar(v_fst_1502_))
{
lean_object* v_val_1504_; uint8_t v_tag_1505_; 
v_val_1504_ = lean_ctor_get(v_fst_1502_, 0);
lean_inc(v_val_1504_);
lean_dec_ref_known(v_fst_1502_, 1);
v_tag_1505_ = 0;
struct lean_results_1 _res = {v_val_1504_, v_tag_1505_};
return _res;
}
else
{
uint8_t v_tag_1503_; 
v_tag_1503_ = 0;
struct lean_results_1 _res = {v___x_1496_, v_tag_1503_};
return _res;
}
}
else
{
uint8_t v_tag_1506_; 
v_tag_1506_ = 1;
struct lean_results_1 _res = {v___y_1500_, v_tag_1506_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs___boxed(lean_object* v_a_1507_, lean_object* v_x_1508_, lean_object* v_c_u2081_1509_, lean_object* v_todo_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_){
_start:
{
lean_object* v_res_1523_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_1507_, v_x_1508_, v_c_u2081_1509_, v_todo_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_);
v_res_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1523_, 0, _res.v0);
}
lean_dec(v_a_1521_);
lean_dec_ref(v_a_1520_);
lean_dec(v_a_1519_);
lean_dec_ref(v_a_1518_);
lean_dec(v_a_1517_);
lean_dec_ref(v_a_1516_);
lean_dec(v_a_1515_);
lean_dec_ref(v_a_1514_);
lean_dec(v_a_1513_);
lean_dec(v_a_1512_);
lean_dec(v_a_1511_);
lean_dec_ref(v_todo_1510_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_1524_, lean_object* v_as_1525_, size_t v_sz_1526_, size_t v_i_1527_, lean_object* v_b_1528_){
_start:
{
uint8_t v___x_1529_; 
v___x_1529_ = lean_usize_dec_lt(v_i_1527_, v_sz_1526_);
if (v___x_1529_ == 0)
{
return v_b_1528_;
}
else
{
lean_object* v_snd_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1563_; 
v_snd_1530_ = lean_ctor_get(v_b_1528_, 1);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_b_1528_);
if (v_isSharedCheck_1563_ == 0)
{
lean_object* v_unused_1564_; 
v_unused_1564_ = lean_ctor_get(v_b_1528_, 0);
lean_dec(v_unused_1564_);
v___x_1532_ = v_b_1528_;
v_isShared_1533_ = v_isSharedCheck_1563_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_snd_1530_);
lean_dec(v_b_1528_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1563_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v_fst_1534_; lean_object* v_snd_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1562_; 
v_fst_1534_ = lean_ctor_get(v_snd_1530_, 0);
v_snd_1535_ = lean_ctor_get(v_snd_1530_, 1);
v_isSharedCheck_1562_ = !lean_is_exclusive(v_snd_1530_);
if (v_isSharedCheck_1562_ == 0)
{
v___x_1537_ = v_snd_1530_;
v_isShared_1538_ = v_isSharedCheck_1562_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_snd_1535_);
lean_inc(v_fst_1534_);
lean_dec(v_snd_1530_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1562_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v_a_1539_; lean_object* v_p_1540_; lean_object* v___x_1541_; lean_object* v_a_1543_; lean_object* v_b_1550_; lean_object* v___x_1551_; uint8_t v___x_1552_; 
v_a_1539_ = lean_array_uget_borrowed(v_as_1525_, v_i_1527_);
v_p_1540_ = lean_ctor_get(v_a_1539_, 0);
v___x_1541_ = lean_box(0);
v_b_1550_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_1540_, v_x_1524_);
v___x_1551_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_1552_ = lean_int_dec_eq(v_b_1550_, v___x_1551_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1554_; 
lean_inc(v_a_1539_);
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v_a_1539_);
lean_ctor_set(v___x_1532_, 0, v_b_1550_);
v___x_1554_ = v___x_1532_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_b_1550_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v_a_1539_);
v___x_1554_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
lean_object* v_todo_1555_; lean_object* v___x_1556_; 
v_todo_1555_ = lean_array_push(v_snd_1535_, v___x_1554_);
v___x_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1556_, 0, v_fst_1534_);
lean_ctor_set(v___x_1556_, 1, v_todo_1555_);
v_a_1543_ = v___x_1556_;
goto v___jp_1542_;
}
}
else
{
lean_object* v_cs_x27_1558_; lean_object* v___x_1560_; 
lean_dec(v_b_1550_);
lean_inc(v_a_1539_);
v_cs_x27_1558_ = l_Lean_PersistentArray_push___redArg(v_fst_1534_, v_a_1539_);
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 1, v_snd_1535_);
lean_ctor_set(v___x_1532_, 0, v_cs_x27_1558_);
v___x_1560_ = v___x_1532_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_cs_x27_1558_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v_snd_1535_);
v___x_1560_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
v_a_1543_ = v___x_1560_;
goto v___jp_1542_;
}
}
v___jp_1542_:
{
lean_object* v___x_1545_; 
if (v_isShared_1538_ == 0)
{
lean_ctor_set(v___x_1537_, 1, v_a_1543_);
lean_ctor_set(v___x_1537_, 0, v___x_1541_);
v___x_1545_ = v___x_1537_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v_a_1543_);
v___x_1545_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
size_t v___x_1546_; size_t v___x_1547_; 
v___x_1546_ = ((size_t)1ULL);
v___x_1547_ = lean_usize_add(v_i_1527_, v___x_1546_);
v_i_1527_ = v___x_1547_;
v_b_1528_ = v___x_1545_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_x_1565_, lean_object* v_as_1566_, lean_object* v_sz_1567_, lean_object* v_i_1568_, lean_object* v_b_1569_){
_start:
{
size_t v_sz_boxed_1570_; size_t v_i_boxed_1571_; lean_object* v_res_1572_; 
v_sz_boxed_1570_ = lean_unbox_usize(v_sz_1567_);
lean_dec(v_sz_1567_);
v_i_boxed_1571_ = lean_unbox_usize(v_i_1568_);
lean_dec(v_i_1568_);
v_res_1572_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(v_x_1565_, v_as_1566_, v_sz_boxed_1570_, v_i_boxed_1571_, v_b_1569_);
lean_dec_ref(v_as_1566_);
lean_dec(v_x_1565_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(lean_object* v_x_1573_, lean_object* v_as_1574_, size_t v_sz_1575_, size_t v_i_1576_, lean_object* v_b_1577_){
_start:
{
uint8_t v___x_1578_; 
v___x_1578_ = lean_usize_dec_lt(v_i_1576_, v_sz_1575_);
if (v___x_1578_ == 0)
{
return v_b_1577_;
}
else
{
lean_object* v_snd_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1612_; 
v_snd_1579_ = lean_ctor_get(v_b_1577_, 1);
v_isSharedCheck_1612_ = !lean_is_exclusive(v_b_1577_);
if (v_isSharedCheck_1612_ == 0)
{
lean_object* v_unused_1613_; 
v_unused_1613_ = lean_ctor_get(v_b_1577_, 0);
lean_dec(v_unused_1613_);
v___x_1581_ = v_b_1577_;
v_isShared_1582_ = v_isSharedCheck_1612_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_snd_1579_);
lean_dec(v_b_1577_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1612_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v_fst_1583_; lean_object* v_snd_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1611_; 
v_fst_1583_ = lean_ctor_get(v_snd_1579_, 0);
v_snd_1584_ = lean_ctor_get(v_snd_1579_, 1);
v_isSharedCheck_1611_ = !lean_is_exclusive(v_snd_1579_);
if (v_isSharedCheck_1611_ == 0)
{
v___x_1586_ = v_snd_1579_;
v_isShared_1587_ = v_isSharedCheck_1611_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_snd_1584_);
lean_inc(v_fst_1583_);
lean_dec(v_snd_1579_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1611_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v_a_1588_; lean_object* v_p_1589_; lean_object* v___x_1590_; lean_object* v_a_1592_; lean_object* v_b_1599_; lean_object* v___x_1600_; uint8_t v___x_1601_; 
v_a_1588_ = lean_array_uget_borrowed(v_as_1574_, v_i_1576_);
v_p_1589_ = lean_ctor_get(v_a_1588_, 0);
v___x_1590_ = lean_box(0);
v_b_1599_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_1589_, v_x_1573_);
v___x_1600_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_1601_ = lean_int_dec_eq(v_b_1599_, v___x_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1603_; 
lean_inc(v_a_1588_);
if (v_isShared_1582_ == 0)
{
lean_ctor_set(v___x_1581_, 1, v_a_1588_);
lean_ctor_set(v___x_1581_, 0, v_b_1599_);
v___x_1603_ = v___x_1581_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_b_1599_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_a_1588_);
v___x_1603_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
lean_object* v_todo_1604_; lean_object* v___x_1605_; 
v_todo_1604_ = lean_array_push(v_snd_1584_, v___x_1603_);
v___x_1605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1605_, 0, v_fst_1583_);
lean_ctor_set(v___x_1605_, 1, v_todo_1604_);
v_a_1592_ = v___x_1605_;
goto v___jp_1591_;
}
}
else
{
lean_object* v_cs_x27_1607_; lean_object* v___x_1609_; 
lean_dec(v_b_1599_);
lean_inc(v_a_1588_);
v_cs_x27_1607_ = l_Lean_PersistentArray_push___redArg(v_fst_1583_, v_a_1588_);
if (v_isShared_1582_ == 0)
{
lean_ctor_set(v___x_1581_, 1, v_snd_1584_);
lean_ctor_set(v___x_1581_, 0, v_cs_x27_1607_);
v___x_1609_ = v___x_1581_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v_cs_x27_1607_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v_snd_1584_);
v___x_1609_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
v_a_1592_ = v___x_1609_;
goto v___jp_1591_;
}
}
v___jp_1591_:
{
lean_object* v___x_1594_; 
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 1, v_a_1592_);
lean_ctor_set(v___x_1586_, 0, v___x_1590_);
v___x_1594_ = v___x_1586_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1590_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v_a_1592_);
v___x_1594_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
size_t v___x_1595_; size_t v___x_1596_; lean_object* v___x_1597_; 
v___x_1595_ = ((size_t)1ULL);
v___x_1596_ = lean_usize_add(v_i_1576_, v___x_1595_);
v___x_1597_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2_spec__5(v_x_1573_, v_as_1574_, v_sz_1575_, v___x_1596_, v___x_1594_);
return v___x_1597_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2___boxed(lean_object* v_x_1614_, lean_object* v_as_1615_, lean_object* v_sz_1616_, lean_object* v_i_1617_, lean_object* v_b_1618_){
_start:
{
size_t v_sz_boxed_1619_; size_t v_i_boxed_1620_; lean_object* v_res_1621_; 
v_sz_boxed_1619_ = lean_unbox_usize(v_sz_1616_);
lean_dec(v_sz_1616_);
v_i_boxed_1620_ = lean_unbox_usize(v_i_1617_);
lean_dec(v_i_1617_);
v_res_1621_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(v_x_1614_, v_as_1615_, v_sz_boxed_1619_, v_i_boxed_1620_, v_b_1618_);
lean_dec_ref(v_as_1615_);
lean_dec(v_x_1614_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_x_1622_, lean_object* v_as_1623_, size_t v_sz_1624_, size_t v_i_1625_, lean_object* v_b_1626_){
_start:
{
uint8_t v___x_1627_; 
v___x_1627_ = lean_usize_dec_lt(v_i_1625_, v_sz_1624_);
if (v___x_1627_ == 0)
{
return v_b_1626_;
}
else
{
lean_object* v_snd_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1661_; 
v_snd_1628_ = lean_ctor_get(v_b_1626_, 1);
v_isSharedCheck_1661_ = !lean_is_exclusive(v_b_1626_);
if (v_isSharedCheck_1661_ == 0)
{
lean_object* v_unused_1662_; 
v_unused_1662_ = lean_ctor_get(v_b_1626_, 0);
lean_dec(v_unused_1662_);
v___x_1630_ = v_b_1626_;
v_isShared_1631_ = v_isSharedCheck_1661_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_snd_1628_);
lean_dec(v_b_1626_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1661_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v_fst_1632_; lean_object* v_snd_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1660_; 
v_fst_1632_ = lean_ctor_get(v_snd_1628_, 0);
v_snd_1633_ = lean_ctor_get(v_snd_1628_, 1);
v_isSharedCheck_1660_ = !lean_is_exclusive(v_snd_1628_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1635_ = v_snd_1628_;
v_isShared_1636_ = v_isSharedCheck_1660_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_snd_1633_);
lean_inc(v_fst_1632_);
lean_dec(v_snd_1628_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1660_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v_a_1637_; lean_object* v_p_1638_; lean_object* v___x_1639_; lean_object* v_a_1641_; lean_object* v_b_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; 
v_a_1637_ = lean_array_uget_borrowed(v_as_1623_, v_i_1625_);
v_p_1638_ = lean_ctor_get(v_a_1637_, 0);
v___x_1639_ = lean_box(0);
v_b_1648_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_1638_, v_x_1622_);
v___x_1649_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_1650_ = lean_int_dec_eq(v_b_1648_, v___x_1649_);
if (v___x_1650_ == 0)
{
lean_object* v___x_1652_; 
lean_inc(v_a_1637_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 1, v_a_1637_);
lean_ctor_set(v___x_1630_, 0, v_b_1648_);
v___x_1652_ = v___x_1630_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_b_1648_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_a_1637_);
v___x_1652_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v_todo_1653_; lean_object* v___x_1654_; 
v_todo_1653_ = lean_array_push(v_snd_1633_, v___x_1652_);
v___x_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1654_, 0, v_fst_1632_);
lean_ctor_set(v___x_1654_, 1, v_todo_1653_);
v_a_1641_ = v___x_1654_;
goto v___jp_1640_;
}
}
else
{
lean_object* v_cs_x27_1656_; lean_object* v___x_1658_; 
lean_dec(v_b_1648_);
lean_inc(v_a_1637_);
v_cs_x27_1656_ = l_Lean_PersistentArray_push___redArg(v_fst_1632_, v_a_1637_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 1, v_snd_1633_);
lean_ctor_set(v___x_1630_, 0, v_cs_x27_1656_);
v___x_1658_ = v___x_1630_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_cs_x27_1656_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_snd_1633_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
v_a_1641_ = v___x_1658_;
goto v___jp_1640_;
}
}
v___jp_1640_:
{
lean_object* v___x_1643_; 
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 1, v_a_1641_);
lean_ctor_set(v___x_1635_, 0, v___x_1639_);
v___x_1643_ = v___x_1635_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___x_1639_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v_a_1641_);
v___x_1643_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
size_t v___x_1644_; size_t v___x_1645_; 
v___x_1644_ = ((size_t)1ULL);
v___x_1645_ = lean_usize_add(v_i_1625_, v___x_1644_);
v_i_1625_ = v___x_1645_;
v_b_1626_ = v___x_1643_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_x_1663_, lean_object* v_as_1664_, lean_object* v_sz_1665_, lean_object* v_i_1666_, lean_object* v_b_1667_){
_start:
{
size_t v_sz_boxed_1668_; size_t v_i_boxed_1669_; lean_object* v_res_1670_; 
v_sz_boxed_1668_ = lean_unbox_usize(v_sz_1665_);
lean_dec(v_sz_1665_);
v_i_boxed_1669_ = lean_unbox_usize(v_i_1666_);
lean_dec(v_i_1666_);
v_res_1670_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_1663_, v_as_1664_, v_sz_boxed_1668_, v_i_boxed_1669_, v_b_1667_);
lean_dec_ref(v_as_1664_);
lean_dec(v_x_1663_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_1671_, lean_object* v_as_1672_, size_t v_sz_1673_, size_t v_i_1674_, lean_object* v_b_1675_){
_start:
{
uint8_t v___x_1676_; 
v___x_1676_ = lean_usize_dec_lt(v_i_1674_, v_sz_1673_);
if (v___x_1676_ == 0)
{
return v_b_1675_;
}
else
{
lean_object* v_snd_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1710_; 
v_snd_1677_ = lean_ctor_get(v_b_1675_, 1);
v_isSharedCheck_1710_ = !lean_is_exclusive(v_b_1675_);
if (v_isSharedCheck_1710_ == 0)
{
lean_object* v_unused_1711_; 
v_unused_1711_ = lean_ctor_get(v_b_1675_, 0);
lean_dec(v_unused_1711_);
v___x_1679_ = v_b_1675_;
v_isShared_1680_ = v_isSharedCheck_1710_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_snd_1677_);
lean_dec(v_b_1675_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1710_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v_fst_1681_; lean_object* v_snd_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1709_; 
v_fst_1681_ = lean_ctor_get(v_snd_1677_, 0);
v_snd_1682_ = lean_ctor_get(v_snd_1677_, 1);
v_isSharedCheck_1709_ = !lean_is_exclusive(v_snd_1677_);
if (v_isSharedCheck_1709_ == 0)
{
v___x_1684_ = v_snd_1677_;
v_isShared_1685_ = v_isSharedCheck_1709_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_snd_1682_);
lean_inc(v_fst_1681_);
lean_dec(v_snd_1677_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1709_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v_a_1686_; lean_object* v_p_1687_; lean_object* v___x_1688_; lean_object* v_a_1690_; lean_object* v_b_1697_; lean_object* v___x_1698_; uint8_t v___x_1699_; 
v_a_1686_ = lean_array_uget_borrowed(v_as_1672_, v_i_1674_);
v_p_1687_ = lean_ctor_get(v_a_1686_, 0);
v___x_1688_ = lean_box(0);
v_b_1697_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_1687_, v_x_1671_);
v___x_1698_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_1699_ = lean_int_dec_eq(v_b_1697_, v___x_1698_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1701_; 
lean_inc(v_a_1686_);
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 1, v_a_1686_);
lean_ctor_set(v___x_1679_, 0, v_b_1697_);
v___x_1701_ = v___x_1679_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_b_1697_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v_a_1686_);
v___x_1701_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
lean_object* v_todo_1702_; lean_object* v___x_1703_; 
v_todo_1702_ = lean_array_push(v_snd_1682_, v___x_1701_);
v___x_1703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1703_, 0, v_fst_1681_);
lean_ctor_set(v___x_1703_, 1, v_todo_1702_);
v_a_1690_ = v___x_1703_;
goto v___jp_1689_;
}
}
else
{
lean_object* v_cs_x27_1705_; lean_object* v___x_1707_; 
lean_dec(v_b_1697_);
lean_inc(v_a_1686_);
v_cs_x27_1705_ = l_Lean_PersistentArray_push___redArg(v_fst_1681_, v_a_1686_);
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 1, v_snd_1682_);
lean_ctor_set(v___x_1679_, 0, v_cs_x27_1705_);
v___x_1707_ = v___x_1679_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v_cs_x27_1705_);
lean_ctor_set(v_reuseFailAlloc_1708_, 1, v_snd_1682_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
v_a_1690_ = v___x_1707_;
goto v___jp_1689_;
}
}
v___jp_1689_:
{
lean_object* v___x_1692_; 
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 1, v_a_1690_);
lean_ctor_set(v___x_1684_, 0, v___x_1688_);
v___x_1692_ = v___x_1684_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1688_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_a_1690_);
v___x_1692_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
size_t v___x_1693_; size_t v___x_1694_; lean_object* v___x_1695_; 
v___x_1693_ = ((size_t)1ULL);
v___x_1694_ = lean_usize_add(v_i_1674_, v___x_1693_);
v___x_1695_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_1671_, v_as_1672_, v_sz_1673_, v___x_1694_, v___x_1692_);
return v___x_1695_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_1712_, lean_object* v_as_1713_, lean_object* v_sz_1714_, lean_object* v_i_1715_, lean_object* v_b_1716_){
_start:
{
size_t v_sz_boxed_1717_; size_t v_i_boxed_1718_; lean_object* v_res_1719_; 
v_sz_boxed_1717_ = lean_unbox_usize(v_sz_1714_);
lean_dec(v_sz_1714_);
v_i_boxed_1718_ = lean_unbox_usize(v_i_1715_);
lean_dec(v_i_1715_);
v_res_1719_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(v_x_1712_, v_as_1713_, v_sz_boxed_1717_, v_i_boxed_1718_, v_b_1716_);
lean_dec_ref(v_as_1713_);
lean_dec(v_x_1712_);
return v_res_1719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(lean_object* v_init_1720_, lean_object* v_x_1721_, lean_object* v_n_1722_, lean_object* v_b_1723_){
_start:
{
if (lean_ptr_tag(v_n_1722_) == 0)
{
lean_object* v_cs_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; size_t v_sz_1727_; size_t v___x_1728_; lean_object* v___x_1729_; lean_object* v_fst_1730_; 
v_cs_1724_ = lean_ctor_get(v_n_1722_, 0);
v___x_1725_ = lean_box(0);
v___x_1726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1725_);
lean_ctor_set(v___x_1726_, 1, v_b_1723_);
v_sz_1727_ = lean_array_size(v_cs_1724_);
v___x_1728_ = ((size_t)0ULL);
v___x_1729_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(v_init_1720_, v_x_1721_, v_cs_1724_, v_sz_1727_, v___x_1728_, v___x_1726_);
v_fst_1730_ = lean_ctor_get(v___x_1729_, 0);
if (!lean_is_scalar(v_fst_1730_))
{
lean_object* v_val_1733_; 
lean_inc_ref(v_fst_1730_);
lean_dec_ref(v___x_1729_);
v_val_1733_ = lean_ctor_get(v_fst_1730_, 0);
lean_inc(v_val_1733_);
lean_dec_ref_known(v_fst_1730_, 1);
return v_val_1733_;
}
else
{
lean_object* v_snd_1731_; lean_object* v___x_1732_; 
v_snd_1731_ = lean_ctor_get(v___x_1729_, 1);
lean_inc(v_snd_1731_);
lean_dec_ref(v___x_1729_);
v___x_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1732_, 0, v_snd_1731_);
return v___x_1732_;
}
}
else
{
lean_object* v_vs_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; size_t v_sz_1737_; size_t v___x_1738_; lean_object* v___x_1739_; lean_object* v_fst_1740_; 
v_vs_1734_ = lean_ctor_get(v_n_1722_, 0);
v___x_1735_ = lean_box(0);
v___x_1736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1735_);
lean_ctor_set(v___x_1736_, 1, v_b_1723_);
v_sz_1737_ = lean_array_size(v_vs_1734_);
v___x_1738_ = ((size_t)0ULL);
v___x_1739_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__3(v_x_1721_, v_vs_1734_, v_sz_1737_, v___x_1738_, v___x_1736_);
v_fst_1740_ = lean_ctor_get(v___x_1739_, 0);
if (!lean_is_scalar(v_fst_1740_))
{
lean_object* v_val_1743_; 
lean_inc_ref(v_fst_1740_);
lean_dec_ref(v___x_1739_);
v_val_1743_ = lean_ctor_get(v_fst_1740_, 0);
lean_inc(v_val_1743_);
lean_dec_ref_known(v_fst_1740_, 1);
return v_val_1743_;
}
else
{
lean_object* v_snd_1741_; lean_object* v___x_1742_; 
v_snd_1741_ = lean_ctor_get(v___x_1739_, 1);
lean_inc(v_snd_1741_);
lean_dec_ref(v___x_1739_);
v___x_1742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1742_, 0, v_snd_1741_);
return v___x_1742_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(lean_object* v_init_1744_, lean_object* v_x_1745_, lean_object* v_as_1746_, size_t v_sz_1747_, size_t v_i_1748_, lean_object* v_b_1749_){
_start:
{
uint8_t v___x_1750_; 
v___x_1750_ = lean_usize_dec_lt(v_i_1748_, v_sz_1747_);
if (v___x_1750_ == 0)
{
return v_b_1749_;
}
else
{
lean_object* v_snd_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1769_; 
v_snd_1751_ = lean_ctor_get(v_b_1749_, 1);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_b_1749_);
if (v_isSharedCheck_1769_ == 0)
{
lean_object* v_unused_1770_; 
v_unused_1770_ = lean_ctor_get(v_b_1749_, 0);
lean_dec(v_unused_1770_);
v___x_1753_ = v_b_1749_;
v_isShared_1754_ = v_isSharedCheck_1769_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_snd_1751_);
lean_dec(v_b_1749_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1769_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v_a_1755_; lean_object* v___x_1756_; 
v_a_1755_ = lean_array_uget_borrowed(v_as_1746_, v_i_1748_);
lean_inc(v_snd_1751_);
v___x_1756_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_1744_, v_x_1745_, v_a_1755_, v_snd_1751_);
if (lean_ptr_tag(v___x_1756_) == 0)
{
lean_object* v___x_1757_; lean_object* v___x_1759_; 
v___x_1757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1756_);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 0, v___x_1757_);
v___x_1759_ = v___x_1753_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___x_1757_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v_snd_1751_);
v___x_1759_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
return v___x_1759_;
}
}
else
{
lean_object* v_a_1761_; lean_object* v___x_1762_; lean_object* v___x_1764_; 
lean_dec(v_snd_1751_);
v_a_1761_ = lean_ctor_get(v___x_1756_, 0);
lean_inc(v_a_1761_);
lean_dec_ref_known(v___x_1756_, 1);
v___x_1762_ = lean_box(0);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 1, v_a_1761_);
lean_ctor_set(v___x_1753_, 0, v___x_1762_);
v___x_1764_ = v___x_1753_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1762_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v_a_1761_);
v___x_1764_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
size_t v___x_1765_; size_t v___x_1766_; 
v___x_1765_ = ((size_t)1ULL);
v___x_1766_ = lean_usize_add(v_i_1748_, v___x_1765_);
v_i_1748_ = v___x_1766_;
v_b_1749_ = v___x_1764_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_init_1771_, lean_object* v_x_1772_, lean_object* v_as_1773_, lean_object* v_sz_1774_, lean_object* v_i_1775_, lean_object* v_b_1776_){
_start:
{
size_t v_sz_boxed_1777_; size_t v_i_boxed_1778_; lean_object* v_res_1779_; 
v_sz_boxed_1777_ = lean_unbox_usize(v_sz_1774_);
lean_dec(v_sz_1774_);
v_i_boxed_1778_ = lean_unbox_usize(v_i_1775_);
lean_dec(v_i_1775_);
v_res_1779_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1_spec__2(v_init_1771_, v_x_1772_, v_as_1773_, v_sz_boxed_1777_, v_i_boxed_1778_, v_b_1776_);
lean_dec_ref(v_as_1773_);
lean_dec(v_x_1772_);
lean_dec_ref(v_init_1771_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1___boxed(lean_object* v_init_1780_, lean_object* v_x_1781_, lean_object* v_n_1782_, lean_object* v_b_1783_){
_start:
{
lean_object* v_res_1784_; 
v_res_1784_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_1780_, v_x_1781_, v_n_1782_, v_b_1783_);
lean_dec_ref(v_n_1782_);
lean_dec(v_x_1781_);
lean_dec_ref(v_init_1780_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(lean_object* v_x_1785_, lean_object* v_t_1786_, lean_object* v_init_1787_){
_start:
{
lean_object* v_root_1788_; lean_object* v_tail_1789_; lean_object* v___x_1790_; 
v_root_1788_ = lean_ctor_get(v_t_1786_, 0);
v_tail_1789_ = lean_ctor_get(v_t_1786_, 1);
lean_inc_ref(v_init_1787_);
v___x_1790_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__1(v_init_1787_, v_x_1785_, v_root_1788_, v_init_1787_);
lean_dec_ref(v_init_1787_);
if (lean_ptr_tag(v___x_1790_) == 0)
{
lean_object* v_a_1791_; 
v_a_1791_ = lean_ctor_get(v___x_1790_, 0);
lean_inc(v_a_1791_);
lean_dec_ref_known(v___x_1790_, 1);
return v_a_1791_;
}
else
{
lean_object* v_a_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; size_t v_sz_1795_; size_t v___x_1796_; lean_object* v___x_1797_; lean_object* v_fst_1798_; 
v_a_1792_ = lean_ctor_get(v___x_1790_, 0);
lean_inc(v_a_1792_);
lean_dec_ref_known(v___x_1790_, 1);
v___x_1793_ = lean_box(0);
v___x_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1793_);
lean_ctor_set(v___x_1794_, 1, v_a_1792_);
v_sz_1795_ = lean_array_size(v_tail_1789_);
v___x_1796_ = ((size_t)0ULL);
v___x_1797_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0_spec__2(v_x_1785_, v_tail_1789_, v_sz_1795_, v___x_1796_, v___x_1794_);
v_fst_1798_ = lean_ctor_get(v___x_1797_, 0);
if (!lean_is_scalar(v_fst_1798_))
{
lean_object* v_val_1800_; 
lean_inc_ref(v_fst_1798_);
lean_dec_ref(v___x_1797_);
v_val_1800_ = lean_ctor_get(v_fst_1798_, 0);
lean_inc(v_val_1800_);
lean_dec_ref_known(v_fst_1798_, 1);
return v_val_1800_;
}
else
{
lean_object* v_snd_1799_; 
v_snd_1799_ = lean_ctor_get(v___x_1797_, 1);
lean_inc(v_snd_1799_);
lean_dec_ref(v___x_1797_);
return v_snd_1799_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0___boxed(lean_object* v_x_1801_, lean_object* v_t_1802_, lean_object* v_init_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(v_x_1801_, v_t_1802_, v_init_1803_);
lean_dec_ref(v_t_1802_);
lean_dec(v_x_1801_);
return v_res_1804_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1805_ = lean_unsigned_to_nat(32u);
v___x_1806_ = lean_mk_empty_array_with_capacity(v___x_1805_);
v___x_1807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1807_, 0, v___x_1806_);
return v___x_1807_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1(void){
_start:
{
size_t v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v_cs_x27_1813_; 
v___x_1808_ = ((size_t)5ULL);
v___x_1809_ = lean_unsigned_to_nat(0u);
v___x_1810_ = lean_unsigned_to_nat(32u);
v___x_1811_ = lean_mk_empty_array_with_capacity(v___x_1810_);
v___x_1812_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__0);
v_cs_x27_1813_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_cs_x27_1813_, 0, v___x_1812_);
lean_ctor_set(v_cs_x27_1813_, 1, v___x_1811_);
lean_ctor_set(v_cs_x27_1813_, 2, v___x_1809_);
lean_ctor_set(v_cs_x27_1813_, 3, v___x_1809_);
lean_ctor_set_usize(v_cs_x27_1813_, 4, v___x_1808_);
return v_cs_x27_1813_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3(void){
_start:
{
lean_object* v_todo_1816_; lean_object* v_cs_x27_1817_; lean_object* v___x_1818_; 
v_todo_1816_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__2));
v_cs_x27_1817_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__1);
v___x_1818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1818_, 0, v_cs_x27_1817_);
lean_ctor_set(v___x_1818_, 1, v_todo_1816_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(lean_object* v_x_1819_, lean_object* v_cs_1820_){
_start:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v_fst_1823_; lean_object* v_snd_1824_; lean_object* v___x_1826_; uint8_t v_isShared_1827_; uint8_t v_isSharedCheck_1831_; 
v___x_1821_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___closed__3);
v___x_1822_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0_spec__0(v_x_1819_, v_cs_1820_, v___x_1821_);
v_fst_1823_ = lean_ctor_get(v___x_1822_, 0);
v_snd_1824_ = lean_ctor_get(v___x_1822_, 1);
v_isSharedCheck_1831_ = !lean_is_exclusive(v___x_1822_);
if (v_isSharedCheck_1831_ == 0)
{
v___x_1826_ = v___x_1822_;
v_isShared_1827_ = v_isSharedCheck_1831_;
goto v_resetjp_1825_;
}
else
{
lean_inc(v_snd_1824_);
lean_inc(v_fst_1823_);
lean_dec(v___x_1822_);
v___x_1826_ = lean_box(0);
v_isShared_1827_ = v_isSharedCheck_1831_;
goto v_resetjp_1825_;
}
v_resetjp_1825_:
{
lean_object* v___x_1829_; 
if (v_isShared_1827_ == 0)
{
v___x_1829_ = v___x_1826_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_fst_1823_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v_snd_1824_);
v___x_1829_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
return v___x_1829_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0___boxed(lean_object* v_x_1832_, lean_object* v_cs_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_1832_, v_cs_1833_);
lean_dec_ref(v_cs_1833_);
lean_dec(v_x_1832_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs(lean_object* v_x_1835_, lean_object* v_cs_1836_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_1835_, v_cs_1836_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs___boxed(lean_object* v_x_1838_, lean_object* v_cs_1839_){
_start:
{
lean_object* v_res_1840_; 
v_res_1840_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs(v_x_1838_, v_cs_1839_);
lean_dec_ref(v_cs_1839_);
lean_dec(v_x_1838_);
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0(lean_object* v_a_1841_, lean_object* v_y_1842_, lean_object* v_fst_1843_, lean_object* v_s_1844_){
_start:
{
lean_object* v_structs_1845_; lean_object* v_typeIdOf_1846_; lean_object* v_exprToStructId_1847_; lean_object* v_exprToStructIdEntries_1848_; lean_object* v_forbiddenNatModules_1849_; lean_object* v_natStructs_1850_; lean_object* v_natTypeIdOf_1851_; lean_object* v_exprToNatStructId_1852_; lean_object* v___x_1853_; uint8_t v___x_1854_; 
v_structs_1845_ = lean_ctor_get(v_s_1844_, 0);
v_typeIdOf_1846_ = lean_ctor_get(v_s_1844_, 1);
v_exprToStructId_1847_ = lean_ctor_get(v_s_1844_, 2);
v_exprToStructIdEntries_1848_ = lean_ctor_get(v_s_1844_, 3);
v_forbiddenNatModules_1849_ = lean_ctor_get(v_s_1844_, 4);
v_natStructs_1850_ = lean_ctor_get(v_s_1844_, 5);
v_natTypeIdOf_1851_ = lean_ctor_get(v_s_1844_, 6);
v_exprToNatStructId_1852_ = lean_ctor_get(v_s_1844_, 7);
v___x_1853_ = lean_array_get_size(v_structs_1845_);
v___x_1854_ = lean_nat_dec_lt(v_a_1841_, v___x_1853_);
if (v___x_1854_ == 0)
{
lean_dec_ref(v_fst_1843_);
return v_s_1844_;
}
else
{
lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1916_; 
lean_inc_ref(v_exprToNatStructId_1852_);
lean_inc_ref(v_natTypeIdOf_1851_);
lean_inc_ref(v_natStructs_1850_);
lean_inc_ref(v_forbiddenNatModules_1849_);
lean_inc_ref(v_exprToStructIdEntries_1848_);
lean_inc_ref(v_exprToStructId_1847_);
lean_inc_ref(v_typeIdOf_1846_);
lean_inc_ref(v_structs_1845_);
v_isSharedCheck_1916_ = !lean_is_exclusive(v_s_1844_);
if (v_isSharedCheck_1916_ == 0)
{
lean_object* v_unused_1917_; lean_object* v_unused_1918_; lean_object* v_unused_1919_; lean_object* v_unused_1920_; lean_object* v_unused_1921_; lean_object* v_unused_1922_; lean_object* v_unused_1923_; lean_object* v_unused_1924_; 
v_unused_1917_ = lean_ctor_get(v_s_1844_, 7);
lean_dec(v_unused_1917_);
v_unused_1918_ = lean_ctor_get(v_s_1844_, 6);
lean_dec(v_unused_1918_);
v_unused_1919_ = lean_ctor_get(v_s_1844_, 5);
lean_dec(v_unused_1919_);
v_unused_1920_ = lean_ctor_get(v_s_1844_, 4);
lean_dec(v_unused_1920_);
v_unused_1921_ = lean_ctor_get(v_s_1844_, 3);
lean_dec(v_unused_1921_);
v_unused_1922_ = lean_ctor_get(v_s_1844_, 2);
lean_dec(v_unused_1922_);
v_unused_1923_ = lean_ctor_get(v_s_1844_, 1);
lean_dec(v_unused_1923_);
v_unused_1924_ = lean_ctor_get(v_s_1844_, 0);
lean_dec(v_unused_1924_);
v___x_1856_ = v_s_1844_;
v_isShared_1857_ = v_isSharedCheck_1916_;
goto v_resetjp_1855_;
}
else
{
lean_dec(v_s_1844_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1916_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v_v_1858_; lean_object* v_id_1859_; lean_object* v_ringId_x3f_1860_; lean_object* v_type_1861_; lean_object* v_u_1862_; lean_object* v_intModuleInst_1863_; lean_object* v_leInst_x3f_1864_; lean_object* v_ltInst_x3f_1865_; lean_object* v_lawfulOrderLTInst_x3f_1866_; lean_object* v_isPreorderInst_x3f_1867_; lean_object* v_orderedAddInst_x3f_1868_; lean_object* v_isLinearInst_x3f_1869_; lean_object* v_noNatDivInst_x3f_1870_; lean_object* v_ringInst_x3f_1871_; lean_object* v_commRingInst_x3f_1872_; lean_object* v_orderedRingInst_x3f_1873_; lean_object* v_fieldInst_x3f_1874_; lean_object* v_charInst_x3f_1875_; lean_object* v_zero_1876_; lean_object* v_ofNatZero_1877_; lean_object* v_one_x3f_1878_; lean_object* v_leFn_x3f_1879_; lean_object* v_ltFn_x3f_1880_; lean_object* v_addFn_1881_; lean_object* v_zsmulFn_1882_; lean_object* v_nsmulFn_1883_; lean_object* v_zsmulFn_x3f_1884_; lean_object* v_nsmulFn_x3f_1885_; lean_object* v_homomulFn_x3f_1886_; lean_object* v_subFn_1887_; lean_object* v_negFn_1888_; lean_object* v_vars_1889_; lean_object* v_varMap_1890_; lean_object* v_lowers_1891_; lean_object* v_uppers_1892_; lean_object* v_diseqs_1893_; lean_object* v_assignment_1894_; uint8_t v_caseSplits_1895_; lean_object* v_conflict_x3f_1896_; lean_object* v_diseqSplits_1897_; lean_object* v_elimEqs_1898_; lean_object* v_elimStack_1899_; lean_object* v_occurs_1900_; lean_object* v_ignored_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1915_; 
v_v_1858_ = lean_array_fget(v_structs_1845_, v_a_1841_);
v_id_1859_ = lean_ctor_get(v_v_1858_, 0);
v_ringId_x3f_1860_ = lean_ctor_get(v_v_1858_, 1);
v_type_1861_ = lean_ctor_get(v_v_1858_, 2);
v_u_1862_ = lean_ctor_get(v_v_1858_, 3);
v_intModuleInst_1863_ = lean_ctor_get(v_v_1858_, 4);
v_leInst_x3f_1864_ = lean_ctor_get(v_v_1858_, 5);
v_ltInst_x3f_1865_ = lean_ctor_get(v_v_1858_, 6);
v_lawfulOrderLTInst_x3f_1866_ = lean_ctor_get(v_v_1858_, 7);
v_isPreorderInst_x3f_1867_ = lean_ctor_get(v_v_1858_, 8);
v_orderedAddInst_x3f_1868_ = lean_ctor_get(v_v_1858_, 9);
v_isLinearInst_x3f_1869_ = lean_ctor_get(v_v_1858_, 10);
v_noNatDivInst_x3f_1870_ = lean_ctor_get(v_v_1858_, 11);
v_ringInst_x3f_1871_ = lean_ctor_get(v_v_1858_, 12);
v_commRingInst_x3f_1872_ = lean_ctor_get(v_v_1858_, 13);
v_orderedRingInst_x3f_1873_ = lean_ctor_get(v_v_1858_, 14);
v_fieldInst_x3f_1874_ = lean_ctor_get(v_v_1858_, 15);
v_charInst_x3f_1875_ = lean_ctor_get(v_v_1858_, 16);
v_zero_1876_ = lean_ctor_get(v_v_1858_, 17);
v_ofNatZero_1877_ = lean_ctor_get(v_v_1858_, 18);
v_one_x3f_1878_ = lean_ctor_get(v_v_1858_, 19);
v_leFn_x3f_1879_ = lean_ctor_get(v_v_1858_, 20);
v_ltFn_x3f_1880_ = lean_ctor_get(v_v_1858_, 21);
v_addFn_1881_ = lean_ctor_get(v_v_1858_, 22);
v_zsmulFn_1882_ = lean_ctor_get(v_v_1858_, 23);
v_nsmulFn_1883_ = lean_ctor_get(v_v_1858_, 24);
v_zsmulFn_x3f_1884_ = lean_ctor_get(v_v_1858_, 25);
v_nsmulFn_x3f_1885_ = lean_ctor_get(v_v_1858_, 26);
v_homomulFn_x3f_1886_ = lean_ctor_get(v_v_1858_, 27);
v_subFn_1887_ = lean_ctor_get(v_v_1858_, 28);
v_negFn_1888_ = lean_ctor_get(v_v_1858_, 29);
v_vars_1889_ = lean_ctor_get(v_v_1858_, 30);
v_varMap_1890_ = lean_ctor_get(v_v_1858_, 31);
v_lowers_1891_ = lean_ctor_get(v_v_1858_, 32);
v_uppers_1892_ = lean_ctor_get(v_v_1858_, 33);
v_diseqs_1893_ = lean_ctor_get(v_v_1858_, 34);
v_assignment_1894_ = lean_ctor_get(v_v_1858_, 35);
v_caseSplits_1895_ = lean_ctor_get_uint8(v_v_1858_, sizeof(void*)*42);
v_conflict_x3f_1896_ = lean_ctor_get(v_v_1858_, 36);
v_diseqSplits_1897_ = lean_ctor_get(v_v_1858_, 37);
v_elimEqs_1898_ = lean_ctor_get(v_v_1858_, 38);
v_elimStack_1899_ = lean_ctor_get(v_v_1858_, 39);
v_occurs_1900_ = lean_ctor_get(v_v_1858_, 40);
v_ignored_1901_ = lean_ctor_get(v_v_1858_, 41);
v_isSharedCheck_1915_ = !lean_is_exclusive(v_v_1858_);
if (v_isSharedCheck_1915_ == 0)
{
v___x_1903_ = v_v_1858_;
v_isShared_1904_ = v_isSharedCheck_1915_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_ignored_1901_);
lean_inc(v_occurs_1900_);
lean_inc(v_elimStack_1899_);
lean_inc(v_elimEqs_1898_);
lean_inc(v_diseqSplits_1897_);
lean_inc(v_conflict_x3f_1896_);
lean_inc(v_assignment_1894_);
lean_inc(v_diseqs_1893_);
lean_inc(v_uppers_1892_);
lean_inc(v_lowers_1891_);
lean_inc(v_varMap_1890_);
lean_inc(v_vars_1889_);
lean_inc(v_negFn_1888_);
lean_inc(v_subFn_1887_);
lean_inc(v_homomulFn_x3f_1886_);
lean_inc(v_nsmulFn_x3f_1885_);
lean_inc(v_zsmulFn_x3f_1884_);
lean_inc(v_nsmulFn_1883_);
lean_inc(v_zsmulFn_1882_);
lean_inc(v_addFn_1881_);
lean_inc(v_ltFn_x3f_1880_);
lean_inc(v_leFn_x3f_1879_);
lean_inc(v_one_x3f_1878_);
lean_inc(v_ofNatZero_1877_);
lean_inc(v_zero_1876_);
lean_inc(v_charInst_x3f_1875_);
lean_inc(v_fieldInst_x3f_1874_);
lean_inc(v_orderedRingInst_x3f_1873_);
lean_inc(v_commRingInst_x3f_1872_);
lean_inc(v_ringInst_x3f_1871_);
lean_inc(v_noNatDivInst_x3f_1870_);
lean_inc(v_isLinearInst_x3f_1869_);
lean_inc(v_orderedAddInst_x3f_1868_);
lean_inc(v_isPreorderInst_x3f_1867_);
lean_inc(v_lawfulOrderLTInst_x3f_1866_);
lean_inc(v_ltInst_x3f_1865_);
lean_inc(v_leInst_x3f_1864_);
lean_inc(v_intModuleInst_1863_);
lean_inc(v_u_1862_);
lean_inc(v_type_1861_);
lean_inc(v_ringId_x3f_1860_);
lean_inc(v_id_1859_);
lean_dec(v_v_1858_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1915_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; lean_object* v_xs_x27_1906_; lean_object* v___x_1907_; lean_object* v___x_1909_; 
v___x_1905_ = lean_box(0);
v_xs_x27_1906_ = lean_array_fset(v_structs_1845_, v_a_1841_, v___x_1905_);
v___x_1907_ = l_Lean_PersistentArray_set___redArg(v_lowers_1891_, v_y_1842_, v_fst_1843_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 32, v___x_1907_);
v___x_1909_ = v___x_1903_;
goto v_reusejp_1908_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v_id_1859_);
lean_ctor_set(v_reuseFailAlloc_1914_, 1, v_ringId_x3f_1860_);
lean_ctor_set(v_reuseFailAlloc_1914_, 2, v_type_1861_);
lean_ctor_set(v_reuseFailAlloc_1914_, 3, v_u_1862_);
lean_ctor_set(v_reuseFailAlloc_1914_, 4, v_intModuleInst_1863_);
lean_ctor_set(v_reuseFailAlloc_1914_, 5, v_leInst_x3f_1864_);
lean_ctor_set(v_reuseFailAlloc_1914_, 6, v_ltInst_x3f_1865_);
lean_ctor_set(v_reuseFailAlloc_1914_, 7, v_lawfulOrderLTInst_x3f_1866_);
lean_ctor_set(v_reuseFailAlloc_1914_, 8, v_isPreorderInst_x3f_1867_);
lean_ctor_set(v_reuseFailAlloc_1914_, 9, v_orderedAddInst_x3f_1868_);
lean_ctor_set(v_reuseFailAlloc_1914_, 10, v_isLinearInst_x3f_1869_);
lean_ctor_set(v_reuseFailAlloc_1914_, 11, v_noNatDivInst_x3f_1870_);
lean_ctor_set(v_reuseFailAlloc_1914_, 12, v_ringInst_x3f_1871_);
lean_ctor_set(v_reuseFailAlloc_1914_, 13, v_commRingInst_x3f_1872_);
lean_ctor_set(v_reuseFailAlloc_1914_, 14, v_orderedRingInst_x3f_1873_);
lean_ctor_set(v_reuseFailAlloc_1914_, 15, v_fieldInst_x3f_1874_);
lean_ctor_set(v_reuseFailAlloc_1914_, 16, v_charInst_x3f_1875_);
lean_ctor_set(v_reuseFailAlloc_1914_, 17, v_zero_1876_);
lean_ctor_set(v_reuseFailAlloc_1914_, 18, v_ofNatZero_1877_);
lean_ctor_set(v_reuseFailAlloc_1914_, 19, v_one_x3f_1878_);
lean_ctor_set(v_reuseFailAlloc_1914_, 20, v_leFn_x3f_1879_);
lean_ctor_set(v_reuseFailAlloc_1914_, 21, v_ltFn_x3f_1880_);
lean_ctor_set(v_reuseFailAlloc_1914_, 22, v_addFn_1881_);
lean_ctor_set(v_reuseFailAlloc_1914_, 23, v_zsmulFn_1882_);
lean_ctor_set(v_reuseFailAlloc_1914_, 24, v_nsmulFn_1883_);
lean_ctor_set(v_reuseFailAlloc_1914_, 25, v_zsmulFn_x3f_1884_);
lean_ctor_set(v_reuseFailAlloc_1914_, 26, v_nsmulFn_x3f_1885_);
lean_ctor_set(v_reuseFailAlloc_1914_, 27, v_homomulFn_x3f_1886_);
lean_ctor_set(v_reuseFailAlloc_1914_, 28, v_subFn_1887_);
lean_ctor_set(v_reuseFailAlloc_1914_, 29, v_negFn_1888_);
lean_ctor_set(v_reuseFailAlloc_1914_, 30, v_vars_1889_);
lean_ctor_set(v_reuseFailAlloc_1914_, 31, v_varMap_1890_);
lean_ctor_set(v_reuseFailAlloc_1914_, 32, v___x_1907_);
lean_ctor_set(v_reuseFailAlloc_1914_, 33, v_uppers_1892_);
lean_ctor_set(v_reuseFailAlloc_1914_, 34, v_diseqs_1893_);
lean_ctor_set(v_reuseFailAlloc_1914_, 35, v_assignment_1894_);
lean_ctor_set(v_reuseFailAlloc_1914_, 36, v_conflict_x3f_1896_);
lean_ctor_set(v_reuseFailAlloc_1914_, 37, v_diseqSplits_1897_);
lean_ctor_set(v_reuseFailAlloc_1914_, 38, v_elimEqs_1898_);
lean_ctor_set(v_reuseFailAlloc_1914_, 39, v_elimStack_1899_);
lean_ctor_set(v_reuseFailAlloc_1914_, 40, v_occurs_1900_);
lean_ctor_set(v_reuseFailAlloc_1914_, 41, v_ignored_1901_);
lean_ctor_set_uint8(v_reuseFailAlloc_1914_, sizeof(void*)*42, v_caseSplits_1895_);
v___x_1909_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1908_;
}
v_reusejp_1908_:
{
lean_object* v___x_1910_; lean_object* v___x_1912_; 
v___x_1910_ = lean_array_fset(v_xs_x27_1906_, v_a_1841_, v___x_1909_);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 0, v___x_1910_);
v___x_1912_ = v___x_1856_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v___x_1910_);
lean_ctor_set(v_reuseFailAlloc_1913_, 1, v_typeIdOf_1846_);
lean_ctor_set(v_reuseFailAlloc_1913_, 2, v_exprToStructId_1847_);
lean_ctor_set(v_reuseFailAlloc_1913_, 3, v_exprToStructIdEntries_1848_);
lean_ctor_set(v_reuseFailAlloc_1913_, 4, v_forbiddenNatModules_1849_);
lean_ctor_set(v_reuseFailAlloc_1913_, 5, v_natStructs_1850_);
lean_ctor_set(v_reuseFailAlloc_1913_, 6, v_natTypeIdOf_1851_);
lean_ctor_set(v_reuseFailAlloc_1913_, 7, v_exprToNatStructId_1852_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0___boxed(lean_object* v_a_1925_, lean_object* v_y_1926_, lean_object* v_fst_1927_, lean_object* v_s_1928_){
_start:
{
lean_object* v_res_1929_; 
v_res_1929_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0(v_a_1925_, v_y_1926_, v_fst_1927_, v_s_1928_);
lean_dec(v_y_1926_);
lean_dec(v_a_1925_);
return v_res_1929_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0(void){
_start:
{
lean_object* v___x_1930_; 
v___x_1930_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_1930_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(lean_object* v_a_1931_, lean_object* v_x_1932_, lean_object* v_c_1933_, lean_object* v_y_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_){
_start:
{
lean_object* v___x_1947_; lean_object* v___y_1948_; uint8_t v___y_1949_; 
v___x_1947_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_);
v___y_1948_ = _res.v0;
v___y_1949_ = _res.v1;
}
if (v___y_1949_ == 0)
{
uint8_t v___x_1950_; 
v___x_1950_ = lean_unbox(v___y_1948_);
lean_dec(v___y_1948_);
if (v___x_1950_ == 0)
{
lean_object* v___y_1951_; uint8_t v___y_1952_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
if (v___y_1952_ == 0)
{
lean_object* v___y_1954_; lean_object* v_lowers_1964_; lean_object* v_size_1965_; uint8_t v___x_1966_; 
v_lowers_1964_ = lean_ctor_get(v___y_1951_, 32);
lean_inc_ref(v_lowers_1964_);
lean_dec(v___y_1951_);
v_size_1965_ = lean_ctor_get(v_lowers_1964_, 2);
v___x_1966_ = lean_nat_dec_lt(v_y_1934_, v_size_1965_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; 
lean_dec_ref(v_lowers_1964_);
v___x_1967_ = l_outOfBounds___redArg(v___x_1947_);
v___y_1954_ = v___x_1967_;
goto v___jp_1953_;
}
else
{
lean_object* v___x_1968_; 
v___x_1968_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1947_, v_lowers_1964_, v_y_1934_);
lean_dec_ref(v_lowers_1964_);
v___y_1954_ = v___x_1968_;
goto v___jp_1953_;
}
v___jp_1953_:
{
lean_object* v___x_1955_; lean_object* v_fst_1956_; lean_object* v_snd_1957_; lean_object* v___f_1958_; lean_object* v___x_1959_; lean_object* v___y_1960_; uint8_t v___y_1961_; 
v___x_1955_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_1932_, v___y_1954_);
lean_dec_ref(v___y_1954_);
v_fst_1956_ = lean_ctor_get(v___x_1955_, 0);
lean_inc(v_fst_1956_);
v_snd_1957_ = lean_ctor_get(v___x_1955_, 1);
lean_inc(v_snd_1957_);
lean_dec_ref(v___x_1955_);
lean_inc(v_a_1935_);
v___f_1958_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1958_, 0, v_a_1935_);
lean_closure_set(v___f_1958_, 1, v_y_1934_);
lean_closure_set(v___f_1958_, 2, v_fst_1956_);
v___x_1959_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1959_, v___f_1958_, v_a_1936_);
v___y_1960_ = _res.v0;
v___y_1961_ = _res.v1;
}
if (v___y_1961_ == 0)
{
lean_object* v___y_1962_; uint8_t v___y_1963_; 
lean_dec(v___y_1960_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_1931_, v_x_1932_, v_c_1933_, v_snd_1957_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_);
v___y_1962_ = _res.v0;
v___y_1963_ = _res.v1;
}
lean_dec(v_snd_1957_);
struct lean_results_1 _res = {v___y_1962_, v___y_1963_};
return _res;
}
else
{
lean_dec(v_snd_1957_);
lean_dec_ref(v_c_1933_);
lean_dec(v_x_1932_);
lean_dec(v_a_1931_);
struct lean_results_1 _res = {v___y_1960_, v___y_1961_};
return _res;
}
}
}
else
{
uint8_t v_tag_1969_; 
lean_dec(v_y_1934_);
lean_dec_ref(v_c_1933_);
lean_dec(v_x_1932_);
lean_dec(v_a_1931_);
v_tag_1969_ = 1;
struct lean_results_1 _res = {v___y_1951_, v_tag_1969_};
return _res;
}
}
else
{
lean_object* v___x_1970_; uint8_t v_tag_1971_; 
lean_dec(v_y_1934_);
lean_dec_ref(v_c_1933_);
lean_dec(v_x_1932_);
lean_dec(v_a_1931_);
v___x_1970_ = lean_box(0);
v_tag_1971_ = 0;
struct lean_results_1 _res = {v___x_1970_, v_tag_1971_};
return _res;
}
}
else
{
uint8_t v_tag_1972_; 
lean_dec(v_y_1934_);
lean_dec_ref(v_c_1933_);
lean_dec(v_x_1932_);
lean_dec(v_a_1931_);
v_tag_1972_ = 1;
struct lean_results_1 _res = {v___y_1948_, v_tag_1972_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___boxed(lean_object* v_a_1973_, lean_object* v_x_1974_, lean_object* v_c_1975_, lean_object* v_y_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(v_a_1973_, v_x_1974_, v_c_1975_, v_y_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_, v_a_1985_, v_a_1986_, v_a_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
lean_dec(v_a_1987_);
lean_dec_ref(v_a_1986_);
lean_dec(v_a_1985_);
lean_dec_ref(v_a_1984_);
lean_dec(v_a_1983_);
lean_dec_ref(v_a_1982_);
lean_dec(v_a_1981_);
lean_dec_ref(v_a_1980_);
lean_dec(v_a_1979_);
lean_dec(v_a_1978_);
lean_dec(v_a_1977_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(lean_object* v_a_1990_, lean_object* v_y_1991_, lean_object* v_fst_1992_, lean_object* v_s_1993_){
_start:
{
lean_object* v_structs_1994_; lean_object* v_typeIdOf_1995_; lean_object* v_exprToStructId_1996_; lean_object* v_exprToStructIdEntries_1997_; lean_object* v_forbiddenNatModules_1998_; lean_object* v_natStructs_1999_; lean_object* v_natTypeIdOf_2000_; lean_object* v_exprToNatStructId_2001_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v_structs_1994_ = lean_ctor_get(v_s_1993_, 0);
v_typeIdOf_1995_ = lean_ctor_get(v_s_1993_, 1);
v_exprToStructId_1996_ = lean_ctor_get(v_s_1993_, 2);
v_exprToStructIdEntries_1997_ = lean_ctor_get(v_s_1993_, 3);
v_forbiddenNatModules_1998_ = lean_ctor_get(v_s_1993_, 4);
v_natStructs_1999_ = lean_ctor_get(v_s_1993_, 5);
v_natTypeIdOf_2000_ = lean_ctor_get(v_s_1993_, 6);
v_exprToNatStructId_2001_ = lean_ctor_get(v_s_1993_, 7);
v___x_2002_ = lean_array_get_size(v_structs_1994_);
v___x_2003_ = lean_nat_dec_lt(v_a_1990_, v___x_2002_);
if (v___x_2003_ == 0)
{
lean_dec_ref(v_fst_1992_);
return v_s_1993_;
}
else
{
lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2065_; 
lean_inc_ref(v_exprToNatStructId_2001_);
lean_inc_ref(v_natTypeIdOf_2000_);
lean_inc_ref(v_natStructs_1999_);
lean_inc_ref(v_forbiddenNatModules_1998_);
lean_inc_ref(v_exprToStructIdEntries_1997_);
lean_inc_ref(v_exprToStructId_1996_);
lean_inc_ref(v_typeIdOf_1995_);
lean_inc_ref(v_structs_1994_);
v_isSharedCheck_2065_ = !lean_is_exclusive(v_s_1993_);
if (v_isSharedCheck_2065_ == 0)
{
lean_object* v_unused_2066_; lean_object* v_unused_2067_; lean_object* v_unused_2068_; lean_object* v_unused_2069_; lean_object* v_unused_2070_; lean_object* v_unused_2071_; lean_object* v_unused_2072_; lean_object* v_unused_2073_; 
v_unused_2066_ = lean_ctor_get(v_s_1993_, 7);
lean_dec(v_unused_2066_);
v_unused_2067_ = lean_ctor_get(v_s_1993_, 6);
lean_dec(v_unused_2067_);
v_unused_2068_ = lean_ctor_get(v_s_1993_, 5);
lean_dec(v_unused_2068_);
v_unused_2069_ = lean_ctor_get(v_s_1993_, 4);
lean_dec(v_unused_2069_);
v_unused_2070_ = lean_ctor_get(v_s_1993_, 3);
lean_dec(v_unused_2070_);
v_unused_2071_ = lean_ctor_get(v_s_1993_, 2);
lean_dec(v_unused_2071_);
v_unused_2072_ = lean_ctor_get(v_s_1993_, 1);
lean_dec(v_unused_2072_);
v_unused_2073_ = lean_ctor_get(v_s_1993_, 0);
lean_dec(v_unused_2073_);
v___x_2005_ = v_s_1993_;
v_isShared_2006_ = v_isSharedCheck_2065_;
goto v_resetjp_2004_;
}
else
{
lean_dec(v_s_1993_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2065_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v_v_2007_; lean_object* v_id_2008_; lean_object* v_ringId_x3f_2009_; lean_object* v_type_2010_; lean_object* v_u_2011_; lean_object* v_intModuleInst_2012_; lean_object* v_leInst_x3f_2013_; lean_object* v_ltInst_x3f_2014_; lean_object* v_lawfulOrderLTInst_x3f_2015_; lean_object* v_isPreorderInst_x3f_2016_; lean_object* v_orderedAddInst_x3f_2017_; lean_object* v_isLinearInst_x3f_2018_; lean_object* v_noNatDivInst_x3f_2019_; lean_object* v_ringInst_x3f_2020_; lean_object* v_commRingInst_x3f_2021_; lean_object* v_orderedRingInst_x3f_2022_; lean_object* v_fieldInst_x3f_2023_; lean_object* v_charInst_x3f_2024_; lean_object* v_zero_2025_; lean_object* v_ofNatZero_2026_; lean_object* v_one_x3f_2027_; lean_object* v_leFn_x3f_2028_; lean_object* v_ltFn_x3f_2029_; lean_object* v_addFn_2030_; lean_object* v_zsmulFn_2031_; lean_object* v_nsmulFn_2032_; lean_object* v_zsmulFn_x3f_2033_; lean_object* v_nsmulFn_x3f_2034_; lean_object* v_homomulFn_x3f_2035_; lean_object* v_subFn_2036_; lean_object* v_negFn_2037_; lean_object* v_vars_2038_; lean_object* v_varMap_2039_; lean_object* v_lowers_2040_; lean_object* v_uppers_2041_; lean_object* v_diseqs_2042_; lean_object* v_assignment_2043_; uint8_t v_caseSplits_2044_; lean_object* v_conflict_x3f_2045_; lean_object* v_diseqSplits_2046_; lean_object* v_elimEqs_2047_; lean_object* v_elimStack_2048_; lean_object* v_occurs_2049_; lean_object* v_ignored_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2064_; 
v_v_2007_ = lean_array_fget(v_structs_1994_, v_a_1990_);
v_id_2008_ = lean_ctor_get(v_v_2007_, 0);
v_ringId_x3f_2009_ = lean_ctor_get(v_v_2007_, 1);
v_type_2010_ = lean_ctor_get(v_v_2007_, 2);
v_u_2011_ = lean_ctor_get(v_v_2007_, 3);
v_intModuleInst_2012_ = lean_ctor_get(v_v_2007_, 4);
v_leInst_x3f_2013_ = lean_ctor_get(v_v_2007_, 5);
v_ltInst_x3f_2014_ = lean_ctor_get(v_v_2007_, 6);
v_lawfulOrderLTInst_x3f_2015_ = lean_ctor_get(v_v_2007_, 7);
v_isPreorderInst_x3f_2016_ = lean_ctor_get(v_v_2007_, 8);
v_orderedAddInst_x3f_2017_ = lean_ctor_get(v_v_2007_, 9);
v_isLinearInst_x3f_2018_ = lean_ctor_get(v_v_2007_, 10);
v_noNatDivInst_x3f_2019_ = lean_ctor_get(v_v_2007_, 11);
v_ringInst_x3f_2020_ = lean_ctor_get(v_v_2007_, 12);
v_commRingInst_x3f_2021_ = lean_ctor_get(v_v_2007_, 13);
v_orderedRingInst_x3f_2022_ = lean_ctor_get(v_v_2007_, 14);
v_fieldInst_x3f_2023_ = lean_ctor_get(v_v_2007_, 15);
v_charInst_x3f_2024_ = lean_ctor_get(v_v_2007_, 16);
v_zero_2025_ = lean_ctor_get(v_v_2007_, 17);
v_ofNatZero_2026_ = lean_ctor_get(v_v_2007_, 18);
v_one_x3f_2027_ = lean_ctor_get(v_v_2007_, 19);
v_leFn_x3f_2028_ = lean_ctor_get(v_v_2007_, 20);
v_ltFn_x3f_2029_ = lean_ctor_get(v_v_2007_, 21);
v_addFn_2030_ = lean_ctor_get(v_v_2007_, 22);
v_zsmulFn_2031_ = lean_ctor_get(v_v_2007_, 23);
v_nsmulFn_2032_ = lean_ctor_get(v_v_2007_, 24);
v_zsmulFn_x3f_2033_ = lean_ctor_get(v_v_2007_, 25);
v_nsmulFn_x3f_2034_ = lean_ctor_get(v_v_2007_, 26);
v_homomulFn_x3f_2035_ = lean_ctor_get(v_v_2007_, 27);
v_subFn_2036_ = lean_ctor_get(v_v_2007_, 28);
v_negFn_2037_ = lean_ctor_get(v_v_2007_, 29);
v_vars_2038_ = lean_ctor_get(v_v_2007_, 30);
v_varMap_2039_ = lean_ctor_get(v_v_2007_, 31);
v_lowers_2040_ = lean_ctor_get(v_v_2007_, 32);
v_uppers_2041_ = lean_ctor_get(v_v_2007_, 33);
v_diseqs_2042_ = lean_ctor_get(v_v_2007_, 34);
v_assignment_2043_ = lean_ctor_get(v_v_2007_, 35);
v_caseSplits_2044_ = lean_ctor_get_uint8(v_v_2007_, sizeof(void*)*42);
v_conflict_x3f_2045_ = lean_ctor_get(v_v_2007_, 36);
v_diseqSplits_2046_ = lean_ctor_get(v_v_2007_, 37);
v_elimEqs_2047_ = lean_ctor_get(v_v_2007_, 38);
v_elimStack_2048_ = lean_ctor_get(v_v_2007_, 39);
v_occurs_2049_ = lean_ctor_get(v_v_2007_, 40);
v_ignored_2050_ = lean_ctor_get(v_v_2007_, 41);
v_isSharedCheck_2064_ = !lean_is_exclusive(v_v_2007_);
if (v_isSharedCheck_2064_ == 0)
{
v___x_2052_ = v_v_2007_;
v_isShared_2053_ = v_isSharedCheck_2064_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_ignored_2050_);
lean_inc(v_occurs_2049_);
lean_inc(v_elimStack_2048_);
lean_inc(v_elimEqs_2047_);
lean_inc(v_diseqSplits_2046_);
lean_inc(v_conflict_x3f_2045_);
lean_inc(v_assignment_2043_);
lean_inc(v_diseqs_2042_);
lean_inc(v_uppers_2041_);
lean_inc(v_lowers_2040_);
lean_inc(v_varMap_2039_);
lean_inc(v_vars_2038_);
lean_inc(v_negFn_2037_);
lean_inc(v_subFn_2036_);
lean_inc(v_homomulFn_x3f_2035_);
lean_inc(v_nsmulFn_x3f_2034_);
lean_inc(v_zsmulFn_x3f_2033_);
lean_inc(v_nsmulFn_2032_);
lean_inc(v_zsmulFn_2031_);
lean_inc(v_addFn_2030_);
lean_inc(v_ltFn_x3f_2029_);
lean_inc(v_leFn_x3f_2028_);
lean_inc(v_one_x3f_2027_);
lean_inc(v_ofNatZero_2026_);
lean_inc(v_zero_2025_);
lean_inc(v_charInst_x3f_2024_);
lean_inc(v_fieldInst_x3f_2023_);
lean_inc(v_orderedRingInst_x3f_2022_);
lean_inc(v_commRingInst_x3f_2021_);
lean_inc(v_ringInst_x3f_2020_);
lean_inc(v_noNatDivInst_x3f_2019_);
lean_inc(v_isLinearInst_x3f_2018_);
lean_inc(v_orderedAddInst_x3f_2017_);
lean_inc(v_isPreorderInst_x3f_2016_);
lean_inc(v_lawfulOrderLTInst_x3f_2015_);
lean_inc(v_ltInst_x3f_2014_);
lean_inc(v_leInst_x3f_2013_);
lean_inc(v_intModuleInst_2012_);
lean_inc(v_u_2011_);
lean_inc(v_type_2010_);
lean_inc(v_ringId_x3f_2009_);
lean_inc(v_id_2008_);
lean_dec(v_v_2007_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2064_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2054_; lean_object* v_xs_x27_2055_; lean_object* v___x_2056_; lean_object* v___x_2058_; 
v___x_2054_ = lean_box(0);
v_xs_x27_2055_ = lean_array_fset(v_structs_1994_, v_a_1990_, v___x_2054_);
v___x_2056_ = l_Lean_PersistentArray_set___redArg(v_uppers_2041_, v_y_1991_, v_fst_1992_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 33, v___x_2056_);
v___x_2058_ = v___x_2052_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_id_2008_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v_ringId_x3f_2009_);
lean_ctor_set(v_reuseFailAlloc_2063_, 2, v_type_2010_);
lean_ctor_set(v_reuseFailAlloc_2063_, 3, v_u_2011_);
lean_ctor_set(v_reuseFailAlloc_2063_, 4, v_intModuleInst_2012_);
lean_ctor_set(v_reuseFailAlloc_2063_, 5, v_leInst_x3f_2013_);
lean_ctor_set(v_reuseFailAlloc_2063_, 6, v_ltInst_x3f_2014_);
lean_ctor_set(v_reuseFailAlloc_2063_, 7, v_lawfulOrderLTInst_x3f_2015_);
lean_ctor_set(v_reuseFailAlloc_2063_, 8, v_isPreorderInst_x3f_2016_);
lean_ctor_set(v_reuseFailAlloc_2063_, 9, v_orderedAddInst_x3f_2017_);
lean_ctor_set(v_reuseFailAlloc_2063_, 10, v_isLinearInst_x3f_2018_);
lean_ctor_set(v_reuseFailAlloc_2063_, 11, v_noNatDivInst_x3f_2019_);
lean_ctor_set(v_reuseFailAlloc_2063_, 12, v_ringInst_x3f_2020_);
lean_ctor_set(v_reuseFailAlloc_2063_, 13, v_commRingInst_x3f_2021_);
lean_ctor_set(v_reuseFailAlloc_2063_, 14, v_orderedRingInst_x3f_2022_);
lean_ctor_set(v_reuseFailAlloc_2063_, 15, v_fieldInst_x3f_2023_);
lean_ctor_set(v_reuseFailAlloc_2063_, 16, v_charInst_x3f_2024_);
lean_ctor_set(v_reuseFailAlloc_2063_, 17, v_zero_2025_);
lean_ctor_set(v_reuseFailAlloc_2063_, 18, v_ofNatZero_2026_);
lean_ctor_set(v_reuseFailAlloc_2063_, 19, v_one_x3f_2027_);
lean_ctor_set(v_reuseFailAlloc_2063_, 20, v_leFn_x3f_2028_);
lean_ctor_set(v_reuseFailAlloc_2063_, 21, v_ltFn_x3f_2029_);
lean_ctor_set(v_reuseFailAlloc_2063_, 22, v_addFn_2030_);
lean_ctor_set(v_reuseFailAlloc_2063_, 23, v_zsmulFn_2031_);
lean_ctor_set(v_reuseFailAlloc_2063_, 24, v_nsmulFn_2032_);
lean_ctor_set(v_reuseFailAlloc_2063_, 25, v_zsmulFn_x3f_2033_);
lean_ctor_set(v_reuseFailAlloc_2063_, 26, v_nsmulFn_x3f_2034_);
lean_ctor_set(v_reuseFailAlloc_2063_, 27, v_homomulFn_x3f_2035_);
lean_ctor_set(v_reuseFailAlloc_2063_, 28, v_subFn_2036_);
lean_ctor_set(v_reuseFailAlloc_2063_, 29, v_negFn_2037_);
lean_ctor_set(v_reuseFailAlloc_2063_, 30, v_vars_2038_);
lean_ctor_set(v_reuseFailAlloc_2063_, 31, v_varMap_2039_);
lean_ctor_set(v_reuseFailAlloc_2063_, 32, v_lowers_2040_);
lean_ctor_set(v_reuseFailAlloc_2063_, 33, v___x_2056_);
lean_ctor_set(v_reuseFailAlloc_2063_, 34, v_diseqs_2042_);
lean_ctor_set(v_reuseFailAlloc_2063_, 35, v_assignment_2043_);
lean_ctor_set(v_reuseFailAlloc_2063_, 36, v_conflict_x3f_2045_);
lean_ctor_set(v_reuseFailAlloc_2063_, 37, v_diseqSplits_2046_);
lean_ctor_set(v_reuseFailAlloc_2063_, 38, v_elimEqs_2047_);
lean_ctor_set(v_reuseFailAlloc_2063_, 39, v_elimStack_2048_);
lean_ctor_set(v_reuseFailAlloc_2063_, 40, v_occurs_2049_);
lean_ctor_set(v_reuseFailAlloc_2063_, 41, v_ignored_2050_);
lean_ctor_set_uint8(v_reuseFailAlloc_2063_, sizeof(void*)*42, v_caseSplits_2044_);
v___x_2058_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
lean_object* v___x_2059_; lean_object* v___x_2061_; 
v___x_2059_ = lean_array_fset(v_xs_x27_2055_, v_a_1990_, v___x_2058_);
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 0, v___x_2059_);
v___x_2061_ = v___x_2005_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v___x_2059_);
lean_ctor_set(v_reuseFailAlloc_2062_, 1, v_typeIdOf_1995_);
lean_ctor_set(v_reuseFailAlloc_2062_, 2, v_exprToStructId_1996_);
lean_ctor_set(v_reuseFailAlloc_2062_, 3, v_exprToStructIdEntries_1997_);
lean_ctor_set(v_reuseFailAlloc_2062_, 4, v_forbiddenNatModules_1998_);
lean_ctor_set(v_reuseFailAlloc_2062_, 5, v_natStructs_1999_);
lean_ctor_set(v_reuseFailAlloc_2062_, 6, v_natTypeIdOf_2000_);
lean_ctor_set(v_reuseFailAlloc_2062_, 7, v_exprToNatStructId_2001_);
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
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed(lean_object* v_a_2074_, lean_object* v_y_2075_, lean_object* v_fst_2076_, lean_object* v_s_2077_){
_start:
{
lean_object* v_res_2078_; 
v_res_2078_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0(v_a_2074_, v_y_2075_, v_fst_2076_, v_s_2077_);
lean_dec(v_y_2075_);
lean_dec(v_a_2074_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(lean_object* v_a_2079_, lean_object* v_x_2080_, lean_object* v_c_2081_, lean_object* v_y_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_){
_start:
{
lean_object* v___x_2095_; lean_object* v___y_2096_; uint8_t v___y_2097_; 
v___x_2095_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
v___y_2096_ = _res.v0;
v___y_2097_ = _res.v1;
}
if (v___y_2097_ == 0)
{
uint8_t v___x_2098_; 
v___x_2098_ = lean_unbox(v___y_2096_);
lean_dec(v___y_2096_);
if (v___x_2098_ == 0)
{
lean_object* v___y_2099_; uint8_t v___y_2100_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
v___y_2099_ = _res.v0;
v___y_2100_ = _res.v1;
}
if (v___y_2100_ == 0)
{
lean_object* v___y_2102_; lean_object* v_uppers_2112_; lean_object* v_size_2113_; uint8_t v___x_2114_; 
v_uppers_2112_ = lean_ctor_get(v___y_2099_, 33);
lean_inc_ref(v_uppers_2112_);
lean_dec(v___y_2099_);
v_size_2113_ = lean_ctor_get(v_uppers_2112_, 2);
v___x_2114_ = lean_nat_dec_lt(v_y_2082_, v_size_2113_);
if (v___x_2114_ == 0)
{
lean_object* v___x_2115_; 
lean_dec_ref(v_uppers_2112_);
v___x_2115_ = l_outOfBounds___redArg(v___x_2095_);
v___y_2102_ = v___x_2115_;
goto v___jp_2101_;
}
else
{
lean_object* v___x_2116_; 
v___x_2116_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2095_, v_uppers_2112_, v_y_2082_);
lean_dec_ref(v_uppers_2112_);
v___y_2102_ = v___x_2116_;
goto v___jp_2101_;
}
v___jp_2101_:
{
lean_object* v___x_2103_; lean_object* v_fst_2104_; lean_object* v_snd_2105_; lean_object* v___f_2106_; lean_object* v___x_2107_; lean_object* v___y_2108_; uint8_t v___y_2109_; 
v___x_2103_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitIneqCnstrs_spec__0(v_x_2080_, v___y_2102_);
lean_dec_ref(v___y_2102_);
v_fst_2104_ = lean_ctor_get(v___x_2103_, 0);
lean_inc(v_fst_2104_);
v_snd_2105_ = lean_ctor_get(v___x_2103_, 1);
lean_inc(v_snd_2105_);
lean_dec_ref(v___x_2103_);
lean_inc(v_a_2083_);
v___f_2106_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2106_, 0, v_a_2083_);
lean_closure_set(v___f_2106_, 1, v_y_2082_);
lean_closure_set(v___f_2106_, 2, v_fst_2104_);
v___x_2107_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2107_, v___f_2106_, v_a_2084_);
v___y_2108_ = _res.v0;
v___y_2109_ = _res.v1;
}
if (v___y_2109_ == 0)
{
lean_object* v___y_2110_; uint8_t v___y_2111_; 
lean_dec(v___y_2108_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs(v_a_2079_, v_x_2080_, v_c_2081_, v_snd_2105_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
v___y_2110_ = _res.v0;
v___y_2111_ = _res.v1;
}
lean_dec(v_snd_2105_);
struct lean_results_1 _res = {v___y_2110_, v___y_2111_};
return _res;
}
else
{
lean_dec(v_snd_2105_);
lean_dec_ref(v_c_2081_);
lean_dec(v_x_2080_);
lean_dec(v_a_2079_);
struct lean_results_1 _res = {v___y_2108_, v___y_2109_};
return _res;
}
}
}
else
{
uint8_t v_tag_2117_; 
lean_dec(v_y_2082_);
lean_dec_ref(v_c_2081_);
lean_dec(v_x_2080_);
lean_dec(v_a_2079_);
v_tag_2117_ = 1;
struct lean_results_1 _res = {v___y_2099_, v_tag_2117_};
return _res;
}
}
else
{
lean_object* v___x_2118_; uint8_t v_tag_2119_; 
lean_dec(v_y_2082_);
lean_dec_ref(v_c_2081_);
lean_dec(v_x_2080_);
lean_dec(v_a_2079_);
v___x_2118_ = lean_box(0);
v_tag_2119_ = 0;
struct lean_results_1 _res = {v___x_2118_, v_tag_2119_};
return _res;
}
}
else
{
uint8_t v_tag_2120_; 
lean_dec(v_y_2082_);
lean_dec_ref(v_c_2081_);
lean_dec(v_x_2080_);
lean_dec(v_a_2079_);
v_tag_2120_ = 1;
struct lean_results_1 _res = {v___y_2096_, v_tag_2120_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers___boxed(lean_object* v_a_2121_, lean_object* v_x_2122_, lean_object* v_c_2123_, lean_object* v_y_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v_res_2137_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(v_a_2121_, v_x_2122_, v_c_2123_, v_y_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_);
v_res_2137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2137_, 0, _res.v0);
}
lean_dec(v_a_2135_);
lean_dec_ref(v_a_2134_);
lean_dec(v_a_2133_);
lean_dec_ref(v_a_2132_);
lean_dec(v_a_2131_);
lean_dec_ref(v_a_2130_);
lean_dec(v_a_2129_);
lean_dec_ref(v_a_2128_);
lean_dec(v_a_2127_);
lean_dec(v_a_2126_);
lean_dec(v_a_2125_);
return v_res_2137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0(lean_object* v___y_2138_, lean_object* v_a_2139_, lean_object* v_s_2140_){
_start:
{
lean_object* v_structs_2141_; lean_object* v_typeIdOf_2142_; lean_object* v_exprToStructId_2143_; lean_object* v_exprToStructIdEntries_2144_; lean_object* v_forbiddenNatModules_2145_; lean_object* v_natStructs_2146_; lean_object* v_natTypeIdOf_2147_; lean_object* v_exprToNatStructId_2148_; lean_object* v___x_2149_; uint8_t v___x_2150_; 
v_structs_2141_ = lean_ctor_get(v_s_2140_, 0);
v_typeIdOf_2142_ = lean_ctor_get(v_s_2140_, 1);
v_exprToStructId_2143_ = lean_ctor_get(v_s_2140_, 2);
v_exprToStructIdEntries_2144_ = lean_ctor_get(v_s_2140_, 3);
v_forbiddenNatModules_2145_ = lean_ctor_get(v_s_2140_, 4);
v_natStructs_2146_ = lean_ctor_get(v_s_2140_, 5);
v_natTypeIdOf_2147_ = lean_ctor_get(v_s_2140_, 6);
v_exprToNatStructId_2148_ = lean_ctor_get(v_s_2140_, 7);
v___x_2149_ = lean_array_get_size(v_structs_2141_);
v___x_2150_ = lean_nat_dec_lt(v___y_2138_, v___x_2149_);
if (v___x_2150_ == 0)
{
lean_dec_ref(v_a_2139_);
return v_s_2140_;
}
else
{
lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2212_; 
lean_inc_ref(v_exprToNatStructId_2148_);
lean_inc_ref(v_natTypeIdOf_2147_);
lean_inc_ref(v_natStructs_2146_);
lean_inc_ref(v_forbiddenNatModules_2145_);
lean_inc_ref(v_exprToStructIdEntries_2144_);
lean_inc_ref(v_exprToStructId_2143_);
lean_inc_ref(v_typeIdOf_2142_);
lean_inc_ref(v_structs_2141_);
v_isSharedCheck_2212_ = !lean_is_exclusive(v_s_2140_);
if (v_isSharedCheck_2212_ == 0)
{
lean_object* v_unused_2213_; lean_object* v_unused_2214_; lean_object* v_unused_2215_; lean_object* v_unused_2216_; lean_object* v_unused_2217_; lean_object* v_unused_2218_; lean_object* v_unused_2219_; lean_object* v_unused_2220_; 
v_unused_2213_ = lean_ctor_get(v_s_2140_, 7);
lean_dec(v_unused_2213_);
v_unused_2214_ = lean_ctor_get(v_s_2140_, 6);
lean_dec(v_unused_2214_);
v_unused_2215_ = lean_ctor_get(v_s_2140_, 5);
lean_dec(v_unused_2215_);
v_unused_2216_ = lean_ctor_get(v_s_2140_, 4);
lean_dec(v_unused_2216_);
v_unused_2217_ = lean_ctor_get(v_s_2140_, 3);
lean_dec(v_unused_2217_);
v_unused_2218_ = lean_ctor_get(v_s_2140_, 2);
lean_dec(v_unused_2218_);
v_unused_2219_ = lean_ctor_get(v_s_2140_, 1);
lean_dec(v_unused_2219_);
v_unused_2220_ = lean_ctor_get(v_s_2140_, 0);
lean_dec(v_unused_2220_);
v___x_2152_ = v_s_2140_;
v_isShared_2153_ = v_isSharedCheck_2212_;
goto v_resetjp_2151_;
}
else
{
lean_dec(v_s_2140_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2212_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
lean_object* v_v_2154_; lean_object* v_id_2155_; lean_object* v_ringId_x3f_2156_; lean_object* v_type_2157_; lean_object* v_u_2158_; lean_object* v_intModuleInst_2159_; lean_object* v_leInst_x3f_2160_; lean_object* v_ltInst_x3f_2161_; lean_object* v_lawfulOrderLTInst_x3f_2162_; lean_object* v_isPreorderInst_x3f_2163_; lean_object* v_orderedAddInst_x3f_2164_; lean_object* v_isLinearInst_x3f_2165_; lean_object* v_noNatDivInst_x3f_2166_; lean_object* v_ringInst_x3f_2167_; lean_object* v_commRingInst_x3f_2168_; lean_object* v_orderedRingInst_x3f_2169_; lean_object* v_fieldInst_x3f_2170_; lean_object* v_charInst_x3f_2171_; lean_object* v_zero_2172_; lean_object* v_ofNatZero_2173_; lean_object* v_one_x3f_2174_; lean_object* v_leFn_x3f_2175_; lean_object* v_ltFn_x3f_2176_; lean_object* v_addFn_2177_; lean_object* v_zsmulFn_2178_; lean_object* v_nsmulFn_2179_; lean_object* v_zsmulFn_x3f_2180_; lean_object* v_nsmulFn_x3f_2181_; lean_object* v_homomulFn_x3f_2182_; lean_object* v_subFn_2183_; lean_object* v_negFn_2184_; lean_object* v_vars_2185_; lean_object* v_varMap_2186_; lean_object* v_lowers_2187_; lean_object* v_uppers_2188_; lean_object* v_diseqs_2189_; lean_object* v_assignment_2190_; uint8_t v_caseSplits_2191_; lean_object* v_conflict_x3f_2192_; lean_object* v_diseqSplits_2193_; lean_object* v_elimEqs_2194_; lean_object* v_elimStack_2195_; lean_object* v_occurs_2196_; lean_object* v_ignored_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2211_; 
v_v_2154_ = lean_array_fget(v_structs_2141_, v___y_2138_);
v_id_2155_ = lean_ctor_get(v_v_2154_, 0);
v_ringId_x3f_2156_ = lean_ctor_get(v_v_2154_, 1);
v_type_2157_ = lean_ctor_get(v_v_2154_, 2);
v_u_2158_ = lean_ctor_get(v_v_2154_, 3);
v_intModuleInst_2159_ = lean_ctor_get(v_v_2154_, 4);
v_leInst_x3f_2160_ = lean_ctor_get(v_v_2154_, 5);
v_ltInst_x3f_2161_ = lean_ctor_get(v_v_2154_, 6);
v_lawfulOrderLTInst_x3f_2162_ = lean_ctor_get(v_v_2154_, 7);
v_isPreorderInst_x3f_2163_ = lean_ctor_get(v_v_2154_, 8);
v_orderedAddInst_x3f_2164_ = lean_ctor_get(v_v_2154_, 9);
v_isLinearInst_x3f_2165_ = lean_ctor_get(v_v_2154_, 10);
v_noNatDivInst_x3f_2166_ = lean_ctor_get(v_v_2154_, 11);
v_ringInst_x3f_2167_ = lean_ctor_get(v_v_2154_, 12);
v_commRingInst_x3f_2168_ = lean_ctor_get(v_v_2154_, 13);
v_orderedRingInst_x3f_2169_ = lean_ctor_get(v_v_2154_, 14);
v_fieldInst_x3f_2170_ = lean_ctor_get(v_v_2154_, 15);
v_charInst_x3f_2171_ = lean_ctor_get(v_v_2154_, 16);
v_zero_2172_ = lean_ctor_get(v_v_2154_, 17);
v_ofNatZero_2173_ = lean_ctor_get(v_v_2154_, 18);
v_one_x3f_2174_ = lean_ctor_get(v_v_2154_, 19);
v_leFn_x3f_2175_ = lean_ctor_get(v_v_2154_, 20);
v_ltFn_x3f_2176_ = lean_ctor_get(v_v_2154_, 21);
v_addFn_2177_ = lean_ctor_get(v_v_2154_, 22);
v_zsmulFn_2178_ = lean_ctor_get(v_v_2154_, 23);
v_nsmulFn_2179_ = lean_ctor_get(v_v_2154_, 24);
v_zsmulFn_x3f_2180_ = lean_ctor_get(v_v_2154_, 25);
v_nsmulFn_x3f_2181_ = lean_ctor_get(v_v_2154_, 26);
v_homomulFn_x3f_2182_ = lean_ctor_get(v_v_2154_, 27);
v_subFn_2183_ = lean_ctor_get(v_v_2154_, 28);
v_negFn_2184_ = lean_ctor_get(v_v_2154_, 29);
v_vars_2185_ = lean_ctor_get(v_v_2154_, 30);
v_varMap_2186_ = lean_ctor_get(v_v_2154_, 31);
v_lowers_2187_ = lean_ctor_get(v_v_2154_, 32);
v_uppers_2188_ = lean_ctor_get(v_v_2154_, 33);
v_diseqs_2189_ = lean_ctor_get(v_v_2154_, 34);
v_assignment_2190_ = lean_ctor_get(v_v_2154_, 35);
v_caseSplits_2191_ = lean_ctor_get_uint8(v_v_2154_, sizeof(void*)*42);
v_conflict_x3f_2192_ = lean_ctor_get(v_v_2154_, 36);
v_diseqSplits_2193_ = lean_ctor_get(v_v_2154_, 37);
v_elimEqs_2194_ = lean_ctor_get(v_v_2154_, 38);
v_elimStack_2195_ = lean_ctor_get(v_v_2154_, 39);
v_occurs_2196_ = lean_ctor_get(v_v_2154_, 40);
v_ignored_2197_ = lean_ctor_get(v_v_2154_, 41);
v_isSharedCheck_2211_ = !lean_is_exclusive(v_v_2154_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2199_ = v_v_2154_;
v_isShared_2200_ = v_isSharedCheck_2211_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_ignored_2197_);
lean_inc(v_occurs_2196_);
lean_inc(v_elimStack_2195_);
lean_inc(v_elimEqs_2194_);
lean_inc(v_diseqSplits_2193_);
lean_inc(v_conflict_x3f_2192_);
lean_inc(v_assignment_2190_);
lean_inc(v_diseqs_2189_);
lean_inc(v_uppers_2188_);
lean_inc(v_lowers_2187_);
lean_inc(v_varMap_2186_);
lean_inc(v_vars_2185_);
lean_inc(v_negFn_2184_);
lean_inc(v_subFn_2183_);
lean_inc(v_homomulFn_x3f_2182_);
lean_inc(v_nsmulFn_x3f_2181_);
lean_inc(v_zsmulFn_x3f_2180_);
lean_inc(v_nsmulFn_2179_);
lean_inc(v_zsmulFn_2178_);
lean_inc(v_addFn_2177_);
lean_inc(v_ltFn_x3f_2176_);
lean_inc(v_leFn_x3f_2175_);
lean_inc(v_one_x3f_2174_);
lean_inc(v_ofNatZero_2173_);
lean_inc(v_zero_2172_);
lean_inc(v_charInst_x3f_2171_);
lean_inc(v_fieldInst_x3f_2170_);
lean_inc(v_orderedRingInst_x3f_2169_);
lean_inc(v_commRingInst_x3f_2168_);
lean_inc(v_ringInst_x3f_2167_);
lean_inc(v_noNatDivInst_x3f_2166_);
lean_inc(v_isLinearInst_x3f_2165_);
lean_inc(v_orderedAddInst_x3f_2164_);
lean_inc(v_isPreorderInst_x3f_2163_);
lean_inc(v_lawfulOrderLTInst_x3f_2162_);
lean_inc(v_ltInst_x3f_2161_);
lean_inc(v_leInst_x3f_2160_);
lean_inc(v_intModuleInst_2159_);
lean_inc(v_u_2158_);
lean_inc(v_type_2157_);
lean_inc(v_ringId_x3f_2156_);
lean_inc(v_id_2155_);
lean_dec(v_v_2154_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2211_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v___x_2201_; lean_object* v_xs_x27_2202_; lean_object* v___x_2203_; lean_object* v___x_2205_; 
v___x_2201_ = lean_box(0);
v_xs_x27_2202_ = lean_array_fset(v_structs_2141_, v___y_2138_, v___x_2201_);
v___x_2203_ = l_Lean_PersistentArray_push___redArg(v_ignored_2197_, v_a_2139_);
if (v_isShared_2200_ == 0)
{
lean_ctor_set(v___x_2199_, 41, v___x_2203_);
v___x_2205_ = v___x_2199_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_id_2155_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v_ringId_x3f_2156_);
lean_ctor_set(v_reuseFailAlloc_2210_, 2, v_type_2157_);
lean_ctor_set(v_reuseFailAlloc_2210_, 3, v_u_2158_);
lean_ctor_set(v_reuseFailAlloc_2210_, 4, v_intModuleInst_2159_);
lean_ctor_set(v_reuseFailAlloc_2210_, 5, v_leInst_x3f_2160_);
lean_ctor_set(v_reuseFailAlloc_2210_, 6, v_ltInst_x3f_2161_);
lean_ctor_set(v_reuseFailAlloc_2210_, 7, v_lawfulOrderLTInst_x3f_2162_);
lean_ctor_set(v_reuseFailAlloc_2210_, 8, v_isPreorderInst_x3f_2163_);
lean_ctor_set(v_reuseFailAlloc_2210_, 9, v_orderedAddInst_x3f_2164_);
lean_ctor_set(v_reuseFailAlloc_2210_, 10, v_isLinearInst_x3f_2165_);
lean_ctor_set(v_reuseFailAlloc_2210_, 11, v_noNatDivInst_x3f_2166_);
lean_ctor_set(v_reuseFailAlloc_2210_, 12, v_ringInst_x3f_2167_);
lean_ctor_set(v_reuseFailAlloc_2210_, 13, v_commRingInst_x3f_2168_);
lean_ctor_set(v_reuseFailAlloc_2210_, 14, v_orderedRingInst_x3f_2169_);
lean_ctor_set(v_reuseFailAlloc_2210_, 15, v_fieldInst_x3f_2170_);
lean_ctor_set(v_reuseFailAlloc_2210_, 16, v_charInst_x3f_2171_);
lean_ctor_set(v_reuseFailAlloc_2210_, 17, v_zero_2172_);
lean_ctor_set(v_reuseFailAlloc_2210_, 18, v_ofNatZero_2173_);
lean_ctor_set(v_reuseFailAlloc_2210_, 19, v_one_x3f_2174_);
lean_ctor_set(v_reuseFailAlloc_2210_, 20, v_leFn_x3f_2175_);
lean_ctor_set(v_reuseFailAlloc_2210_, 21, v_ltFn_x3f_2176_);
lean_ctor_set(v_reuseFailAlloc_2210_, 22, v_addFn_2177_);
lean_ctor_set(v_reuseFailAlloc_2210_, 23, v_zsmulFn_2178_);
lean_ctor_set(v_reuseFailAlloc_2210_, 24, v_nsmulFn_2179_);
lean_ctor_set(v_reuseFailAlloc_2210_, 25, v_zsmulFn_x3f_2180_);
lean_ctor_set(v_reuseFailAlloc_2210_, 26, v_nsmulFn_x3f_2181_);
lean_ctor_set(v_reuseFailAlloc_2210_, 27, v_homomulFn_x3f_2182_);
lean_ctor_set(v_reuseFailAlloc_2210_, 28, v_subFn_2183_);
lean_ctor_set(v_reuseFailAlloc_2210_, 29, v_negFn_2184_);
lean_ctor_set(v_reuseFailAlloc_2210_, 30, v_vars_2185_);
lean_ctor_set(v_reuseFailAlloc_2210_, 31, v_varMap_2186_);
lean_ctor_set(v_reuseFailAlloc_2210_, 32, v_lowers_2187_);
lean_ctor_set(v_reuseFailAlloc_2210_, 33, v_uppers_2188_);
lean_ctor_set(v_reuseFailAlloc_2210_, 34, v_diseqs_2189_);
lean_ctor_set(v_reuseFailAlloc_2210_, 35, v_assignment_2190_);
lean_ctor_set(v_reuseFailAlloc_2210_, 36, v_conflict_x3f_2192_);
lean_ctor_set(v_reuseFailAlloc_2210_, 37, v_diseqSplits_2193_);
lean_ctor_set(v_reuseFailAlloc_2210_, 38, v_elimEqs_2194_);
lean_ctor_set(v_reuseFailAlloc_2210_, 39, v_elimStack_2195_);
lean_ctor_set(v_reuseFailAlloc_2210_, 40, v_occurs_2196_);
lean_ctor_set(v_reuseFailAlloc_2210_, 41, v___x_2203_);
lean_ctor_set_uint8(v_reuseFailAlloc_2210_, sizeof(void*)*42, v_caseSplits_2191_);
v___x_2205_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2206_ = lean_array_fset(v_xs_x27_2202_, v___y_2138_, v___x_2205_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 0, v___x_2206_);
v___x_2208_ = v___x_2152_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v_typeIdOf_2142_);
lean_ctor_set(v_reuseFailAlloc_2209_, 2, v_exprToStructId_2143_);
lean_ctor_set(v_reuseFailAlloc_2209_, 3, v_exprToStructIdEntries_2144_);
lean_ctor_set(v_reuseFailAlloc_2209_, 4, v_forbiddenNatModules_2145_);
lean_ctor_set(v_reuseFailAlloc_2209_, 5, v_natStructs_2146_);
lean_ctor_set(v_reuseFailAlloc_2209_, 6, v_natTypeIdOf_2147_);
lean_ctor_set(v_reuseFailAlloc_2209_, 7, v_exprToNatStructId_2148_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0___boxed(lean_object* v___y_2221_, lean_object* v_a_2222_, lean_object* v_s_2223_){
_start:
{
lean_object* v_res_2224_; 
v_res_2224_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0(v___y_2221_, v_a_2222_, v_s_2223_);
lean_dec(v___y_2221_);
return v_res_2224_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3(void){
_start:
{
lean_object* v_cls_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; 
v_cls_2232_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2));
v___x_2233_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_2234_ = l_Lean_Name_append(v___x_2233_, v_cls_2232_);
return v___x_2234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(lean_object* v_c_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_){
_start:
{
lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2252_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2256_; lean_object* v___y_2257_; lean_object* v___y_2258_; lean_object* v___y_2259_; lean_object* v_toCold_2267_; lean_object* v_options_2268_; uint8_t v_hasTrace_2269_; 
v_toCold_2267_ = lean_ctor_get(v_a_2245_, 0);
v_options_2268_ = lean_ctor_get(v_toCold_2267_, 2);
v_hasTrace_2269_ = lean_ctor_get_uint8(v_options_2268_, sizeof(void*)*1);
if (v_hasTrace_2269_ == 0)
{
v___y_2249_ = v_a_2236_;
v___y_2250_ = v_a_2237_;
v___y_2251_ = v_a_2238_;
v___y_2252_ = v_a_2239_;
v___y_2253_ = v_a_2240_;
v___y_2254_ = v_a_2241_;
v___y_2255_ = v_a_2242_;
v___y_2256_ = v_a_2243_;
v___y_2257_ = v_a_2244_;
v___y_2258_ = v_a_2245_;
v___y_2259_ = v_a_2246_;
goto v___jp_2248_;
}
else
{
lean_object* v_inheritedTraceOptions_2270_; lean_object* v_cls_2271_; lean_object* v___x_2272_; uint8_t v___x_2273_; 
v_inheritedTraceOptions_2270_ = lean_ctor_get(v_toCold_2267_, 11);
v_cls_2271_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__2));
v___x_2272_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___closed__3);
v___x_2273_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2270_, v_options_2268_, v___x_2272_);
if (v___x_2273_ == 0)
{
v___y_2249_ = v_a_2236_;
v___y_2250_ = v_a_2237_;
v___y_2251_ = v_a_2238_;
v___y_2252_ = v_a_2239_;
v___y_2253_ = v_a_2240_;
v___y_2254_ = v_a_2241_;
v___y_2255_ = v_a_2242_;
v___y_2256_ = v_a_2243_;
v___y_2257_ = v_a_2244_;
v___y_2258_ = v_a_2245_;
v___y_2259_ = v_a_2246_;
goto v___jp_2248_;
}
else
{
lean_object* v___y_2274_; uint8_t v___y_2275_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_2235_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_);
v___y_2274_ = _res.v0;
v___y_2275_ = _res.v1;
}
if (v___y_2275_ == 0)
{
lean_object* v___x_2276_; lean_object* v___y_2277_; uint8_t v___y_2278_; 
v___x_2276_ = l_Lean_MessageData_ofExpr(v___y_2274_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_2271_, v___x_2276_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_);
v___y_2277_ = _res.v0;
v___y_2278_ = _res.v1;
}
if (v___y_2278_ == 0)
{
lean_dec(v___y_2277_);
v___y_2249_ = v_a_2236_;
v___y_2250_ = v_a_2237_;
v___y_2251_ = v_a_2238_;
v___y_2252_ = v_a_2239_;
v___y_2253_ = v_a_2240_;
v___y_2254_ = v_a_2241_;
v___y_2255_ = v_a_2242_;
v___y_2256_ = v_a_2243_;
v___y_2257_ = v_a_2244_;
v___y_2258_ = v_a_2245_;
v___y_2259_ = v_a_2246_;
goto v___jp_2248_;
}
else
{
struct lean_results_1 _res = {v___y_2277_, v___y_2278_};
return _res;
}
}
else
{
uint8_t v_tag_2279_; 
v_tag_2279_ = 1;
struct lean_results_1 _res = {v___y_2274_, v_tag_2279_};
return _res;
}
}
}
v___jp_2248_:
{
lean_object* v___y_2260_; uint8_t v___y_2261_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_2235_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_);
v___y_2260_ = _res.v0;
v___y_2261_ = _res.v1;
}
if (v___y_2261_ == 0)
{
lean_object* v___f_2262_; lean_object* v___x_2263_; 
lean_inc(v___y_2249_);
v___f_2262_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2262_, 0, v___y_2249_);
lean_closure_set(v___f_2262_, 1, v___y_2260_);
v___x_2263_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2263_, v___f_2262_, v___y_2250_);
}
else
{
uint8_t v_tag_2266_; 
v_tag_2266_ = 1;
struct lean_results_1 _res = {v___y_2260_, v_tag_2266_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore___boxed(lean_object* v_c_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_){
_start:
{
lean_object* v_res_2293_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_c_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_);
v_res_2293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2293_, 0, _res.v0);
}
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec(v_a_2287_);
lean_dec_ref(v_a_2286_);
lean_dec(v_a_2285_);
lean_dec_ref(v_a_2284_);
lean_dec(v_a_2283_);
lean_dec(v_a_2282_);
lean_dec(v_a_2281_);
lean_dec_ref(v_c_2280_);
return v_res_2293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(lean_object* v_c_u2082_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v_p_2307_; lean_object* v_toCold_2308_; lean_object* v_currRecDepth_2309_; lean_object* v_ref_2310_; uint16_t v_optionFlags_2311_; uint8_t v_suppressElabErrors_2312_; uint8_t v_checkDeprecated_2313_; uint8_t v_isRecordingDeps_2314_; lean_object* v_maxRecDepth_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; 
v_p_2307_ = lean_ctor_get(v_c_u2082_2294_, 0);
v_toCold_2308_ = lean_ctor_get(v_a_2304_, 0);
lean_inc_ref(v_toCold_2308_);
v_currRecDepth_2309_ = lean_ctor_get(v_a_2304_, 1);
lean_inc(v_currRecDepth_2309_);
v_ref_2310_ = lean_ctor_get(v_a_2304_, 2);
lean_inc(v_ref_2310_);
v_optionFlags_2311_ = lean_ctor_get_uint16(v_a_2304_, sizeof(void*)*3);
v_suppressElabErrors_2312_ = lean_ctor_get_uint8(v_a_2304_, sizeof(void*)*3 + 2);
v_checkDeprecated_2313_ = lean_ctor_get_uint8(v_a_2304_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2314_ = lean_ctor_get_uint8(v_a_2304_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_2304_);
v_maxRecDepth_2341_ = lean_ctor_get(v_toCold_2308_, 3);
v___x_2342_ = lean_unsigned_to_nat(0u);
v___x_2343_ = lean_nat_dec_eq(v_maxRecDepth_2341_, v___x_2342_);
if (v___x_2343_ == 0)
{
uint8_t v___x_2344_; 
v___x_2344_ = lean_nat_dec_eq(v_currRecDepth_2309_, v_maxRecDepth_2341_);
if (v___x_2344_ == 0)
{
goto v___jp_2315_;
}
else
{
lean_dec(v_currRecDepth_2309_);
lean_dec_ref(v_toCold_2308_);
lean_dec_ref(v_c_u2082_2294_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts_spec__0___redArg(v_ref_2310_);
}
}
else
{
goto v___jp_2315_;
}
v___jp_2315_:
{
lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___y_2319_; uint8_t v___y_2320_; 
v___x_2316_ = lean_unsigned_to_nat(1u);
v___x_2317_ = lean_nat_add(v_currRecDepth_2309_, v___x_2316_);
lean_dec(v_currRecDepth_2309_);
v___x_2318_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2318_, 0, v_toCold_2308_);
lean_ctor_set(v___x_2318_, 1, v___x_2317_);
lean_ctor_set(v___x_2318_, 2, v_ref_2310_);
lean_ctor_set_uint16(v___x_2318_, sizeof(void*)*3, v_optionFlags_2311_);
lean_ctor_set_uint8(v___x_2318_, sizeof(void*)*3 + 2, v_suppressElabErrors_2312_);
lean_ctor_set_uint8(v___x_2318_, sizeof(void*)*3 + 3, v_checkDeprecated_2313_);
lean_ctor_set_uint8(v___x_2318_, sizeof(void*)*3 + 4, v_isRecordingDeps_2314_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_2307_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v___x_2318_, v_a_2305_);
v___y_2319_ = _res.v0;
v___y_2320_ = _res.v1;
}
if (v___y_2320_ == 0)
{
if (lean_obj_tag(v___y_2319_) == 1)
{
lean_object* v_val_2321_; lean_object* v_snd_2322_; lean_object* v_snd_2323_; lean_object* v_fst_2324_; lean_object* v_fst_2325_; lean_object* v_p_2326_; lean_object* v___x_2327_; lean_object* v___y_2328_; uint8_t v___y_2329_; 
v_val_2321_ = lean_ctor_get(v___y_2319_, 0);
lean_inc(v_val_2321_);
lean_dec_ref_known(v___y_2319_, 1);
v_snd_2322_ = lean_ctor_get(v_val_2321_, 1);
lean_inc(v_snd_2322_);
v_snd_2323_ = lean_ctor_get(v_snd_2322_, 1);
lean_inc(v_snd_2323_);
v_fst_2324_ = lean_ctor_get(v_val_2321_, 0);
lean_inc(v_fst_2324_);
lean_dec(v_val_2321_);
v_fst_2325_ = lean_ctor_get(v_snd_2322_, 0);
lean_inc(v_fst_2325_);
lean_dec(v_snd_2322_);
v_p_2326_ = lean_ctor_get(v_snd_2323_, 0);
v___x_2327_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2326_, v_fst_2325_);
lean_inc_ref(v_c_u2082_2294_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v___x_2327_, v_fst_2325_, v_snd_2323_, v_fst_2324_, v_c_u2082_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v___x_2318_, v_a_2305_);
v___y_2328_ = _res.v0;
v___y_2329_ = _res.v1;
}
lean_dec(v_fst_2325_);
lean_dec(v___x_2327_);
if (v___y_2329_ == 0)
{
if (lean_obj_tag(v___y_2328_) == 1)
{
lean_object* v_val_2330_; 
lean_dec_ref(v_c_u2082_2294_);
v_val_2330_ = lean_ctor_get(v___y_2328_, 0);
lean_inc(v_val_2330_);
lean_dec_ref_known(v___y_2328_, 1);
v_c_u2082_2294_ = v_val_2330_;
v_a_2304_ = v___x_2318_;
goto _start;
}
else
{
lean_object* v___y_2333_; uint8_t v___y_2334_; 
lean_dec(v___y_2328_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_c_u2082_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v___x_2318_, v_a_2305_);
v___y_2333_ = _res.v0;
v___y_2334_ = _res.v1;
}
lean_dec_ref_known(v___x_2318_, 3);
lean_dec_ref(v_c_u2082_2294_);
if (v___y_2334_ == 0)
{
lean_object* v___x_2335_; uint8_t v_tag_2336_; 
lean_dec(v___y_2333_);
v___x_2335_ = lean_box(0);
v_tag_2336_ = 0;
struct lean_results_1 _res = {v___x_2335_, v_tag_2336_};
return _res;
}
else
{
uint8_t v_tag_2337_; 
v_tag_2337_ = 1;
struct lean_results_1 _res = {v___y_2333_, v_tag_2337_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v___x_2318_, 3);
lean_dec_ref(v_c_u2082_2294_);
struct lean_results_1 _res = {v___y_2328_, v___y_2329_};
return _res;
}
}
else
{
lean_object* v___x_2338_; uint8_t v_tag_2339_; 
lean_dec(v___y_2319_);
lean_dec_ref_known(v___x_2318_, 3);
v___x_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2338_, 0, v_c_u2082_2294_);
v_tag_2339_ = 0;
struct lean_results_1 _res = {v___x_2338_, v_tag_2339_};
return _res;
}
}
else
{
uint8_t v_tag_2340_; 
lean_dec_ref_known(v___x_2318_, 3);
lean_dec_ref(v_c_u2082_2294_);
v_tag_2340_ = 1;
struct lean_results_1 _res = {v___y_2319_, v_tag_2340_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f___boxed(lean_object* v_c_u2082_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_){
_start:
{
lean_object* v_res_2360_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(v_c_u2082_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_);
v_res_2360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2360_, 0, _res.v0);
}
lean_dec(v_a_2358_);
lean_dec(v_a_2356_);
lean_dec_ref(v_a_2355_);
lean_dec(v_a_2354_);
lean_dec_ref(v_a_2353_);
lean_dec(v_a_2352_);
lean_dec_ref(v_a_2351_);
lean_dec(v_a_2350_);
lean_dec(v_a_2349_);
lean_dec(v_a_2348_);
return v_res_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(lean_object* v_val_2361_, lean_object* v_x_2362_, size_t v_x_2363_, size_t v_x_2364_){
_start:
{
if (lean_ptr_tag(v_x_2362_) == 0)
{
lean_object* v_cs_2365_; size_t v_j_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; uint8_t v___x_2369_; 
v_cs_2365_ = lean_ctor_get(v_x_2362_, 0);
v_j_2366_ = lean_usize_shift_right(v_x_2363_, v_x_2364_);
v___x_2367_ = lean_usize_to_nat(v_j_2366_);
v___x_2368_ = lean_array_get_size(v_cs_2365_);
v___x_2369_ = lean_nat_dec_lt(v___x_2367_, v___x_2368_);
if (v___x_2369_ == 0)
{
lean_dec(v___x_2367_);
lean_dec_ref(v_val_2361_);
return v_x_2362_;
}
else
{
lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2388_; 
lean_inc_ref(v_cs_2365_);
v_isSharedCheck_2388_ = !lean_is_exclusive(v_x_2362_);
if (v_isSharedCheck_2388_ == 0)
{
lean_object* v_unused_2389_; 
v_unused_2389_ = lean_ctor_get(v_x_2362_, 0);
lean_dec(v_unused_2389_);
v___x_2371_ = v_x_2362_;
v_isShared_2372_ = v_isSharedCheck_2388_;
goto v_resetjp_2370_;
}
else
{
lean_dec(v_x_2362_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2388_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
size_t v___x_2373_; size_t v___x_2374_; size_t v___x_2375_; size_t v_i_2376_; size_t v___x_2377_; size_t v_shift_2378_; lean_object* v_xs_2379_; lean_object* v_v_2380_; lean_object* v___x_2381_; lean_object* v_xs_x27_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2386_; 
v___x_2373_ = ((size_t)1ULL);
v___x_2374_ = lean_usize_shift_left(v___x_2373_, v_x_2364_);
v___x_2375_ = lean_usize_sub(v___x_2374_, v___x_2373_);
v_i_2376_ = lean_usize_land(v_x_2363_, v___x_2375_);
v___x_2377_ = ((size_t)5ULL);
v_shift_2378_ = lean_usize_sub(v_x_2364_, v___x_2377_);
v_xs_2379_ = lean_ensure_exclusive_array(v_cs_2365_);
v_v_2380_ = lean_array_fget_borrowed(v_xs_2379_, v___x_2367_);
v___x_2381_ = lean_box(0);
v_xs_x27_2382_ = lean_array_fset_exclusive_no_dec(v_xs_2379_, v___x_2367_, v___x_2381_);
v___x_2383_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2361_, v_v_2380_, v_i_2376_, v_shift_2378_);
v___x_2384_ = lean_array_fset(v_xs_x27_2382_, v___x_2367_, v___x_2383_);
lean_dec(v___x_2367_);
if (v_isShared_2372_ == 0)
{
lean_ctor_set(v___x_2371_, 0, v___x_2384_);
v___x_2386_ = v___x_2371_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v___x_2384_);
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
else
{
lean_object* v_vs_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; uint8_t v___x_2393_; 
v_vs_2390_ = lean_ctor_get(v_x_2362_, 0);
v___x_2391_ = lean_usize_to_nat(v_x_2363_);
v___x_2392_ = lean_array_get_size(v_vs_2390_);
v___x_2393_ = lean_nat_dec_lt(v___x_2391_, v___x_2392_);
if (v___x_2393_ == 0)
{
lean_dec(v___x_2391_);
lean_dec_ref(v_val_2361_);
return v_x_2362_;
}
else
{
lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2406_; 
lean_inc_ref(v_vs_2390_);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_x_2362_);
if (v_isSharedCheck_2406_ == 0)
{
lean_object* v_unused_2407_; 
v_unused_2407_ = lean_ctor_get(v_x_2362_, 0);
lean_dec(v_unused_2407_);
v___x_2395_ = v_x_2362_;
v_isShared_2396_ = v_isSharedCheck_2406_;
goto v_resetjp_2394_;
}
else
{
lean_dec(v_x_2362_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2406_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v_xs_2397_; lean_object* v_v_2398_; lean_object* v___x_2399_; lean_object* v_xs_x27_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2404_; 
v_xs_2397_ = lean_ensure_exclusive_array(v_vs_2390_);
v_v_2398_ = lean_array_fget_borrowed(v_xs_2397_, v___x_2391_);
v___x_2399_ = lean_box(0);
v_xs_x27_2400_ = lean_array_fset_exclusive_no_dec(v_xs_2397_, v___x_2391_, v___x_2399_);
v___x_2401_ = l_Lean_PersistentArray_push___redArg(v_v_2398_, v_val_2361_);
v___x_2402_ = lean_array_fset(v_xs_x27_2400_, v___x_2391_, v___x_2401_);
lean_dec(v___x_2391_);
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 0, v___x_2402_);
v___x_2404_ = v___x_2395_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2402_);
v___x_2404_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
return v___x_2404_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0___boxed(lean_object* v_val_2408_, lean_object* v_x_2409_, lean_object* v_x_2410_, lean_object* v_x_2411_){
_start:
{
size_t v_x_38127__boxed_2412_; size_t v_x_38128__boxed_2413_; lean_object* v_res_2414_; 
v_x_38127__boxed_2412_ = lean_unbox_usize(v_x_2410_);
lean_dec(v_x_2410_);
v_x_38128__boxed_2413_ = lean_unbox_usize(v_x_2411_);
lean_dec(v_x_2411_);
v_res_2414_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2408_, v_x_2409_, v_x_38127__boxed_2412_, v_x_38128__boxed_2413_);
return v_res_2414_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(lean_object* v_val_2415_, lean_object* v_t_2416_, lean_object* v_i_2417_){
_start:
{
lean_object* v_root_2418_; lean_object* v_tail_2419_; lean_object* v_size_2420_; size_t v_shift_2421_; lean_object* v_tailOff_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2447_; 
v_root_2418_ = lean_ctor_get(v_t_2416_, 0);
v_tail_2419_ = lean_ctor_get(v_t_2416_, 1);
v_size_2420_ = lean_ctor_get(v_t_2416_, 2);
v_shift_2421_ = lean_ctor_get_usize(v_t_2416_, 4);
v_tailOff_2422_ = lean_ctor_get(v_t_2416_, 3);
v_isSharedCheck_2447_ = !lean_is_exclusive(v_t_2416_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2424_ = v_t_2416_;
v_isShared_2425_ = v_isSharedCheck_2447_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_tailOff_2422_);
lean_inc(v_size_2420_);
lean_inc(v_tail_2419_);
lean_inc(v_root_2418_);
lean_dec(v_t_2416_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2447_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
uint8_t v___x_2426_; 
v___x_2426_ = lean_nat_dec_le(v_tailOff_2422_, v_i_2417_);
if (v___x_2426_ == 0)
{
size_t v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2430_; 
v___x_2427_ = lean_usize_of_nat(v_i_2417_);
v___x_2428_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0_spec__0(v_val_2415_, v_root_2418_, v___x_2427_, v_shift_2421_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 0, v___x_2428_);
v___x_2430_ = v___x_2424_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___x_2428_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v_tail_2419_);
lean_ctor_set(v_reuseFailAlloc_2431_, 2, v_size_2420_);
lean_ctor_set(v_reuseFailAlloc_2431_, 3, v_tailOff_2422_);
lean_ctor_set_usize(v_reuseFailAlloc_2431_, 4, v_shift_2421_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
return v___x_2430_;
}
}
else
{
lean_object* v___x_2432_; lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2432_ = lean_nat_sub(v_i_2417_, v_tailOff_2422_);
v___x_2433_ = lean_array_get_size(v_tail_2419_);
v___x_2434_ = lean_nat_dec_lt(v___x_2432_, v___x_2433_);
if (v___x_2434_ == 0)
{
lean_object* v___x_2436_; 
lean_dec(v___x_2432_);
lean_dec_ref(v_val_2415_);
if (v_isShared_2425_ == 0)
{
v___x_2436_ = v___x_2424_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2437_; 
v_reuseFailAlloc_2437_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2437_, 0, v_root_2418_);
lean_ctor_set(v_reuseFailAlloc_2437_, 1, v_tail_2419_);
lean_ctor_set(v_reuseFailAlloc_2437_, 2, v_size_2420_);
lean_ctor_set(v_reuseFailAlloc_2437_, 3, v_tailOff_2422_);
lean_ctor_set_usize(v_reuseFailAlloc_2437_, 4, v_shift_2421_);
v___x_2436_ = v_reuseFailAlloc_2437_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
return v___x_2436_;
}
}
else
{
lean_object* v_xs_2438_; lean_object* v_v_2439_; lean_object* v___x_2440_; lean_object* v_xs_x27_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2445_; 
v_xs_2438_ = lean_ensure_exclusive_array(v_tail_2419_);
v_v_2439_ = lean_array_fget_borrowed(v_xs_2438_, v___x_2432_);
v___x_2440_ = lean_box(0);
v_xs_x27_2441_ = lean_array_fset_exclusive_no_dec(v_xs_2438_, v___x_2432_, v___x_2440_);
v___x_2442_ = l_Lean_PersistentArray_push___redArg(v_v_2439_, v_val_2415_);
v___x_2443_ = lean_array_fset(v_xs_x27_2441_, v___x_2432_, v___x_2442_);
lean_dec(v___x_2432_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 1, v___x_2443_);
v___x_2445_ = v___x_2424_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2446_; 
v_reuseFailAlloc_2446_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2446_, 0, v_root_2418_);
lean_ctor_set(v_reuseFailAlloc_2446_, 1, v___x_2443_);
lean_ctor_set(v_reuseFailAlloc_2446_, 2, v_size_2420_);
lean_ctor_set(v_reuseFailAlloc_2446_, 3, v_tailOff_2422_);
lean_ctor_set_usize(v_reuseFailAlloc_2446_, 4, v_shift_2421_);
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
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0___boxed(lean_object* v_val_2448_, lean_object* v_t_2449_, lean_object* v_i_2450_){
_start:
{
lean_object* v_res_2451_; 
v_res_2451_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(v_val_2448_, v_t_2449_, v_i_2450_);
lean_dec(v_i_2450_);
return v_res_2451_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0(lean_object* v___y_2452_, lean_object* v_val_2453_, lean_object* v_v_2454_, lean_object* v_s_2455_){
_start:
{
lean_object* v_structs_2456_; lean_object* v_typeIdOf_2457_; lean_object* v_exprToStructId_2458_; lean_object* v_exprToStructIdEntries_2459_; lean_object* v_forbiddenNatModules_2460_; lean_object* v_natStructs_2461_; lean_object* v_natTypeIdOf_2462_; lean_object* v_exprToNatStructId_2463_; lean_object* v___x_2464_; uint8_t v___x_2465_; 
v_structs_2456_ = lean_ctor_get(v_s_2455_, 0);
v_typeIdOf_2457_ = lean_ctor_get(v_s_2455_, 1);
v_exprToStructId_2458_ = lean_ctor_get(v_s_2455_, 2);
v_exprToStructIdEntries_2459_ = lean_ctor_get(v_s_2455_, 3);
v_forbiddenNatModules_2460_ = lean_ctor_get(v_s_2455_, 4);
v_natStructs_2461_ = lean_ctor_get(v_s_2455_, 5);
v_natTypeIdOf_2462_ = lean_ctor_get(v_s_2455_, 6);
v_exprToNatStructId_2463_ = lean_ctor_get(v_s_2455_, 7);
v___x_2464_ = lean_array_get_size(v_structs_2456_);
v___x_2465_ = lean_nat_dec_lt(v___y_2452_, v___x_2464_);
if (v___x_2465_ == 0)
{
lean_dec_ref(v_val_2453_);
return v_s_2455_;
}
else
{
lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2527_; 
lean_inc_ref(v_exprToNatStructId_2463_);
lean_inc_ref(v_natTypeIdOf_2462_);
lean_inc_ref(v_natStructs_2461_);
lean_inc_ref(v_forbiddenNatModules_2460_);
lean_inc_ref(v_exprToStructIdEntries_2459_);
lean_inc_ref(v_exprToStructId_2458_);
lean_inc_ref(v_typeIdOf_2457_);
lean_inc_ref(v_structs_2456_);
v_isSharedCheck_2527_ = !lean_is_exclusive(v_s_2455_);
if (v_isSharedCheck_2527_ == 0)
{
lean_object* v_unused_2528_; lean_object* v_unused_2529_; lean_object* v_unused_2530_; lean_object* v_unused_2531_; lean_object* v_unused_2532_; lean_object* v_unused_2533_; lean_object* v_unused_2534_; lean_object* v_unused_2535_; 
v_unused_2528_ = lean_ctor_get(v_s_2455_, 7);
lean_dec(v_unused_2528_);
v_unused_2529_ = lean_ctor_get(v_s_2455_, 6);
lean_dec(v_unused_2529_);
v_unused_2530_ = lean_ctor_get(v_s_2455_, 5);
lean_dec(v_unused_2530_);
v_unused_2531_ = lean_ctor_get(v_s_2455_, 4);
lean_dec(v_unused_2531_);
v_unused_2532_ = lean_ctor_get(v_s_2455_, 3);
lean_dec(v_unused_2532_);
v_unused_2533_ = lean_ctor_get(v_s_2455_, 2);
lean_dec(v_unused_2533_);
v_unused_2534_ = lean_ctor_get(v_s_2455_, 1);
lean_dec(v_unused_2534_);
v_unused_2535_ = lean_ctor_get(v_s_2455_, 0);
lean_dec(v_unused_2535_);
v___x_2467_ = v_s_2455_;
v_isShared_2468_ = v_isSharedCheck_2527_;
goto v_resetjp_2466_;
}
else
{
lean_dec(v_s_2455_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2527_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
lean_object* v_v_2469_; lean_object* v_id_2470_; lean_object* v_ringId_x3f_2471_; lean_object* v_type_2472_; lean_object* v_u_2473_; lean_object* v_intModuleInst_2474_; lean_object* v_leInst_x3f_2475_; lean_object* v_ltInst_x3f_2476_; lean_object* v_lawfulOrderLTInst_x3f_2477_; lean_object* v_isPreorderInst_x3f_2478_; lean_object* v_orderedAddInst_x3f_2479_; lean_object* v_isLinearInst_x3f_2480_; lean_object* v_noNatDivInst_x3f_2481_; lean_object* v_ringInst_x3f_2482_; lean_object* v_commRingInst_x3f_2483_; lean_object* v_orderedRingInst_x3f_2484_; lean_object* v_fieldInst_x3f_2485_; lean_object* v_charInst_x3f_2486_; lean_object* v_zero_2487_; lean_object* v_ofNatZero_2488_; lean_object* v_one_x3f_2489_; lean_object* v_leFn_x3f_2490_; lean_object* v_ltFn_x3f_2491_; lean_object* v_addFn_2492_; lean_object* v_zsmulFn_2493_; lean_object* v_nsmulFn_2494_; lean_object* v_zsmulFn_x3f_2495_; lean_object* v_nsmulFn_x3f_2496_; lean_object* v_homomulFn_x3f_2497_; lean_object* v_subFn_2498_; lean_object* v_negFn_2499_; lean_object* v_vars_2500_; lean_object* v_varMap_2501_; lean_object* v_lowers_2502_; lean_object* v_uppers_2503_; lean_object* v_diseqs_2504_; lean_object* v_assignment_2505_; uint8_t v_caseSplits_2506_; lean_object* v_conflict_x3f_2507_; lean_object* v_diseqSplits_2508_; lean_object* v_elimEqs_2509_; lean_object* v_elimStack_2510_; lean_object* v_occurs_2511_; lean_object* v_ignored_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2526_; 
v_v_2469_ = lean_array_fget(v_structs_2456_, v___y_2452_);
v_id_2470_ = lean_ctor_get(v_v_2469_, 0);
v_ringId_x3f_2471_ = lean_ctor_get(v_v_2469_, 1);
v_type_2472_ = lean_ctor_get(v_v_2469_, 2);
v_u_2473_ = lean_ctor_get(v_v_2469_, 3);
v_intModuleInst_2474_ = lean_ctor_get(v_v_2469_, 4);
v_leInst_x3f_2475_ = lean_ctor_get(v_v_2469_, 5);
v_ltInst_x3f_2476_ = lean_ctor_get(v_v_2469_, 6);
v_lawfulOrderLTInst_x3f_2477_ = lean_ctor_get(v_v_2469_, 7);
v_isPreorderInst_x3f_2478_ = lean_ctor_get(v_v_2469_, 8);
v_orderedAddInst_x3f_2479_ = lean_ctor_get(v_v_2469_, 9);
v_isLinearInst_x3f_2480_ = lean_ctor_get(v_v_2469_, 10);
v_noNatDivInst_x3f_2481_ = lean_ctor_get(v_v_2469_, 11);
v_ringInst_x3f_2482_ = lean_ctor_get(v_v_2469_, 12);
v_commRingInst_x3f_2483_ = lean_ctor_get(v_v_2469_, 13);
v_orderedRingInst_x3f_2484_ = lean_ctor_get(v_v_2469_, 14);
v_fieldInst_x3f_2485_ = lean_ctor_get(v_v_2469_, 15);
v_charInst_x3f_2486_ = lean_ctor_get(v_v_2469_, 16);
v_zero_2487_ = lean_ctor_get(v_v_2469_, 17);
v_ofNatZero_2488_ = lean_ctor_get(v_v_2469_, 18);
v_one_x3f_2489_ = lean_ctor_get(v_v_2469_, 19);
v_leFn_x3f_2490_ = lean_ctor_get(v_v_2469_, 20);
v_ltFn_x3f_2491_ = lean_ctor_get(v_v_2469_, 21);
v_addFn_2492_ = lean_ctor_get(v_v_2469_, 22);
v_zsmulFn_2493_ = lean_ctor_get(v_v_2469_, 23);
v_nsmulFn_2494_ = lean_ctor_get(v_v_2469_, 24);
v_zsmulFn_x3f_2495_ = lean_ctor_get(v_v_2469_, 25);
v_nsmulFn_x3f_2496_ = lean_ctor_get(v_v_2469_, 26);
v_homomulFn_x3f_2497_ = lean_ctor_get(v_v_2469_, 27);
v_subFn_2498_ = lean_ctor_get(v_v_2469_, 28);
v_negFn_2499_ = lean_ctor_get(v_v_2469_, 29);
v_vars_2500_ = lean_ctor_get(v_v_2469_, 30);
v_varMap_2501_ = lean_ctor_get(v_v_2469_, 31);
v_lowers_2502_ = lean_ctor_get(v_v_2469_, 32);
v_uppers_2503_ = lean_ctor_get(v_v_2469_, 33);
v_diseqs_2504_ = lean_ctor_get(v_v_2469_, 34);
v_assignment_2505_ = lean_ctor_get(v_v_2469_, 35);
v_caseSplits_2506_ = lean_ctor_get_uint8(v_v_2469_, sizeof(void*)*42);
v_conflict_x3f_2507_ = lean_ctor_get(v_v_2469_, 36);
v_diseqSplits_2508_ = lean_ctor_get(v_v_2469_, 37);
v_elimEqs_2509_ = lean_ctor_get(v_v_2469_, 38);
v_elimStack_2510_ = lean_ctor_get(v_v_2469_, 39);
v_occurs_2511_ = lean_ctor_get(v_v_2469_, 40);
v_ignored_2512_ = lean_ctor_get(v_v_2469_, 41);
v_isSharedCheck_2526_ = !lean_is_exclusive(v_v_2469_);
if (v_isSharedCheck_2526_ == 0)
{
v___x_2514_ = v_v_2469_;
v_isShared_2515_ = v_isSharedCheck_2526_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_ignored_2512_);
lean_inc(v_occurs_2511_);
lean_inc(v_elimStack_2510_);
lean_inc(v_elimEqs_2509_);
lean_inc(v_diseqSplits_2508_);
lean_inc(v_conflict_x3f_2507_);
lean_inc(v_assignment_2505_);
lean_inc(v_diseqs_2504_);
lean_inc(v_uppers_2503_);
lean_inc(v_lowers_2502_);
lean_inc(v_varMap_2501_);
lean_inc(v_vars_2500_);
lean_inc(v_negFn_2499_);
lean_inc(v_subFn_2498_);
lean_inc(v_homomulFn_x3f_2497_);
lean_inc(v_nsmulFn_x3f_2496_);
lean_inc(v_zsmulFn_x3f_2495_);
lean_inc(v_nsmulFn_2494_);
lean_inc(v_zsmulFn_2493_);
lean_inc(v_addFn_2492_);
lean_inc(v_ltFn_x3f_2491_);
lean_inc(v_leFn_x3f_2490_);
lean_inc(v_one_x3f_2489_);
lean_inc(v_ofNatZero_2488_);
lean_inc(v_zero_2487_);
lean_inc(v_charInst_x3f_2486_);
lean_inc(v_fieldInst_x3f_2485_);
lean_inc(v_orderedRingInst_x3f_2484_);
lean_inc(v_commRingInst_x3f_2483_);
lean_inc(v_ringInst_x3f_2482_);
lean_inc(v_noNatDivInst_x3f_2481_);
lean_inc(v_isLinearInst_x3f_2480_);
lean_inc(v_orderedAddInst_x3f_2479_);
lean_inc(v_isPreorderInst_x3f_2478_);
lean_inc(v_lawfulOrderLTInst_x3f_2477_);
lean_inc(v_ltInst_x3f_2476_);
lean_inc(v_leInst_x3f_2475_);
lean_inc(v_intModuleInst_2474_);
lean_inc(v_u_2473_);
lean_inc(v_type_2472_);
lean_inc(v_ringId_x3f_2471_);
lean_inc(v_id_2470_);
lean_dec(v_v_2469_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2526_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
lean_object* v___x_2516_; lean_object* v_xs_x27_2517_; lean_object* v___x_2518_; lean_object* v___x_2520_; 
v___x_2516_ = lean_box(0);
v_xs_x27_2517_ = lean_array_fset(v_structs_2456_, v___y_2452_, v___x_2516_);
v___x_2518_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert_spec__0(v_val_2453_, v_diseqs_2504_, v_v_2454_);
if (v_isShared_2515_ == 0)
{
lean_ctor_set(v___x_2514_, 34, v___x_2518_);
v___x_2520_ = v___x_2514_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v_id_2470_);
lean_ctor_set(v_reuseFailAlloc_2525_, 1, v_ringId_x3f_2471_);
lean_ctor_set(v_reuseFailAlloc_2525_, 2, v_type_2472_);
lean_ctor_set(v_reuseFailAlloc_2525_, 3, v_u_2473_);
lean_ctor_set(v_reuseFailAlloc_2525_, 4, v_intModuleInst_2474_);
lean_ctor_set(v_reuseFailAlloc_2525_, 5, v_leInst_x3f_2475_);
lean_ctor_set(v_reuseFailAlloc_2525_, 6, v_ltInst_x3f_2476_);
lean_ctor_set(v_reuseFailAlloc_2525_, 7, v_lawfulOrderLTInst_x3f_2477_);
lean_ctor_set(v_reuseFailAlloc_2525_, 8, v_isPreorderInst_x3f_2478_);
lean_ctor_set(v_reuseFailAlloc_2525_, 9, v_orderedAddInst_x3f_2479_);
lean_ctor_set(v_reuseFailAlloc_2525_, 10, v_isLinearInst_x3f_2480_);
lean_ctor_set(v_reuseFailAlloc_2525_, 11, v_noNatDivInst_x3f_2481_);
lean_ctor_set(v_reuseFailAlloc_2525_, 12, v_ringInst_x3f_2482_);
lean_ctor_set(v_reuseFailAlloc_2525_, 13, v_commRingInst_x3f_2483_);
lean_ctor_set(v_reuseFailAlloc_2525_, 14, v_orderedRingInst_x3f_2484_);
lean_ctor_set(v_reuseFailAlloc_2525_, 15, v_fieldInst_x3f_2485_);
lean_ctor_set(v_reuseFailAlloc_2525_, 16, v_charInst_x3f_2486_);
lean_ctor_set(v_reuseFailAlloc_2525_, 17, v_zero_2487_);
lean_ctor_set(v_reuseFailAlloc_2525_, 18, v_ofNatZero_2488_);
lean_ctor_set(v_reuseFailAlloc_2525_, 19, v_one_x3f_2489_);
lean_ctor_set(v_reuseFailAlloc_2525_, 20, v_leFn_x3f_2490_);
lean_ctor_set(v_reuseFailAlloc_2525_, 21, v_ltFn_x3f_2491_);
lean_ctor_set(v_reuseFailAlloc_2525_, 22, v_addFn_2492_);
lean_ctor_set(v_reuseFailAlloc_2525_, 23, v_zsmulFn_2493_);
lean_ctor_set(v_reuseFailAlloc_2525_, 24, v_nsmulFn_2494_);
lean_ctor_set(v_reuseFailAlloc_2525_, 25, v_zsmulFn_x3f_2495_);
lean_ctor_set(v_reuseFailAlloc_2525_, 26, v_nsmulFn_x3f_2496_);
lean_ctor_set(v_reuseFailAlloc_2525_, 27, v_homomulFn_x3f_2497_);
lean_ctor_set(v_reuseFailAlloc_2525_, 28, v_subFn_2498_);
lean_ctor_set(v_reuseFailAlloc_2525_, 29, v_negFn_2499_);
lean_ctor_set(v_reuseFailAlloc_2525_, 30, v_vars_2500_);
lean_ctor_set(v_reuseFailAlloc_2525_, 31, v_varMap_2501_);
lean_ctor_set(v_reuseFailAlloc_2525_, 32, v_lowers_2502_);
lean_ctor_set(v_reuseFailAlloc_2525_, 33, v_uppers_2503_);
lean_ctor_set(v_reuseFailAlloc_2525_, 34, v___x_2518_);
lean_ctor_set(v_reuseFailAlloc_2525_, 35, v_assignment_2505_);
lean_ctor_set(v_reuseFailAlloc_2525_, 36, v_conflict_x3f_2507_);
lean_ctor_set(v_reuseFailAlloc_2525_, 37, v_diseqSplits_2508_);
lean_ctor_set(v_reuseFailAlloc_2525_, 38, v_elimEqs_2509_);
lean_ctor_set(v_reuseFailAlloc_2525_, 39, v_elimStack_2510_);
lean_ctor_set(v_reuseFailAlloc_2525_, 40, v_occurs_2511_);
lean_ctor_set(v_reuseFailAlloc_2525_, 41, v_ignored_2512_);
lean_ctor_set_uint8(v_reuseFailAlloc_2525_, sizeof(void*)*42, v_caseSplits_2506_);
v___x_2520_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
lean_object* v___x_2521_; lean_object* v___x_2523_; 
v___x_2521_ = lean_array_fset(v_xs_x27_2517_, v___y_2452_, v___x_2520_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 0, v___x_2521_);
v___x_2523_ = v___x_2467_;
goto v_reusejp_2522_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v_typeIdOf_2457_);
lean_ctor_set(v_reuseFailAlloc_2524_, 2, v_exprToStructId_2458_);
lean_ctor_set(v_reuseFailAlloc_2524_, 3, v_exprToStructIdEntries_2459_);
lean_ctor_set(v_reuseFailAlloc_2524_, 4, v_forbiddenNatModules_2460_);
lean_ctor_set(v_reuseFailAlloc_2524_, 5, v_natStructs_2461_);
lean_ctor_set(v_reuseFailAlloc_2524_, 6, v_natTypeIdOf_2462_);
lean_ctor_set(v_reuseFailAlloc_2524_, 7, v_exprToNatStructId_2463_);
v___x_2523_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2522_;
}
v_reusejp_2522_:
{
return v___x_2523_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0___boxed(lean_object* v___y_2536_, lean_object* v_val_2537_, lean_object* v_v_2538_, lean_object* v_s_2539_){
_start:
{
lean_object* v_res_2540_; 
v_res_2540_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0(v___y_2536_, v_val_2537_, v_v_2538_, v_s_2539_);
lean_dec(v_v_2538_);
lean_dec(v___y_2536_);
return v_res_2540_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2(void){
_start:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2546_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1));
v___x_2547_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_2548_ = l_Lean_Name_append(v___x_2547_, v___x_2546_);
return v___x_2548_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5(void){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2555_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_2556_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_2557_ = l_Lean_Name_append(v___x_2556_, v___x_2555_);
return v___x_2557_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7(void){
_start:
{
lean_object* v_cls_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; 
v_cls_2562_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_2563_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_2564_ = l_Lean_Name_append(v___x_2563_, v_cls_2562_);
return v___x_2564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(lean_object* v_c_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_){
_start:
{
lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2623_; lean_object* v_toCold_2627_; lean_object* v_options_2628_; lean_object* v_inheritedTraceOptions_2629_; uint8_t v_hasTrace_2630_; lean_object* v___y_2632_; lean_object* v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; 
v_toCold_2627_ = lean_ctor_get(v_a_2575_, 0);
v_options_2628_ = lean_ctor_get(v_toCold_2627_, 2);
v_inheritedTraceOptions_2629_ = lean_ctor_get(v_toCold_2627_, 11);
v_hasTrace_2630_ = lean_ctor_get_uint8(v_options_2628_, sizeof(void*)*1);
if (v_hasTrace_2630_ == 0)
{
v___y_2632_ = v_a_2566_;
v___y_2633_ = v_a_2567_;
v___y_2634_ = v_a_2568_;
v___y_2635_ = v_a_2569_;
v___y_2636_ = v_a_2570_;
v___y_2637_ = v_a_2571_;
v___y_2638_ = v_a_2572_;
v___y_2639_ = v_a_2573_;
v___y_2640_ = v_a_2574_;
v___y_2641_ = v_a_2575_;
v___y_2642_ = v_a_2576_;
goto v___jp_2631_;
}
else
{
lean_object* v_cls_2678_; lean_object* v___x_2679_; uint8_t v___x_2680_; 
v_cls_2678_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_2679_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7);
v___x_2680_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2629_, v_options_2628_, v___x_2679_);
if (v___x_2680_ == 0)
{
v___y_2632_ = v_a_2566_;
v___y_2633_ = v_a_2567_;
v___y_2634_ = v_a_2568_;
v___y_2635_ = v_a_2569_;
v___y_2636_ = v_a_2570_;
v___y_2637_ = v_a_2571_;
v___y_2638_ = v_a_2572_;
v___y_2639_ = v_a_2573_;
v___y_2640_ = v_a_2574_;
v___y_2641_ = v_a_2575_;
v___y_2642_ = v_a_2576_;
goto v___jp_2631_;
}
else
{
lean_object* v___y_2681_; uint8_t v___y_2682_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_c_2565_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v___y_2681_ = _res.v0;
v___y_2682_ = _res.v1;
}
if (v___y_2682_ == 0)
{
lean_object* v___x_2683_; lean_object* v___y_2684_; uint8_t v___y_2685_; 
v___x_2683_ = l_Lean_MessageData_ofExpr(v___y_2681_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_2678_, v___x_2683_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v___y_2684_ = _res.v0;
v___y_2685_ = _res.v1;
}
if (v___y_2685_ == 0)
{
lean_dec(v___y_2684_);
v___y_2632_ = v_a_2566_;
v___y_2633_ = v_a_2567_;
v___y_2634_ = v_a_2568_;
v___y_2635_ = v_a_2569_;
v___y_2636_ = v_a_2570_;
v___y_2637_ = v_a_2571_;
v___y_2638_ = v_a_2572_;
v___y_2639_ = v_a_2573_;
v___y_2640_ = v_a_2574_;
v___y_2641_ = v_a_2575_;
v___y_2642_ = v_a_2576_;
goto v___jp_2631_;
}
else
{
lean_dec_ref(v_c_2565_);
struct lean_results_1 _res = {v___y_2684_, v___y_2685_};
return _res;
}
}
else
{
uint8_t v_tag_2686_; 
lean_dec_ref(v_c_2565_);
v_tag_2686_ = 1;
struct lean_results_1 _res = {v___y_2681_, v_tag_2686_};
return _res;
}
}
}
v___jp_2578_:
{
lean_object* v___f_2595_; lean_object* v___y_2596_; uint8_t v___y_2597_; 
lean_inc(v___y_2584_);
v___f_2595_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2595_, 0, v___y_2584_);
lean_closure_set(v___f_2595_, 1, v___y_2580_);
lean_closure_set(v___f_2595_, 2, v___y_2579_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_updateOccs(v___y_2581_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_);
v___y_2596_ = _res.v0;
v___y_2597_ = _res.v1;
}
if (v___y_2597_ == 0)
{
lean_object* v___x_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
lean_dec(v___y_2596_);
v___x_2598_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2598_, v___f_2595_, v___y_2585_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
lean_object* v___y_2601_; uint8_t v___y_2602_; 
lean_dec(v___y_2599_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_);
v___y_2601_ = _res.v0;
v___y_2602_ = _res.v1;
}
if (v___y_2602_ == 0)
{
uint8_t v___x_2603_; uint8_t v___x_2604_; uint8_t v___x_2605_; 
v___x_2603_ = 0;
v___x_2604_ = lean_unbox(v___y_2601_);
lean_dec(v___y_2601_);
v___x_2605_ = l_Lean_instBEqLBool_beq(v___x_2604_, v___x_2603_);
if (v___x_2605_ == 0)
{
lean_object* v___x_2606_; uint8_t v_tag_2607_; 
lean_dec(v___y_2582_);
v___x_2606_ = lean_box(0);
v_tag_2607_ = 0;
struct lean_results_1 _res = {v___x_2606_, v_tag_2607_};
return _res;
}
else
{
return l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v___y_2582_, v___y_2584_, v___y_2585_);
}
}
else
{
uint8_t v_tag_2610_; 
lean_dec(v___y_2582_);
v_tag_2610_ = 1;
struct lean_results_1 _res = {v___y_2601_, v_tag_2610_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2583_);
lean_dec(v___y_2582_);
struct lean_results_1 _res = {v___y_2599_, v___y_2600_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2595_);
lean_dec_ref(v___y_2583_);
lean_dec(v___y_2582_);
struct lean_results_1 _res = {v___y_2596_, v___y_2597_};
return _res;
}
}
v___jp_2611_:
{
lean_object* v___x_2624_; 
v___x_2624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2624_, 0, v___y_2612_);
return l_Lean_Meta_Grind_Arith_Linear_setInconsistent(v___x_2624_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
}
v___jp_2631_:
{
lean_object* v___y_2643_; uint8_t v___y_2644_; 
lean_inc_ref(v___y_2641_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applySubsts_x3f(v_c_2565_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v___y_2643_ = _res.v0;
v___y_2644_ = _res.v1;
}
if (v___y_2644_ == 0)
{
if (lean_obj_tag(v___y_2643_) == 1)
{
lean_object* v_val_2645_; lean_object* v_p_2646_; 
v_val_2645_ = lean_ctor_get(v___y_2643_, 0);
lean_inc(v_val_2645_);
lean_dec_ref_known(v___y_2643_, 1);
v_p_2646_ = lean_ctor_get(v_val_2645_, 0);
if (!lean_is_scalar(v_p_2646_))
{
lean_object* v_toCold_2660_; lean_object* v_options_2661_; uint8_t v_hasTrace_2662_; 
lean_inc_ref(v_p_2646_);
v_toCold_2660_ = lean_ctor_get(v___y_2641_, 0);
v_options_2661_ = lean_ctor_get(v_toCold_2660_, 2);
v_hasTrace_2662_ = lean_ctor_get_uint8(v_options_2661_, sizeof(void*)*1);
if (v_hasTrace_2662_ == 0)
{
lean_object* v_v_2663_; 
v_v_2663_ = lean_ctor_get(v_p_2646_, 1);
lean_inc_n(v_v_2663_, 2);
lean_inc(v_val_2645_);
v___y_2579_ = v_v_2663_;
v___y_2580_ = v_val_2645_;
v___y_2581_ = v_p_2646_;
v___y_2582_ = v_v_2663_;
v___y_2583_ = v_val_2645_;
v___y_2584_ = v___y_2632_;
v___y_2585_ = v___y_2633_;
v___y_2586_ = v___y_2634_;
v___y_2587_ = v___y_2635_;
v___y_2588_ = v___y_2636_;
v___y_2589_ = v___y_2637_;
v___y_2590_ = v___y_2638_;
v___y_2591_ = v___y_2639_;
v___y_2592_ = v___y_2640_;
v___y_2593_ = v___y_2641_;
v___y_2594_ = v___y_2642_;
goto v___jp_2578_;
}
else
{
lean_object* v_v_2664_; lean_object* v_inheritedTraceOptions_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; uint8_t v___x_2668_; 
v_v_2664_ = lean_ctor_get(v_p_2646_, 1);
lean_inc(v_v_2664_);
v_inheritedTraceOptions_2665_ = lean_ctor_get(v_toCold_2660_, 11);
v___x_2666_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_2667_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5);
v___x_2668_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2665_, v_options_2661_, v___x_2667_);
if (v___x_2668_ == 0)
{
lean_inc(v_val_2645_);
lean_inc(v_v_2664_);
v___y_2579_ = v_v_2664_;
v___y_2580_ = v_val_2645_;
v___y_2581_ = v_p_2646_;
v___y_2582_ = v_v_2664_;
v___y_2583_ = v_val_2645_;
v___y_2584_ = v___y_2632_;
v___y_2585_ = v___y_2633_;
v___y_2586_ = v___y_2634_;
v___y_2587_ = v___y_2635_;
v___y_2588_ = v___y_2636_;
v___y_2589_ = v___y_2637_;
v___y_2590_ = v___y_2638_;
v___y_2591_ = v___y_2639_;
v___y_2592_ = v___y_2640_;
v___y_2593_ = v___y_2641_;
v___y_2594_ = v___y_2642_;
goto v___jp_2578_;
}
else
{
lean_object* v___y_2669_; uint8_t v___y_2670_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_val_2645_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
lean_object* v___x_2671_; lean_object* v___y_2672_; uint8_t v___y_2673_; 
v___x_2671_ = l_Lean_MessageData_ofExpr(v___y_2669_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_2666_, v___x_2671_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v___y_2672_ = _res.v0;
v___y_2673_ = _res.v1;
}
if (v___y_2673_ == 0)
{
lean_dec(v___y_2672_);
lean_inc(v_val_2645_);
lean_inc(v_v_2664_);
v___y_2579_ = v_v_2664_;
v___y_2580_ = v_val_2645_;
v___y_2581_ = v_p_2646_;
v___y_2582_ = v_v_2664_;
v___y_2583_ = v_val_2645_;
v___y_2584_ = v___y_2632_;
v___y_2585_ = v___y_2633_;
v___y_2586_ = v___y_2634_;
v___y_2587_ = v___y_2635_;
v___y_2588_ = v___y_2636_;
v___y_2589_ = v___y_2637_;
v___y_2590_ = v___y_2638_;
v___y_2591_ = v___y_2639_;
v___y_2592_ = v___y_2640_;
v___y_2593_ = v___y_2641_;
v___y_2594_ = v___y_2642_;
goto v___jp_2578_;
}
else
{
lean_dec(v_v_2664_);
lean_dec_ref_known(v_p_2646_, 3);
lean_dec(v_val_2645_);
struct lean_results_1 _res = {v___y_2672_, v___y_2673_};
return _res;
}
}
else
{
uint8_t v_tag_2674_; 
lean_dec(v_v_2664_);
lean_dec_ref_known(v_p_2646_, 3);
lean_dec(v_val_2645_);
v_tag_2674_ = 1;
struct lean_results_1 _res = {v___y_2669_, v_tag_2674_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_2647_; lean_object* v_options_2648_; uint8_t v_hasTrace_2649_; 
v_toCold_2647_ = lean_ctor_get(v___y_2641_, 0);
v_options_2648_ = lean_ctor_get(v_toCold_2647_, 2);
v_hasTrace_2649_ = lean_ctor_get_uint8(v_options_2648_, sizeof(void*)*1);
if (v_hasTrace_2649_ == 0)
{
v___y_2612_ = v_val_2645_;
v___y_2613_ = v___y_2632_;
v___y_2614_ = v___y_2633_;
v___y_2615_ = v___y_2634_;
v___y_2616_ = v___y_2635_;
v___y_2617_ = v___y_2636_;
v___y_2618_ = v___y_2637_;
v___y_2619_ = v___y_2638_;
v___y_2620_ = v___y_2639_;
v___y_2621_ = v___y_2640_;
v___y_2622_ = v___y_2641_;
v___y_2623_ = v___y_2642_;
goto v___jp_2611_;
}
else
{
lean_object* v_inheritedTraceOptions_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; uint8_t v___x_2653_; 
v_inheritedTraceOptions_2650_ = lean_ctor_get(v_toCold_2647_, 11);
v___x_2651_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__1));
v___x_2652_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__2);
v___x_2653_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2650_, v_options_2648_, v___x_2652_);
if (v___x_2653_ == 0)
{
v___y_2612_ = v_val_2645_;
v___y_2613_ = v___y_2632_;
v___y_2614_ = v___y_2633_;
v___y_2615_ = v___y_2634_;
v___y_2616_ = v___y_2635_;
v___y_2617_ = v___y_2636_;
v___y_2618_ = v___y_2637_;
v___y_2619_ = v___y_2638_;
v___y_2620_ = v___y_2639_;
v___y_2621_ = v___y_2640_;
v___y_2622_ = v___y_2641_;
v___y_2623_ = v___y_2642_;
goto v___jp_2611_;
}
else
{
lean_object* v___y_2654_; uint8_t v___y_2655_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f_spec__0(v_val_2645_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v___y_2654_ = _res.v0;
v___y_2655_ = _res.v1;
}
if (v___y_2655_ == 0)
{
lean_object* v___x_2656_; lean_object* v___y_2657_; uint8_t v___y_2658_; 
v___x_2656_ = l_Lean_MessageData_ofExpr(v___y_2654_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_2651_, v___x_2656_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
v___y_2657_ = _res.v0;
v___y_2658_ = _res.v1;
}
if (v___y_2658_ == 0)
{
lean_dec(v___y_2657_);
v___y_2612_ = v_val_2645_;
v___y_2613_ = v___y_2632_;
v___y_2614_ = v___y_2633_;
v___y_2615_ = v___y_2634_;
v___y_2616_ = v___y_2635_;
v___y_2617_ = v___y_2636_;
v___y_2618_ = v___y_2637_;
v___y_2619_ = v___y_2638_;
v___y_2620_ = v___y_2639_;
v___y_2621_ = v___y_2640_;
v___y_2622_ = v___y_2641_;
v___y_2623_ = v___y_2642_;
goto v___jp_2611_;
}
else
{
lean_dec(v_val_2645_);
struct lean_results_1 _res = {v___y_2657_, v___y_2658_};
return _res;
}
}
else
{
uint8_t v_tag_2659_; 
lean_dec(v_val_2645_);
v_tag_2659_ = 1;
struct lean_results_1 _res = {v___y_2654_, v_tag_2659_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2675_; uint8_t v_tag_2676_; 
lean_dec(v___y_2643_);
v___x_2675_ = lean_box(0);
v_tag_2676_ = 0;
struct lean_results_1 _res = {v___x_2675_, v_tag_2676_};
return _res;
}
}
else
{
uint8_t v_tag_2677_; 
v_tag_2677_ = 1;
struct lean_results_1 _res = {v___y_2643_, v_tag_2677_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___boxed(lean_object* v_c_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_){
_start:
{
lean_object* v_res_2700_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v_c_2687_, v_a_2688_, v_a_2689_, v_a_2690_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_, v_a_2695_, v_a_2696_, v_a_2697_, v_a_2698_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v_a_2698_);
lean_dec_ref(v_a_2697_);
lean_dec(v_a_2696_);
lean_dec_ref(v_a_2695_);
lean_dec(v_a_2694_);
lean_dec_ref(v_a_2693_);
lean_dec(v_a_2692_);
lean_dec_ref(v_a_2691_);
lean_dec(v_a_2690_);
lean_dec(v_a_2689_);
lean_dec(v_a_2688_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_2701_, lean_object* v_as_2702_, size_t v_sz_2703_, size_t v_i_2704_, lean_object* v_b_2705_){
_start:
{
uint8_t v___x_2706_; 
v___x_2706_ = lean_usize_dec_lt(v_i_2704_, v_sz_2703_);
if (v___x_2706_ == 0)
{
return v_b_2705_;
}
else
{
lean_object* v_snd_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2740_; 
v_snd_2707_ = lean_ctor_get(v_b_2705_, 1);
v_isSharedCheck_2740_ = !lean_is_exclusive(v_b_2705_);
if (v_isSharedCheck_2740_ == 0)
{
lean_object* v_unused_2741_; 
v_unused_2741_ = lean_ctor_get(v_b_2705_, 0);
lean_dec(v_unused_2741_);
v___x_2709_ = v_b_2705_;
v_isShared_2710_ = v_isSharedCheck_2740_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_snd_2707_);
lean_dec(v_b_2705_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2740_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v_fst_2711_; lean_object* v_snd_2712_; lean_object* v___x_2714_; uint8_t v_isShared_2715_; uint8_t v_isSharedCheck_2739_; 
v_fst_2711_ = lean_ctor_get(v_snd_2707_, 0);
v_snd_2712_ = lean_ctor_get(v_snd_2707_, 1);
v_isSharedCheck_2739_ = !lean_is_exclusive(v_snd_2707_);
if (v_isSharedCheck_2739_ == 0)
{
v___x_2714_ = v_snd_2707_;
v_isShared_2715_ = v_isSharedCheck_2739_;
goto v_resetjp_2713_;
}
else
{
lean_inc(v_snd_2712_);
lean_inc(v_fst_2711_);
lean_dec(v_snd_2707_);
v___x_2714_ = lean_box(0);
v_isShared_2715_ = v_isSharedCheck_2739_;
goto v_resetjp_2713_;
}
v_resetjp_2713_:
{
lean_object* v_a_2716_; lean_object* v_p_2717_; lean_object* v___x_2718_; lean_object* v_a_2720_; lean_object* v_b_2727_; lean_object* v___x_2728_; uint8_t v___x_2729_; 
v_a_2716_ = lean_array_uget_borrowed(v_as_2702_, v_i_2704_);
v_p_2717_ = lean_ctor_get(v_a_2716_, 0);
v___x_2718_ = lean_box(0);
v_b_2727_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2717_, v_x_2701_);
v___x_2728_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2729_ = lean_int_dec_eq(v_b_2727_, v___x_2728_);
if (v___x_2729_ == 0)
{
lean_object* v___x_2731_; 
lean_inc(v_a_2716_);
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 1, v_a_2716_);
lean_ctor_set(v___x_2709_, 0, v_b_2727_);
v___x_2731_ = v___x_2709_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_b_2727_);
lean_ctor_set(v_reuseFailAlloc_2734_, 1, v_a_2716_);
v___x_2731_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
lean_object* v_todo_2732_; lean_object* v___x_2733_; 
v_todo_2732_ = lean_array_push(v_snd_2712_, v___x_2731_);
v___x_2733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2733_, 0, v_fst_2711_);
lean_ctor_set(v___x_2733_, 1, v_todo_2732_);
v_a_2720_ = v___x_2733_;
goto v___jp_2719_;
}
}
else
{
lean_object* v_cs_x27_2735_; lean_object* v___x_2737_; 
lean_dec(v_b_2727_);
lean_inc(v_a_2716_);
v_cs_x27_2735_ = l_Lean_PersistentArray_push___redArg(v_fst_2711_, v_a_2716_);
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 1, v_snd_2712_);
lean_ctor_set(v___x_2709_, 0, v_cs_x27_2735_);
v___x_2737_ = v___x_2709_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v_cs_x27_2735_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_snd_2712_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
v_a_2720_ = v___x_2737_;
goto v___jp_2719_;
}
}
v___jp_2719_:
{
lean_object* v___x_2722_; 
if (v_isShared_2715_ == 0)
{
lean_ctor_set(v___x_2714_, 1, v_a_2720_);
lean_ctor_set(v___x_2714_, 0, v___x_2718_);
v___x_2722_ = v___x_2714_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v___x_2718_);
lean_ctor_set(v_reuseFailAlloc_2726_, 1, v_a_2720_);
v___x_2722_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
size_t v___x_2723_; size_t v___x_2724_; 
v___x_2723_ = ((size_t)1ULL);
v___x_2724_ = lean_usize_add(v_i_2704_, v___x_2723_);
v_i_2704_ = v___x_2724_;
v_b_2705_ = v___x_2722_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_x_2742_, lean_object* v_as_2743_, lean_object* v_sz_2744_, lean_object* v_i_2745_, lean_object* v_b_2746_){
_start:
{
size_t v_sz_boxed_2747_; size_t v_i_boxed_2748_; lean_object* v_res_2749_; 
v_sz_boxed_2747_ = lean_unbox_usize(v_sz_2744_);
lean_dec(v_sz_2744_);
v_i_boxed_2748_ = lean_unbox_usize(v_i_2745_);
lean_dec(v_i_2745_);
v_res_2749_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(v_x_2742_, v_as_2743_, v_sz_boxed_2747_, v_i_boxed_2748_, v_b_2746_);
lean_dec_ref(v_as_2743_);
lean_dec(v_x_2742_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(lean_object* v_x_2750_, lean_object* v_as_2751_, size_t v_sz_2752_, size_t v_i_2753_, lean_object* v_b_2754_){
_start:
{
uint8_t v___x_2755_; 
v___x_2755_ = lean_usize_dec_lt(v_i_2753_, v_sz_2752_);
if (v___x_2755_ == 0)
{
return v_b_2754_;
}
else
{
lean_object* v_snd_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2789_; 
v_snd_2756_ = lean_ctor_get(v_b_2754_, 1);
v_isSharedCheck_2789_ = !lean_is_exclusive(v_b_2754_);
if (v_isSharedCheck_2789_ == 0)
{
lean_object* v_unused_2790_; 
v_unused_2790_ = lean_ctor_get(v_b_2754_, 0);
lean_dec(v_unused_2790_);
v___x_2758_ = v_b_2754_;
v_isShared_2759_ = v_isSharedCheck_2789_;
goto v_resetjp_2757_;
}
else
{
lean_inc(v_snd_2756_);
lean_dec(v_b_2754_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2789_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v_fst_2760_; lean_object* v_snd_2761_; lean_object* v___x_2763_; uint8_t v_isShared_2764_; uint8_t v_isSharedCheck_2788_; 
v_fst_2760_ = lean_ctor_get(v_snd_2756_, 0);
v_snd_2761_ = lean_ctor_get(v_snd_2756_, 1);
v_isSharedCheck_2788_ = !lean_is_exclusive(v_snd_2756_);
if (v_isSharedCheck_2788_ == 0)
{
v___x_2763_ = v_snd_2756_;
v_isShared_2764_ = v_isSharedCheck_2788_;
goto v_resetjp_2762_;
}
else
{
lean_inc(v_snd_2761_);
lean_inc(v_fst_2760_);
lean_dec(v_snd_2756_);
v___x_2763_ = lean_box(0);
v_isShared_2764_ = v_isSharedCheck_2788_;
goto v_resetjp_2762_;
}
v_resetjp_2762_:
{
lean_object* v_a_2765_; lean_object* v_p_2766_; lean_object* v___x_2767_; lean_object* v_a_2769_; lean_object* v_b_2776_; lean_object* v___x_2777_; uint8_t v___x_2778_; 
v_a_2765_ = lean_array_uget_borrowed(v_as_2751_, v_i_2753_);
v_p_2766_ = lean_ctor_get(v_a_2765_, 0);
v___x_2767_ = lean_box(0);
v_b_2776_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2766_, v_x_2750_);
v___x_2777_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2778_ = lean_int_dec_eq(v_b_2776_, v___x_2777_);
if (v___x_2778_ == 0)
{
lean_object* v___x_2780_; 
lean_inc(v_a_2765_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 1, v_a_2765_);
lean_ctor_set(v___x_2758_, 0, v_b_2776_);
v___x_2780_ = v___x_2758_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v_b_2776_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_a_2765_);
v___x_2780_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v_todo_2781_; lean_object* v___x_2782_; 
v_todo_2781_ = lean_array_push(v_snd_2761_, v___x_2780_);
v___x_2782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2782_, 0, v_fst_2760_);
lean_ctor_set(v___x_2782_, 1, v_todo_2781_);
v_a_2769_ = v___x_2782_;
goto v___jp_2768_;
}
}
else
{
lean_object* v_cs_x27_2784_; lean_object* v___x_2786_; 
lean_dec(v_b_2776_);
lean_inc(v_a_2765_);
v_cs_x27_2784_ = l_Lean_PersistentArray_push___redArg(v_fst_2760_, v_a_2765_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 1, v_snd_2761_);
lean_ctor_set(v___x_2758_, 0, v_cs_x27_2784_);
v___x_2786_ = v___x_2758_;
goto v_reusejp_2785_;
}
else
{
lean_object* v_reuseFailAlloc_2787_; 
v_reuseFailAlloc_2787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2787_, 0, v_cs_x27_2784_);
lean_ctor_set(v_reuseFailAlloc_2787_, 1, v_snd_2761_);
v___x_2786_ = v_reuseFailAlloc_2787_;
goto v_reusejp_2785_;
}
v_reusejp_2785_:
{
v_a_2769_ = v___x_2786_;
goto v___jp_2768_;
}
}
v___jp_2768_:
{
lean_object* v___x_2771_; 
if (v_isShared_2764_ == 0)
{
lean_ctor_set(v___x_2763_, 1, v_a_2769_);
lean_ctor_set(v___x_2763_, 0, v___x_2767_);
v___x_2771_ = v___x_2763_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v___x_2767_);
lean_ctor_set(v_reuseFailAlloc_2775_, 1, v_a_2769_);
v___x_2771_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
size_t v___x_2772_; size_t v___x_2773_; lean_object* v___x_2774_; 
v___x_2772_ = ((size_t)1ULL);
v___x_2773_ = lean_usize_add(v_i_2753_, v___x_2772_);
v___x_2774_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2_spec__5(v_x_2750_, v_as_2751_, v_sz_2752_, v___x_2773_, v___x_2771_);
return v___x_2774_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2___boxed(lean_object* v_x_2791_, lean_object* v_as_2792_, lean_object* v_sz_2793_, lean_object* v_i_2794_, lean_object* v_b_2795_){
_start:
{
size_t v_sz_boxed_2796_; size_t v_i_boxed_2797_; lean_object* v_res_2798_; 
v_sz_boxed_2796_ = lean_unbox_usize(v_sz_2793_);
lean_dec(v_sz_2793_);
v_i_boxed_2797_ = lean_unbox_usize(v_i_2794_);
lean_dec(v_i_2794_);
v_res_2798_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(v_x_2791_, v_as_2792_, v_sz_boxed_2796_, v_i_boxed_2797_, v_b_2795_);
lean_dec_ref(v_as_2792_);
lean_dec(v_x_2791_);
return v_res_2798_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_x_2799_, lean_object* v_as_2800_, size_t v_sz_2801_, size_t v_i_2802_, lean_object* v_b_2803_){
_start:
{
uint8_t v___x_2804_; 
v___x_2804_ = lean_usize_dec_lt(v_i_2802_, v_sz_2801_);
if (v___x_2804_ == 0)
{
return v_b_2803_;
}
else
{
lean_object* v_snd_2805_; lean_object* v___x_2807_; uint8_t v_isShared_2808_; uint8_t v_isSharedCheck_2838_; 
v_snd_2805_ = lean_ctor_get(v_b_2803_, 1);
v_isSharedCheck_2838_ = !lean_is_exclusive(v_b_2803_);
if (v_isSharedCheck_2838_ == 0)
{
lean_object* v_unused_2839_; 
v_unused_2839_ = lean_ctor_get(v_b_2803_, 0);
lean_dec(v_unused_2839_);
v___x_2807_ = v_b_2803_;
v_isShared_2808_ = v_isSharedCheck_2838_;
goto v_resetjp_2806_;
}
else
{
lean_inc(v_snd_2805_);
lean_dec(v_b_2803_);
v___x_2807_ = lean_box(0);
v_isShared_2808_ = v_isSharedCheck_2838_;
goto v_resetjp_2806_;
}
v_resetjp_2806_:
{
lean_object* v_fst_2809_; lean_object* v_snd_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2837_; 
v_fst_2809_ = lean_ctor_get(v_snd_2805_, 0);
v_snd_2810_ = lean_ctor_get(v_snd_2805_, 1);
v_isSharedCheck_2837_ = !lean_is_exclusive(v_snd_2805_);
if (v_isSharedCheck_2837_ == 0)
{
v___x_2812_ = v_snd_2805_;
v_isShared_2813_ = v_isSharedCheck_2837_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_snd_2810_);
lean_inc(v_fst_2809_);
lean_dec(v_snd_2805_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2837_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
lean_object* v_a_2814_; lean_object* v_p_2815_; lean_object* v___x_2816_; lean_object* v_a_2818_; lean_object* v_b_2825_; lean_object* v___x_2826_; uint8_t v___x_2827_; 
v_a_2814_ = lean_array_uget_borrowed(v_as_2800_, v_i_2802_);
v_p_2815_ = lean_ctor_get(v_a_2814_, 0);
v___x_2816_ = lean_box(0);
v_b_2825_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2815_, v_x_2799_);
v___x_2826_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2827_ = lean_int_dec_eq(v_b_2825_, v___x_2826_);
if (v___x_2827_ == 0)
{
lean_object* v___x_2829_; 
lean_inc(v_a_2814_);
if (v_isShared_2808_ == 0)
{
lean_ctor_set(v___x_2807_, 1, v_a_2814_);
lean_ctor_set(v___x_2807_, 0, v_b_2825_);
v___x_2829_ = v___x_2807_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_b_2825_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v_a_2814_);
v___x_2829_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
lean_object* v_todo_2830_; lean_object* v___x_2831_; 
v_todo_2830_ = lean_array_push(v_snd_2810_, v___x_2829_);
v___x_2831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2831_, 0, v_fst_2809_);
lean_ctor_set(v___x_2831_, 1, v_todo_2830_);
v_a_2818_ = v___x_2831_;
goto v___jp_2817_;
}
}
else
{
lean_object* v_cs_x27_2833_; lean_object* v___x_2835_; 
lean_dec(v_b_2825_);
lean_inc(v_a_2814_);
v_cs_x27_2833_ = l_Lean_PersistentArray_push___redArg(v_fst_2809_, v_a_2814_);
if (v_isShared_2808_ == 0)
{
lean_ctor_set(v___x_2807_, 1, v_snd_2810_);
lean_ctor_set(v___x_2807_, 0, v_cs_x27_2833_);
v___x_2835_ = v___x_2807_;
goto v_reusejp_2834_;
}
else
{
lean_object* v_reuseFailAlloc_2836_; 
v_reuseFailAlloc_2836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2836_, 0, v_cs_x27_2833_);
lean_ctor_set(v_reuseFailAlloc_2836_, 1, v_snd_2810_);
v___x_2835_ = v_reuseFailAlloc_2836_;
goto v_reusejp_2834_;
}
v_reusejp_2834_:
{
v_a_2818_ = v___x_2835_;
goto v___jp_2817_;
}
}
v___jp_2817_:
{
lean_object* v___x_2820_; 
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 1, v_a_2818_);
lean_ctor_set(v___x_2812_, 0, v___x_2816_);
v___x_2820_ = v___x_2812_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v___x_2816_);
lean_ctor_set(v_reuseFailAlloc_2824_, 1, v_a_2818_);
v___x_2820_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
size_t v___x_2821_; size_t v___x_2822_; 
v___x_2821_ = ((size_t)1ULL);
v___x_2822_ = lean_usize_add(v_i_2802_, v___x_2821_);
v_i_2802_ = v___x_2822_;
v_b_2803_ = v___x_2820_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_x_2840_, lean_object* v_as_2841_, lean_object* v_sz_2842_, lean_object* v_i_2843_, lean_object* v_b_2844_){
_start:
{
size_t v_sz_boxed_2845_; size_t v_i_boxed_2846_; lean_object* v_res_2847_; 
v_sz_boxed_2845_ = lean_unbox_usize(v_sz_2842_);
lean_dec(v_sz_2842_);
v_i_boxed_2846_ = lean_unbox_usize(v_i_2843_);
lean_dec(v_i_2843_);
v_res_2847_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_2840_, v_as_2841_, v_sz_boxed_2845_, v_i_boxed_2846_, v_b_2844_);
lean_dec_ref(v_as_2841_);
lean_dec(v_x_2840_);
return v_res_2847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_2848_, lean_object* v_as_2849_, size_t v_sz_2850_, size_t v_i_2851_, lean_object* v_b_2852_){
_start:
{
uint8_t v___x_2853_; 
v___x_2853_ = lean_usize_dec_lt(v_i_2851_, v_sz_2850_);
if (v___x_2853_ == 0)
{
return v_b_2852_;
}
else
{
lean_object* v_snd_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2887_; 
v_snd_2854_ = lean_ctor_get(v_b_2852_, 1);
v_isSharedCheck_2887_ = !lean_is_exclusive(v_b_2852_);
if (v_isSharedCheck_2887_ == 0)
{
lean_object* v_unused_2888_; 
v_unused_2888_ = lean_ctor_get(v_b_2852_, 0);
lean_dec(v_unused_2888_);
v___x_2856_ = v_b_2852_;
v_isShared_2857_ = v_isSharedCheck_2887_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_snd_2854_);
lean_dec(v_b_2852_);
v___x_2856_ = lean_box(0);
v_isShared_2857_ = v_isSharedCheck_2887_;
goto v_resetjp_2855_;
}
v_resetjp_2855_:
{
lean_object* v_fst_2858_; lean_object* v_snd_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2886_; 
v_fst_2858_ = lean_ctor_get(v_snd_2854_, 0);
v_snd_2859_ = lean_ctor_get(v_snd_2854_, 1);
v_isSharedCheck_2886_ = !lean_is_exclusive(v_snd_2854_);
if (v_isSharedCheck_2886_ == 0)
{
v___x_2861_ = v_snd_2854_;
v_isShared_2862_ = v_isSharedCheck_2886_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_snd_2859_);
lean_inc(v_fst_2858_);
lean_dec(v_snd_2854_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2886_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v_a_2863_; lean_object* v_p_2864_; lean_object* v___x_2865_; lean_object* v_a_2867_; lean_object* v_b_2874_; lean_object* v___x_2875_; uint8_t v___x_2876_; 
v_a_2863_ = lean_array_uget_borrowed(v_as_2849_, v_i_2851_);
v_p_2864_ = lean_ctor_get(v_a_2863_, 0);
v___x_2865_ = lean_box(0);
v_b_2874_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_2864_, v_x_2848_);
v___x_2875_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_2876_ = lean_int_dec_eq(v_b_2874_, v___x_2875_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2878_; 
lean_inc(v_a_2863_);
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 1, v_a_2863_);
lean_ctor_set(v___x_2856_, 0, v_b_2874_);
v___x_2878_ = v___x_2856_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_b_2874_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_a_2863_);
v___x_2878_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v_todo_2879_; lean_object* v___x_2880_; 
v_todo_2879_ = lean_array_push(v_snd_2859_, v___x_2878_);
v___x_2880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2880_, 0, v_fst_2858_);
lean_ctor_set(v___x_2880_, 1, v_todo_2879_);
v_a_2867_ = v___x_2880_;
goto v___jp_2866_;
}
}
else
{
lean_object* v_cs_x27_2882_; lean_object* v___x_2884_; 
lean_dec(v_b_2874_);
lean_inc(v_a_2863_);
v_cs_x27_2882_ = l_Lean_PersistentArray_push___redArg(v_fst_2858_, v_a_2863_);
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 1, v_snd_2859_);
lean_ctor_set(v___x_2856_, 0, v_cs_x27_2882_);
v___x_2884_ = v___x_2856_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2885_; 
v_reuseFailAlloc_2885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2885_, 0, v_cs_x27_2882_);
lean_ctor_set(v_reuseFailAlloc_2885_, 1, v_snd_2859_);
v___x_2884_ = v_reuseFailAlloc_2885_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
v_a_2867_ = v___x_2884_;
goto v___jp_2866_;
}
}
v___jp_2866_:
{
lean_object* v___x_2869_; 
if (v_isShared_2862_ == 0)
{
lean_ctor_set(v___x_2861_, 1, v_a_2867_);
lean_ctor_set(v___x_2861_, 0, v___x_2865_);
v___x_2869_ = v___x_2861_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v___x_2865_);
lean_ctor_set(v_reuseFailAlloc_2873_, 1, v_a_2867_);
v___x_2869_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
size_t v___x_2870_; size_t v___x_2871_; lean_object* v___x_2872_; 
v___x_2870_ = ((size_t)1ULL);
v___x_2871_ = lean_usize_add(v_i_2851_, v___x_2870_);
v___x_2872_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3_spec__4(v_x_2848_, v_as_2849_, v_sz_2850_, v___x_2871_, v___x_2869_);
return v___x_2872_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_2889_, lean_object* v_as_2890_, lean_object* v_sz_2891_, lean_object* v_i_2892_, lean_object* v_b_2893_){
_start:
{
size_t v_sz_boxed_2894_; size_t v_i_boxed_2895_; lean_object* v_res_2896_; 
v_sz_boxed_2894_ = lean_unbox_usize(v_sz_2891_);
lean_dec(v_sz_2891_);
v_i_boxed_2895_ = lean_unbox_usize(v_i_2892_);
lean_dec(v_i_2892_);
v_res_2896_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(v_x_2889_, v_as_2890_, v_sz_boxed_2894_, v_i_boxed_2895_, v_b_2893_);
lean_dec_ref(v_as_2890_);
lean_dec(v_x_2889_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(lean_object* v_init_2897_, lean_object* v_x_2898_, lean_object* v_n_2899_, lean_object* v_b_2900_){
_start:
{
if (lean_ptr_tag(v_n_2899_) == 0)
{
lean_object* v_cs_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; size_t v_sz_2904_; size_t v___x_2905_; lean_object* v___x_2906_; lean_object* v_fst_2907_; 
v_cs_2901_ = lean_ctor_get(v_n_2899_, 0);
v___x_2902_ = lean_box(0);
v___x_2903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2902_);
lean_ctor_set(v___x_2903_, 1, v_b_2900_);
v_sz_2904_ = lean_array_size(v_cs_2901_);
v___x_2905_ = ((size_t)0ULL);
v___x_2906_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(v_init_2897_, v_x_2898_, v_cs_2901_, v_sz_2904_, v___x_2905_, v___x_2903_);
v_fst_2907_ = lean_ctor_get(v___x_2906_, 0);
if (!lean_is_scalar(v_fst_2907_))
{
lean_object* v_val_2910_; 
lean_inc_ref(v_fst_2907_);
lean_dec_ref(v___x_2906_);
v_val_2910_ = lean_ctor_get(v_fst_2907_, 0);
lean_inc(v_val_2910_);
lean_dec_ref_known(v_fst_2907_, 1);
return v_val_2910_;
}
else
{
lean_object* v_snd_2908_; lean_object* v___x_2909_; 
v_snd_2908_ = lean_ctor_get(v___x_2906_, 1);
lean_inc(v_snd_2908_);
lean_dec_ref(v___x_2906_);
v___x_2909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2909_, 0, v_snd_2908_);
return v___x_2909_;
}
}
else
{
lean_object* v_vs_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; size_t v_sz_2914_; size_t v___x_2915_; lean_object* v___x_2916_; lean_object* v_fst_2917_; 
v_vs_2911_ = lean_ctor_get(v_n_2899_, 0);
v___x_2912_ = lean_box(0);
v___x_2913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2913_, 0, v___x_2912_);
lean_ctor_set(v___x_2913_, 1, v_b_2900_);
v_sz_2914_ = lean_array_size(v_vs_2911_);
v___x_2915_ = ((size_t)0ULL);
v___x_2916_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__3(v_x_2898_, v_vs_2911_, v_sz_2914_, v___x_2915_, v___x_2913_);
v_fst_2917_ = lean_ctor_get(v___x_2916_, 0);
if (!lean_is_scalar(v_fst_2917_))
{
lean_object* v_val_2920_; 
lean_inc_ref(v_fst_2917_);
lean_dec_ref(v___x_2916_);
v_val_2920_ = lean_ctor_get(v_fst_2917_, 0);
lean_inc(v_val_2920_);
lean_dec_ref_known(v_fst_2917_, 1);
return v_val_2920_;
}
else
{
lean_object* v_snd_2918_; lean_object* v___x_2919_; 
v_snd_2918_ = lean_ctor_get(v___x_2916_, 1);
lean_inc(v_snd_2918_);
lean_dec_ref(v___x_2916_);
v___x_2919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2919_, 0, v_snd_2918_);
return v___x_2919_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(lean_object* v_init_2921_, lean_object* v_x_2922_, lean_object* v_as_2923_, size_t v_sz_2924_, size_t v_i_2925_, lean_object* v_b_2926_){
_start:
{
uint8_t v___x_2927_; 
v___x_2927_ = lean_usize_dec_lt(v_i_2925_, v_sz_2924_);
if (v___x_2927_ == 0)
{
return v_b_2926_;
}
else
{
lean_object* v_snd_2928_; lean_object* v___x_2930_; uint8_t v_isShared_2931_; uint8_t v_isSharedCheck_2946_; 
v_snd_2928_ = lean_ctor_get(v_b_2926_, 1);
v_isSharedCheck_2946_ = !lean_is_exclusive(v_b_2926_);
if (v_isSharedCheck_2946_ == 0)
{
lean_object* v_unused_2947_; 
v_unused_2947_ = lean_ctor_get(v_b_2926_, 0);
lean_dec(v_unused_2947_);
v___x_2930_ = v_b_2926_;
v_isShared_2931_ = v_isSharedCheck_2946_;
goto v_resetjp_2929_;
}
else
{
lean_inc(v_snd_2928_);
lean_dec(v_b_2926_);
v___x_2930_ = lean_box(0);
v_isShared_2931_ = v_isSharedCheck_2946_;
goto v_resetjp_2929_;
}
v_resetjp_2929_:
{
lean_object* v_a_2932_; lean_object* v___x_2933_; 
v_a_2932_ = lean_array_uget_borrowed(v_as_2923_, v_i_2925_);
lean_inc(v_snd_2928_);
v___x_2933_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_2921_, v_x_2922_, v_a_2932_, v_snd_2928_);
if (lean_ptr_tag(v___x_2933_) == 0)
{
lean_object* v___x_2934_; lean_object* v___x_2936_; 
v___x_2934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2934_, 0, v___x_2933_);
if (v_isShared_2931_ == 0)
{
lean_ctor_set(v___x_2930_, 0, v___x_2934_);
v___x_2936_ = v___x_2930_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v___x_2934_);
lean_ctor_set(v_reuseFailAlloc_2937_, 1, v_snd_2928_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
else
{
lean_object* v_a_2938_; lean_object* v___x_2939_; lean_object* v___x_2941_; 
lean_dec(v_snd_2928_);
v_a_2938_ = lean_ctor_get(v___x_2933_, 0);
lean_inc(v_a_2938_);
lean_dec_ref_known(v___x_2933_, 1);
v___x_2939_ = lean_box(0);
if (v_isShared_2931_ == 0)
{
lean_ctor_set(v___x_2930_, 1, v_a_2938_);
lean_ctor_set(v___x_2930_, 0, v___x_2939_);
v___x_2941_ = v___x_2930_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v___x_2939_);
lean_ctor_set(v_reuseFailAlloc_2945_, 1, v_a_2938_);
v___x_2941_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
size_t v___x_2942_; size_t v___x_2943_; 
v___x_2942_ = ((size_t)1ULL);
v___x_2943_ = lean_usize_add(v_i_2925_, v___x_2942_);
v_i_2925_ = v___x_2943_;
v_b_2926_ = v___x_2941_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_init_2948_, lean_object* v_x_2949_, lean_object* v_as_2950_, lean_object* v_sz_2951_, lean_object* v_i_2952_, lean_object* v_b_2953_){
_start:
{
size_t v_sz_boxed_2954_; size_t v_i_boxed_2955_; lean_object* v_res_2956_; 
v_sz_boxed_2954_ = lean_unbox_usize(v_sz_2951_);
lean_dec(v_sz_2951_);
v_i_boxed_2955_ = lean_unbox_usize(v_i_2952_);
lean_dec(v_i_2952_);
v_res_2956_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1_spec__2(v_init_2948_, v_x_2949_, v_as_2950_, v_sz_boxed_2954_, v_i_boxed_2955_, v_b_2953_);
lean_dec_ref(v_as_2950_);
lean_dec(v_x_2949_);
lean_dec_ref(v_init_2948_);
return v_res_2956_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1___boxed(lean_object* v_init_2957_, lean_object* v_x_2958_, lean_object* v_n_2959_, lean_object* v_b_2960_){
_start:
{
lean_object* v_res_2961_; 
v_res_2961_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_2957_, v_x_2958_, v_n_2959_, v_b_2960_);
lean_dec_ref(v_n_2959_);
lean_dec(v_x_2958_);
lean_dec_ref(v_init_2957_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(lean_object* v_x_2962_, lean_object* v_t_2963_, lean_object* v_init_2964_){
_start:
{
lean_object* v_root_2965_; lean_object* v_tail_2966_; lean_object* v___x_2967_; 
v_root_2965_ = lean_ctor_get(v_t_2963_, 0);
v_tail_2966_ = lean_ctor_get(v_t_2963_, 1);
lean_inc_ref(v_init_2964_);
v___x_2967_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__1(v_init_2964_, v_x_2962_, v_root_2965_, v_init_2964_);
lean_dec_ref(v_init_2964_);
if (lean_ptr_tag(v___x_2967_) == 0)
{
lean_object* v_a_2968_; 
v_a_2968_ = lean_ctor_get(v___x_2967_, 0);
lean_inc(v_a_2968_);
lean_dec_ref_known(v___x_2967_, 1);
return v_a_2968_;
}
else
{
lean_object* v_a_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; size_t v_sz_2972_; size_t v___x_2973_; lean_object* v___x_2974_; lean_object* v_fst_2975_; 
v_a_2969_ = lean_ctor_get(v___x_2967_, 0);
lean_inc(v_a_2969_);
lean_dec_ref_known(v___x_2967_, 1);
v___x_2970_ = lean_box(0);
v___x_2971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2971_, 0, v___x_2970_);
lean_ctor_set(v___x_2971_, 1, v_a_2969_);
v_sz_2972_ = lean_array_size(v_tail_2966_);
v___x_2973_ = ((size_t)0ULL);
v___x_2974_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0_spec__2(v_x_2962_, v_tail_2966_, v_sz_2972_, v___x_2973_, v___x_2971_);
v_fst_2975_ = lean_ctor_get(v___x_2974_, 0);
if (!lean_is_scalar(v_fst_2975_))
{
lean_object* v_val_2977_; 
lean_inc_ref(v_fst_2975_);
lean_dec_ref(v___x_2974_);
v_val_2977_ = lean_ctor_get(v_fst_2975_, 0);
lean_inc(v_val_2977_);
lean_dec_ref_known(v_fst_2975_, 1);
return v_val_2977_;
}
else
{
lean_object* v_snd_2976_; 
v_snd_2976_ = lean_ctor_get(v___x_2974_, 1);
lean_inc(v_snd_2976_);
lean_dec_ref(v___x_2974_);
return v_snd_2976_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0___boxed(lean_object* v_x_2978_, lean_object* v_t_2979_, lean_object* v_init_2980_){
_start:
{
lean_object* v_res_2981_; 
v_res_2981_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(v_x_2978_, v_t_2979_, v_init_2980_);
lean_dec_ref(v_t_2979_);
lean_dec(v_x_2978_);
return v_res_2981_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; 
v___x_2982_ = lean_unsigned_to_nat(32u);
v___x_2983_ = lean_mk_empty_array_with_capacity(v___x_2982_);
v___x_2984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2984_, 0, v___x_2983_);
return v___x_2984_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1(void){
_start:
{
size_t v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v_cs_x27_2990_; 
v___x_2985_ = ((size_t)5ULL);
v___x_2986_ = lean_unsigned_to_nat(0u);
v___x_2987_ = lean_unsigned_to_nat(32u);
v___x_2988_ = lean_mk_empty_array_with_capacity(v___x_2987_);
v___x_2989_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__0);
v_cs_x27_2990_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_cs_x27_2990_, 0, v___x_2989_);
lean_ctor_set(v_cs_x27_2990_, 1, v___x_2988_);
lean_ctor_set(v_cs_x27_2990_, 2, v___x_2986_);
lean_ctor_set(v_cs_x27_2990_, 3, v___x_2986_);
lean_ctor_set_usize(v_cs_x27_2990_, 4, v___x_2985_);
return v_cs_x27_2990_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3(void){
_start:
{
lean_object* v_todo_2993_; lean_object* v_cs_x27_2994_; lean_object* v___x_2995_; 
v_todo_2993_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__2));
v_cs_x27_2994_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__1);
v___x_2995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2995_, 0, v_cs_x27_2994_);
lean_ctor_set(v___x_2995_, 1, v_todo_2993_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(lean_object* v_x_2996_, lean_object* v_cs_2997_){
_start:
{
lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v_fst_3000_; lean_object* v_snd_3001_; lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3008_; 
v___x_2998_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3, &l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3_once, _init_l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___closed__3);
v___x_2999_ = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0_spec__0(v_x_2996_, v_cs_2997_, v___x_2998_);
v_fst_3000_ = lean_ctor_get(v___x_2999_, 0);
v_snd_3001_ = lean_ctor_get(v___x_2999_, 1);
v_isSharedCheck_3008_ = !lean_is_exclusive(v___x_2999_);
if (v_isSharedCheck_3008_ == 0)
{
v___x_3003_ = v___x_2999_;
v_isShared_3004_ = v_isSharedCheck_3008_;
goto v_resetjp_3002_;
}
else
{
lean_inc(v_snd_3001_);
lean_inc(v_fst_3000_);
lean_dec(v___x_2999_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3008_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
lean_object* v___x_3006_; 
if (v_isShared_3004_ == 0)
{
v___x_3006_ = v___x_3003_;
goto v_reusejp_3005_;
}
else
{
lean_object* v_reuseFailAlloc_3007_; 
v_reuseFailAlloc_3007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3007_, 0, v_fst_3000_);
lean_ctor_set(v_reuseFailAlloc_3007_, 1, v_snd_3001_);
v___x_3006_ = v_reuseFailAlloc_3007_;
goto v_reusejp_3005_;
}
v_reusejp_3005_:
{
return v___x_3006_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0___boxed(lean_object* v_x_3009_, lean_object* v_cs_3010_){
_start:
{
lean_object* v_res_3011_; 
v_res_3011_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3009_, v_cs_3010_);
lean_dec_ref(v_cs_3010_);
lean_dec(v_x_3009_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs(lean_object* v_x_3012_, lean_object* v_cs_3013_){
_start:
{
lean_object* v___x_3014_; 
v___x_3014_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3012_, v_cs_3013_);
return v___x_3014_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs___boxed(lean_object* v_x_3015_, lean_object* v_cs_3016_){
_start:
{
lean_object* v_res_3017_; 
v_res_3017_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs(v_x_3015_, v_cs_3016_);
lean_dec_ref(v_cs_3016_);
lean_dec(v_x_3015_);
return v_res_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0(lean_object* v_a_3018_, lean_object* v_y_3019_, lean_object* v_fst_3020_, lean_object* v_s_3021_){
_start:
{
lean_object* v_structs_3022_; lean_object* v_typeIdOf_3023_; lean_object* v_exprToStructId_3024_; lean_object* v_exprToStructIdEntries_3025_; lean_object* v_forbiddenNatModules_3026_; lean_object* v_natStructs_3027_; lean_object* v_natTypeIdOf_3028_; lean_object* v_exprToNatStructId_3029_; lean_object* v___x_3030_; uint8_t v___x_3031_; 
v_structs_3022_ = lean_ctor_get(v_s_3021_, 0);
v_typeIdOf_3023_ = lean_ctor_get(v_s_3021_, 1);
v_exprToStructId_3024_ = lean_ctor_get(v_s_3021_, 2);
v_exprToStructIdEntries_3025_ = lean_ctor_get(v_s_3021_, 3);
v_forbiddenNatModules_3026_ = lean_ctor_get(v_s_3021_, 4);
v_natStructs_3027_ = lean_ctor_get(v_s_3021_, 5);
v_natTypeIdOf_3028_ = lean_ctor_get(v_s_3021_, 6);
v_exprToNatStructId_3029_ = lean_ctor_get(v_s_3021_, 7);
v___x_3030_ = lean_array_get_size(v_structs_3022_);
v___x_3031_ = lean_nat_dec_lt(v_a_3018_, v___x_3030_);
if (v___x_3031_ == 0)
{
lean_dec_ref(v_fst_3020_);
return v_s_3021_;
}
else
{
lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3093_; 
lean_inc_ref(v_exprToNatStructId_3029_);
lean_inc_ref(v_natTypeIdOf_3028_);
lean_inc_ref(v_natStructs_3027_);
lean_inc_ref(v_forbiddenNatModules_3026_);
lean_inc_ref(v_exprToStructIdEntries_3025_);
lean_inc_ref(v_exprToStructId_3024_);
lean_inc_ref(v_typeIdOf_3023_);
lean_inc_ref(v_structs_3022_);
v_isSharedCheck_3093_ = !lean_is_exclusive(v_s_3021_);
if (v_isSharedCheck_3093_ == 0)
{
lean_object* v_unused_3094_; lean_object* v_unused_3095_; lean_object* v_unused_3096_; lean_object* v_unused_3097_; lean_object* v_unused_3098_; lean_object* v_unused_3099_; lean_object* v_unused_3100_; lean_object* v_unused_3101_; 
v_unused_3094_ = lean_ctor_get(v_s_3021_, 7);
lean_dec(v_unused_3094_);
v_unused_3095_ = lean_ctor_get(v_s_3021_, 6);
lean_dec(v_unused_3095_);
v_unused_3096_ = lean_ctor_get(v_s_3021_, 5);
lean_dec(v_unused_3096_);
v_unused_3097_ = lean_ctor_get(v_s_3021_, 4);
lean_dec(v_unused_3097_);
v_unused_3098_ = lean_ctor_get(v_s_3021_, 3);
lean_dec(v_unused_3098_);
v_unused_3099_ = lean_ctor_get(v_s_3021_, 2);
lean_dec(v_unused_3099_);
v_unused_3100_ = lean_ctor_get(v_s_3021_, 1);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v_s_3021_, 0);
lean_dec(v_unused_3101_);
v___x_3033_ = v_s_3021_;
v_isShared_3034_ = v_isSharedCheck_3093_;
goto v_resetjp_3032_;
}
else
{
lean_dec(v_s_3021_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3093_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v_v_3035_; lean_object* v_id_3036_; lean_object* v_ringId_x3f_3037_; lean_object* v_type_3038_; lean_object* v_u_3039_; lean_object* v_intModuleInst_3040_; lean_object* v_leInst_x3f_3041_; lean_object* v_ltInst_x3f_3042_; lean_object* v_lawfulOrderLTInst_x3f_3043_; lean_object* v_isPreorderInst_x3f_3044_; lean_object* v_orderedAddInst_x3f_3045_; lean_object* v_isLinearInst_x3f_3046_; lean_object* v_noNatDivInst_x3f_3047_; lean_object* v_ringInst_x3f_3048_; lean_object* v_commRingInst_x3f_3049_; lean_object* v_orderedRingInst_x3f_3050_; lean_object* v_fieldInst_x3f_3051_; lean_object* v_charInst_x3f_3052_; lean_object* v_zero_3053_; lean_object* v_ofNatZero_3054_; lean_object* v_one_x3f_3055_; lean_object* v_leFn_x3f_3056_; lean_object* v_ltFn_x3f_3057_; lean_object* v_addFn_3058_; lean_object* v_zsmulFn_3059_; lean_object* v_nsmulFn_3060_; lean_object* v_zsmulFn_x3f_3061_; lean_object* v_nsmulFn_x3f_3062_; lean_object* v_homomulFn_x3f_3063_; lean_object* v_subFn_3064_; lean_object* v_negFn_3065_; lean_object* v_vars_3066_; lean_object* v_varMap_3067_; lean_object* v_lowers_3068_; lean_object* v_uppers_3069_; lean_object* v_diseqs_3070_; lean_object* v_assignment_3071_; uint8_t v_caseSplits_3072_; lean_object* v_conflict_x3f_3073_; lean_object* v_diseqSplits_3074_; lean_object* v_elimEqs_3075_; lean_object* v_elimStack_3076_; lean_object* v_occurs_3077_; lean_object* v_ignored_3078_; lean_object* v___x_3080_; uint8_t v_isShared_3081_; uint8_t v_isSharedCheck_3092_; 
v_v_3035_ = lean_array_fget(v_structs_3022_, v_a_3018_);
v_id_3036_ = lean_ctor_get(v_v_3035_, 0);
v_ringId_x3f_3037_ = lean_ctor_get(v_v_3035_, 1);
v_type_3038_ = lean_ctor_get(v_v_3035_, 2);
v_u_3039_ = lean_ctor_get(v_v_3035_, 3);
v_intModuleInst_3040_ = lean_ctor_get(v_v_3035_, 4);
v_leInst_x3f_3041_ = lean_ctor_get(v_v_3035_, 5);
v_ltInst_x3f_3042_ = lean_ctor_get(v_v_3035_, 6);
v_lawfulOrderLTInst_x3f_3043_ = lean_ctor_get(v_v_3035_, 7);
v_isPreorderInst_x3f_3044_ = lean_ctor_get(v_v_3035_, 8);
v_orderedAddInst_x3f_3045_ = lean_ctor_get(v_v_3035_, 9);
v_isLinearInst_x3f_3046_ = lean_ctor_get(v_v_3035_, 10);
v_noNatDivInst_x3f_3047_ = lean_ctor_get(v_v_3035_, 11);
v_ringInst_x3f_3048_ = lean_ctor_get(v_v_3035_, 12);
v_commRingInst_x3f_3049_ = lean_ctor_get(v_v_3035_, 13);
v_orderedRingInst_x3f_3050_ = lean_ctor_get(v_v_3035_, 14);
v_fieldInst_x3f_3051_ = lean_ctor_get(v_v_3035_, 15);
v_charInst_x3f_3052_ = lean_ctor_get(v_v_3035_, 16);
v_zero_3053_ = lean_ctor_get(v_v_3035_, 17);
v_ofNatZero_3054_ = lean_ctor_get(v_v_3035_, 18);
v_one_x3f_3055_ = lean_ctor_get(v_v_3035_, 19);
v_leFn_x3f_3056_ = lean_ctor_get(v_v_3035_, 20);
v_ltFn_x3f_3057_ = lean_ctor_get(v_v_3035_, 21);
v_addFn_3058_ = lean_ctor_get(v_v_3035_, 22);
v_zsmulFn_3059_ = lean_ctor_get(v_v_3035_, 23);
v_nsmulFn_3060_ = lean_ctor_get(v_v_3035_, 24);
v_zsmulFn_x3f_3061_ = lean_ctor_get(v_v_3035_, 25);
v_nsmulFn_x3f_3062_ = lean_ctor_get(v_v_3035_, 26);
v_homomulFn_x3f_3063_ = lean_ctor_get(v_v_3035_, 27);
v_subFn_3064_ = lean_ctor_get(v_v_3035_, 28);
v_negFn_3065_ = lean_ctor_get(v_v_3035_, 29);
v_vars_3066_ = lean_ctor_get(v_v_3035_, 30);
v_varMap_3067_ = lean_ctor_get(v_v_3035_, 31);
v_lowers_3068_ = lean_ctor_get(v_v_3035_, 32);
v_uppers_3069_ = lean_ctor_get(v_v_3035_, 33);
v_diseqs_3070_ = lean_ctor_get(v_v_3035_, 34);
v_assignment_3071_ = lean_ctor_get(v_v_3035_, 35);
v_caseSplits_3072_ = lean_ctor_get_uint8(v_v_3035_, sizeof(void*)*42);
v_conflict_x3f_3073_ = lean_ctor_get(v_v_3035_, 36);
v_diseqSplits_3074_ = lean_ctor_get(v_v_3035_, 37);
v_elimEqs_3075_ = lean_ctor_get(v_v_3035_, 38);
v_elimStack_3076_ = lean_ctor_get(v_v_3035_, 39);
v_occurs_3077_ = lean_ctor_get(v_v_3035_, 40);
v_ignored_3078_ = lean_ctor_get(v_v_3035_, 41);
v_isSharedCheck_3092_ = !lean_is_exclusive(v_v_3035_);
if (v_isSharedCheck_3092_ == 0)
{
v___x_3080_ = v_v_3035_;
v_isShared_3081_ = v_isSharedCheck_3092_;
goto v_resetjp_3079_;
}
else
{
lean_inc(v_ignored_3078_);
lean_inc(v_occurs_3077_);
lean_inc(v_elimStack_3076_);
lean_inc(v_elimEqs_3075_);
lean_inc(v_diseqSplits_3074_);
lean_inc(v_conflict_x3f_3073_);
lean_inc(v_assignment_3071_);
lean_inc(v_diseqs_3070_);
lean_inc(v_uppers_3069_);
lean_inc(v_lowers_3068_);
lean_inc(v_varMap_3067_);
lean_inc(v_vars_3066_);
lean_inc(v_negFn_3065_);
lean_inc(v_subFn_3064_);
lean_inc(v_homomulFn_x3f_3063_);
lean_inc(v_nsmulFn_x3f_3062_);
lean_inc(v_zsmulFn_x3f_3061_);
lean_inc(v_nsmulFn_3060_);
lean_inc(v_zsmulFn_3059_);
lean_inc(v_addFn_3058_);
lean_inc(v_ltFn_x3f_3057_);
lean_inc(v_leFn_x3f_3056_);
lean_inc(v_one_x3f_3055_);
lean_inc(v_ofNatZero_3054_);
lean_inc(v_zero_3053_);
lean_inc(v_charInst_x3f_3052_);
lean_inc(v_fieldInst_x3f_3051_);
lean_inc(v_orderedRingInst_x3f_3050_);
lean_inc(v_commRingInst_x3f_3049_);
lean_inc(v_ringInst_x3f_3048_);
lean_inc(v_noNatDivInst_x3f_3047_);
lean_inc(v_isLinearInst_x3f_3046_);
lean_inc(v_orderedAddInst_x3f_3045_);
lean_inc(v_isPreorderInst_x3f_3044_);
lean_inc(v_lawfulOrderLTInst_x3f_3043_);
lean_inc(v_ltInst_x3f_3042_);
lean_inc(v_leInst_x3f_3041_);
lean_inc(v_intModuleInst_3040_);
lean_inc(v_u_3039_);
lean_inc(v_type_3038_);
lean_inc(v_ringId_x3f_3037_);
lean_inc(v_id_3036_);
lean_dec(v_v_3035_);
v___x_3080_ = lean_box(0);
v_isShared_3081_ = v_isSharedCheck_3092_;
goto v_resetjp_3079_;
}
v_resetjp_3079_:
{
lean_object* v___x_3082_; lean_object* v_xs_x27_3083_; lean_object* v___x_3084_; lean_object* v___x_3086_; 
v___x_3082_ = lean_box(0);
v_xs_x27_3083_ = lean_array_fset(v_structs_3022_, v_a_3018_, v___x_3082_);
v___x_3084_ = l_Lean_PersistentArray_set___redArg(v_diseqs_3070_, v_y_3019_, v_fst_3020_);
if (v_isShared_3081_ == 0)
{
lean_ctor_set(v___x_3080_, 34, v___x_3084_);
v___x_3086_ = v___x_3080_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_id_3036_);
lean_ctor_set(v_reuseFailAlloc_3091_, 1, v_ringId_x3f_3037_);
lean_ctor_set(v_reuseFailAlloc_3091_, 2, v_type_3038_);
lean_ctor_set(v_reuseFailAlloc_3091_, 3, v_u_3039_);
lean_ctor_set(v_reuseFailAlloc_3091_, 4, v_intModuleInst_3040_);
lean_ctor_set(v_reuseFailAlloc_3091_, 5, v_leInst_x3f_3041_);
lean_ctor_set(v_reuseFailAlloc_3091_, 6, v_ltInst_x3f_3042_);
lean_ctor_set(v_reuseFailAlloc_3091_, 7, v_lawfulOrderLTInst_x3f_3043_);
lean_ctor_set(v_reuseFailAlloc_3091_, 8, v_isPreorderInst_x3f_3044_);
lean_ctor_set(v_reuseFailAlloc_3091_, 9, v_orderedAddInst_x3f_3045_);
lean_ctor_set(v_reuseFailAlloc_3091_, 10, v_isLinearInst_x3f_3046_);
lean_ctor_set(v_reuseFailAlloc_3091_, 11, v_noNatDivInst_x3f_3047_);
lean_ctor_set(v_reuseFailAlloc_3091_, 12, v_ringInst_x3f_3048_);
lean_ctor_set(v_reuseFailAlloc_3091_, 13, v_commRingInst_x3f_3049_);
lean_ctor_set(v_reuseFailAlloc_3091_, 14, v_orderedRingInst_x3f_3050_);
lean_ctor_set(v_reuseFailAlloc_3091_, 15, v_fieldInst_x3f_3051_);
lean_ctor_set(v_reuseFailAlloc_3091_, 16, v_charInst_x3f_3052_);
lean_ctor_set(v_reuseFailAlloc_3091_, 17, v_zero_3053_);
lean_ctor_set(v_reuseFailAlloc_3091_, 18, v_ofNatZero_3054_);
lean_ctor_set(v_reuseFailAlloc_3091_, 19, v_one_x3f_3055_);
lean_ctor_set(v_reuseFailAlloc_3091_, 20, v_leFn_x3f_3056_);
lean_ctor_set(v_reuseFailAlloc_3091_, 21, v_ltFn_x3f_3057_);
lean_ctor_set(v_reuseFailAlloc_3091_, 22, v_addFn_3058_);
lean_ctor_set(v_reuseFailAlloc_3091_, 23, v_zsmulFn_3059_);
lean_ctor_set(v_reuseFailAlloc_3091_, 24, v_nsmulFn_3060_);
lean_ctor_set(v_reuseFailAlloc_3091_, 25, v_zsmulFn_x3f_3061_);
lean_ctor_set(v_reuseFailAlloc_3091_, 26, v_nsmulFn_x3f_3062_);
lean_ctor_set(v_reuseFailAlloc_3091_, 27, v_homomulFn_x3f_3063_);
lean_ctor_set(v_reuseFailAlloc_3091_, 28, v_subFn_3064_);
lean_ctor_set(v_reuseFailAlloc_3091_, 29, v_negFn_3065_);
lean_ctor_set(v_reuseFailAlloc_3091_, 30, v_vars_3066_);
lean_ctor_set(v_reuseFailAlloc_3091_, 31, v_varMap_3067_);
lean_ctor_set(v_reuseFailAlloc_3091_, 32, v_lowers_3068_);
lean_ctor_set(v_reuseFailAlloc_3091_, 33, v_uppers_3069_);
lean_ctor_set(v_reuseFailAlloc_3091_, 34, v___x_3084_);
lean_ctor_set(v_reuseFailAlloc_3091_, 35, v_assignment_3071_);
lean_ctor_set(v_reuseFailAlloc_3091_, 36, v_conflict_x3f_3073_);
lean_ctor_set(v_reuseFailAlloc_3091_, 37, v_diseqSplits_3074_);
lean_ctor_set(v_reuseFailAlloc_3091_, 38, v_elimEqs_3075_);
lean_ctor_set(v_reuseFailAlloc_3091_, 39, v_elimStack_3076_);
lean_ctor_set(v_reuseFailAlloc_3091_, 40, v_occurs_3077_);
lean_ctor_set(v_reuseFailAlloc_3091_, 41, v_ignored_3078_);
lean_ctor_set_uint8(v_reuseFailAlloc_3091_, sizeof(void*)*42, v_caseSplits_3072_);
v___x_3086_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
lean_object* v___x_3087_; lean_object* v___x_3089_; 
v___x_3087_ = lean_array_fset(v_xs_x27_3083_, v_a_3018_, v___x_3086_);
if (v_isShared_3034_ == 0)
{
lean_ctor_set(v___x_3033_, 0, v___x_3087_);
v___x_3089_ = v___x_3033_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v___x_3087_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v_typeIdOf_3023_);
lean_ctor_set(v_reuseFailAlloc_3090_, 2, v_exprToStructId_3024_);
lean_ctor_set(v_reuseFailAlloc_3090_, 3, v_exprToStructIdEntries_3025_);
lean_ctor_set(v_reuseFailAlloc_3090_, 4, v_forbiddenNatModules_3026_);
lean_ctor_set(v_reuseFailAlloc_3090_, 5, v_natStructs_3027_);
lean_ctor_set(v_reuseFailAlloc_3090_, 6, v_natTypeIdOf_3028_);
lean_ctor_set(v_reuseFailAlloc_3090_, 7, v_exprToNatStructId_3029_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0___boxed(lean_object* v_a_3102_, lean_object* v_y_3103_, lean_object* v_fst_3104_, lean_object* v_s_3105_){
_start:
{
lean_object* v_res_3106_; 
v_res_3106_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0(v_a_3102_, v_y_3103_, v_fst_3104_, v_s_3105_);
lean_dec(v_y_3103_);
lean_dec(v_a_3102_);
return v_res_3106_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(lean_object* v_a_3107_, lean_object* v_x_3108_, lean_object* v_c_3109_, lean_object* v_as_3110_, size_t v_sz_3111_, size_t v_i_3112_, lean_object* v_b_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v_a_3127_; uint8_t v___x_3132_; 
v___x_3132_ = lean_usize_dec_lt(v_i_3112_, v_sz_3111_);
if (v___x_3132_ == 0)
{
uint8_t v_tag_3133_; 
lean_dec_ref(v_c_3109_);
v_tag_3133_ = 0;
struct lean_results_1 _res = {v_b_3113_, v_tag_3133_};
return _res;
}
else
{
lean_object* v_a_3134_; lean_object* v_fst_3135_; lean_object* v_snd_3136_; lean_object* v___x_3137_; lean_object* v___y_3138_; uint8_t v___y_3139_; 
lean_dec_ref(v_b_3113_);
v_a_3134_ = lean_array_uget_borrowed(v_as_3110_, v_i_3112_);
v_fst_3135_ = lean_ctor_get(v_a_3134_, 0);
v_snd_3136_ = lean_ctor_get(v_a_3134_, 1);
v___x_3137_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
lean_inc(v_snd_3136_);
lean_inc(v_fst_3135_);
lean_inc_ref(v_c_3109_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f(v_a_3107_, v_x_3108_, v_c_3109_, v_fst_3135_, v_snd_3136_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3138_ = _res.v0;
v___y_3139_ = _res.v1;
}
if (v___y_3139_ == 0)
{
if (lean_obj_tag(v___y_3138_) == 1)
{
lean_object* v_val_3140_; lean_object* v___y_3141_; uint8_t v___y_3142_; 
v_val_3140_ = lean_ctor_get(v___y_3138_, 0);
lean_inc(v_val_3140_);
lean_dec_ref_known(v___y_3138_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v_val_3140_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3141_ = _res.v0;
v___y_3142_ = _res.v1;
}
if (v___y_3142_ == 0)
{
lean_object* v___y_3143_; uint8_t v___y_3144_; 
lean_dec(v___y_3141_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3143_ = _res.v0;
v___y_3144_ = _res.v1;
}
if (v___y_3144_ == 0)
{
uint8_t v___x_3145_; 
v___x_3145_ = lean_unbox(v___y_3143_);
lean_dec(v___y_3143_);
if (v___x_3145_ == 0)
{
v_a_3127_ = v___x_3137_;
goto v___jp_3126_;
}
else
{
lean_object* v___x_3146_; uint8_t v_tag_3147_; 
lean_dec_ref(v_c_3109_);
v___x_3146_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__2));
v_tag_3147_ = 0;
struct lean_results_1 _res = {v___x_3146_, v_tag_3147_};
return _res;
}
}
else
{
uint8_t v_tag_3148_; 
lean_dec_ref(v_c_3109_);
v_tag_3148_ = 1;
struct lean_results_1 _res = {v___y_3143_, v_tag_3148_};
return _res;
}
}
else
{
uint8_t v_tag_3149_; 
lean_dec_ref(v_c_3109_);
v_tag_3149_ = 1;
struct lean_results_1 _res = {v___y_3141_, v_tag_3149_};
return _res;
}
}
else
{
lean_object* v___y_3150_; uint8_t v___y_3151_; 
lean_dec(v___y_3138_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_ignore(v_snd_3136_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3150_ = _res.v0;
v___y_3151_ = _res.v1;
}
if (v___y_3151_ == 0)
{
lean_dec(v___y_3150_);
v_a_3127_ = v___x_3137_;
goto v___jp_3126_;
}
else
{
uint8_t v_tag_3152_; 
lean_dec_ref(v_c_3109_);
v_tag_3152_ = 1;
struct lean_results_1 _res = {v___y_3150_, v_tag_3152_};
return _res;
}
}
}
else
{
uint8_t v_tag_3153_; 
lean_dec_ref(v_c_3109_);
v_tag_3153_ = 1;
struct lean_results_1 _res = {v___y_3138_, v_tag_3153_};
return _res;
}
}
v___jp_3126_:
{
size_t v___x_3128_; size_t v___x_3129_; 
v___x_3128_ = ((size_t)1ULL);
v___x_3129_ = lean_usize_add(v_i_3112_, v___x_3128_);
lean_inc_ref(v_a_3127_);
v_i_3112_ = v___x_3129_;
v_b_3113_ = v_a_3127_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0___boxed(lean_object** _args){
lean_object* v_a_3154_ = _args[0];
lean_object* v_x_3155_ = _args[1];
lean_object* v_c_3156_ = _args[2];
lean_object* v_as_3157_ = _args[3];
lean_object* v_sz_3158_ = _args[4];
lean_object* v_i_3159_ = _args[5];
lean_object* v_b_3160_ = _args[6];
lean_object* v___y_3161_ = _args[7];
lean_object* v___y_3162_ = _args[8];
lean_object* v___y_3163_ = _args[9];
lean_object* v___y_3164_ = _args[10];
lean_object* v___y_3165_ = _args[11];
lean_object* v___y_3166_ = _args[12];
lean_object* v___y_3167_ = _args[13];
lean_object* v___y_3168_ = _args[14];
lean_object* v___y_3169_ = _args[15];
lean_object* v___y_3170_ = _args[16];
lean_object* v___y_3171_ = _args[17];
lean_object* v___y_3172_ = _args[18];
_start:
{
size_t v_sz_boxed_3173_; size_t v_i_boxed_3174_; lean_object* v_res_3175_; 
v_sz_boxed_3173_ = lean_unbox_usize(v_sz_3158_);
lean_dec(v_sz_3158_);
v_i_boxed_3174_ = lean_unbox_usize(v_i_3159_);
lean_dec(v_i_3159_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(v_a_3154_, v_x_3155_, v_c_3156_, v_as_3157_, v_sz_boxed_3173_, v_i_boxed_3174_, v_b_3160_, v___y_3161_, v___y_3162_, v___y_3163_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_);
v_res_3175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3175_, 0, _res.v0);
}
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
lean_dec(v___y_3169_);
lean_dec_ref(v___y_3168_);
lean_dec(v___y_3167_);
lean_dec_ref(v___y_3166_);
lean_dec(v___y_3165_);
lean_dec_ref(v___y_3164_);
lean_dec(v___y_3163_);
lean_dec(v___y_3162_);
lean_dec(v___y_3161_);
lean_dec_ref(v_as_3157_);
lean_dec(v_x_3155_);
lean_dec(v_a_3154_);
return v_res_3175_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(lean_object* v_a_3176_, lean_object* v_x_3177_, lean_object* v_c_3178_, lean_object* v_y_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_){
_start:
{
lean_object* v___x_3192_; lean_object* v___y_3193_; uint8_t v___y_3194_; 
v___x_3192_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_);
v___y_3193_ = _res.v0;
v___y_3194_ = _res.v1;
}
if (v___y_3194_ == 0)
{
uint8_t v___x_3195_; 
v___x_3195_ = lean_unbox(v___y_3193_);
lean_dec(v___y_3193_);
if (v___x_3195_ == 0)
{
lean_object* v___y_3196_; uint8_t v___y_3197_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_);
v___y_3196_ = _res.v0;
v___y_3197_ = _res.v1;
}
if (v___y_3197_ == 0)
{
lean_object* v___y_3199_; lean_object* v_diseqs_3218_; lean_object* v_size_3219_; uint8_t v___x_3220_; 
v_diseqs_3218_ = lean_ctor_get(v___y_3196_, 34);
lean_inc_ref(v_diseqs_3218_);
lean_dec(v___y_3196_);
v_size_3219_ = lean_ctor_get(v_diseqs_3218_, 2);
v___x_3220_ = lean_nat_dec_lt(v_y_3179_, v_size_3219_);
if (v___x_3220_ == 0)
{
lean_object* v___x_3221_; 
lean_dec_ref(v_diseqs_3218_);
v___x_3221_ = l_outOfBounds___redArg(v___x_3192_);
v___y_3199_ = v___x_3221_;
goto v___jp_3198_;
}
else
{
lean_object* v___x_3222_; 
v___x_3222_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3192_, v_diseqs_3218_, v_y_3179_);
lean_dec_ref(v_diseqs_3218_);
v___y_3199_ = v___x_3222_;
goto v___jp_3198_;
}
v___jp_3198_:
{
lean_object* v___x_3200_; lean_object* v_fst_3201_; lean_object* v_snd_3202_; lean_object* v___f_3203_; lean_object* v___x_3204_; lean_object* v___y_3205_; uint8_t v___y_3206_; 
v___x_3200_ = l_Lean_Meta_Grind_Arith_split___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_splitDiseqs_spec__0(v_x_3177_, v___y_3199_);
lean_dec_ref(v___y_3199_);
v_fst_3201_ = lean_ctor_get(v___x_3200_, 0);
lean_inc(v_fst_3201_);
v_snd_3202_ = lean_ctor_get(v___x_3200_, 1);
lean_inc(v_snd_3202_);
lean_dec_ref(v___x_3200_);
lean_inc(v_a_3180_);
v___f_3203_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3203_, 0, v_a_3180_);
lean_closure_set(v___f_3203_, 1, v_y_3179_);
lean_closure_set(v___f_3203_, 2, v_fst_3201_);
v___x_3204_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3204_, v___f_3203_, v_a_3181_);
v___y_3205_ = _res.v0;
v___y_3206_ = _res.v1;
}
if (v___y_3206_ == 0)
{
lean_object* v___x_3207_; lean_object* v___x_3208_; size_t v_sz_3209_; size_t v___x_3210_; lean_object* v___y_3211_; uint8_t v___y_3212_; 
lean_dec(v___y_3205_);
v___x_3207_ = lean_box(0);
v___x_3208_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLeCnstrs_spec__0___closed__0));
v_sz_3209_ = lean_array_size(v_snd_3202_);
v___x_3210_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs_spec__0(v_a_3176_, v_x_3177_, v_c_3178_, v_snd_3202_, v_sz_3209_, v___x_3210_, v___x_3208_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_);
v___y_3211_ = _res.v0;
v___y_3212_ = _res.v1;
}
lean_dec(v_snd_3202_);
if (v___y_3212_ == 0)
{
lean_object* v_fst_3213_; 
v_fst_3213_ = lean_ctor_get(v___y_3211_, 0);
lean_inc(v_fst_3213_);
lean_dec(v___y_3211_);
if (!lean_is_scalar(v_fst_3213_))
{
lean_object* v_val_3215_; uint8_t v_tag_3216_; 
v_val_3215_ = lean_ctor_get(v_fst_3213_, 0);
lean_inc(v_val_3215_);
lean_dec_ref_known(v_fst_3213_, 1);
v_tag_3216_ = 0;
struct lean_results_1 _res = {v_val_3215_, v_tag_3216_};
return _res;
}
else
{
uint8_t v_tag_3214_; 
v_tag_3214_ = 0;
struct lean_results_1 _res = {v___x_3207_, v_tag_3214_};
return _res;
}
}
else
{
uint8_t v_tag_3217_; 
v_tag_3217_ = 1;
struct lean_results_1 _res = {v___y_3211_, v_tag_3217_};
return _res;
}
}
else
{
lean_dec(v_snd_3202_);
lean_dec_ref(v_c_3178_);
struct lean_results_1 _res = {v___y_3205_, v___y_3206_};
return _res;
}
}
}
else
{
uint8_t v_tag_3223_; 
lean_dec(v_y_3179_);
lean_dec_ref(v_c_3178_);
v_tag_3223_ = 1;
struct lean_results_1 _res = {v___y_3196_, v_tag_3223_};
return _res;
}
}
else
{
lean_object* v___x_3224_; uint8_t v_tag_3225_; 
lean_dec(v_y_3179_);
lean_dec_ref(v_c_3178_);
v___x_3224_ = lean_box(0);
v_tag_3225_ = 0;
struct lean_results_1 _res = {v___x_3224_, v_tag_3225_};
return _res;
}
}
else
{
uint8_t v_tag_3226_; 
lean_dec(v_y_3179_);
lean_dec_ref(v_c_3178_);
v_tag_3226_ = 1;
struct lean_results_1 _res = {v___y_3193_, v_tag_3226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs___boxed(lean_object* v_a_3227_, lean_object* v_x_3228_, lean_object* v_c_3229_, lean_object* v_y_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_, lean_object* v_a_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_){
_start:
{
lean_object* v_res_3243_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(v_a_3227_, v_x_3228_, v_c_3229_, v_y_3230_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_, v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_, v_a_3241_);
v_res_3243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3243_, 0, _res.v0);
}
lean_dec(v_a_3241_);
lean_dec_ref(v_a_3240_);
lean_dec(v_a_3239_);
lean_dec_ref(v_a_3238_);
lean_dec(v_a_3237_);
lean_dec_ref(v_a_3236_);
lean_dec(v_a_3235_);
lean_dec_ref(v_a_3234_);
lean_dec(v_a_3233_);
lean_dec(v_a_3232_);
lean_dec(v_a_3231_);
lean_dec(v_x_3228_);
lean_dec(v_a_3227_);
return v_res_3243_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(lean_object* v_a_3244_, lean_object* v_x_3245_, lean_object* v_c_3246_, lean_object* v_y_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_, lean_object* v_a_3256_, lean_object* v_a_3257_, lean_object* v_a_3258_){
_start:
{
lean_object* v___y_3260_; uint8_t v___y_3261_; 
lean_inc(v_y_3247_);
lean_inc_ref(v_c_3246_);
lean_inc(v_x_3245_);
lean_inc(v_a_3244_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateLowers(v_a_3244_, v_x_3245_, v_c_3246_, v_y_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_, v_a_3253_, v_a_3254_, v_a_3255_, v_a_3256_, v_a_3257_, v_a_3258_);
v___y_3260_ = _res.v0;
v___y_3261_ = _res.v1;
}
if (v___y_3261_ == 0)
{
lean_object* v___y_3262_; uint8_t v___y_3263_; 
lean_dec(v___y_3260_);
lean_inc(v_y_3247_);
lean_inc_ref(v_c_3246_);
lean_inc(v_x_3245_);
lean_inc(v_a_3244_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateUppers(v_a_3244_, v_x_3245_, v_c_3246_, v_y_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_, v_a_3253_, v_a_3254_, v_a_3255_, v_a_3256_, v_a_3257_, v_a_3258_);
v___y_3262_ = _res.v0;
v___y_3263_ = _res.v1;
}
if (v___y_3263_ == 0)
{
lean_object* v___x_3264_; lean_object* v___y_3265_; uint8_t v___y_3266_; 
lean_dec(v___y_3262_);
v___x_3264_ = lean_nat_to_int(v_a_3244_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateDiseqs(v___x_3264_, v_x_3245_, v_c_3246_, v_y_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_, v_a_3253_, v_a_3254_, v_a_3255_, v_a_3256_, v_a_3257_, v_a_3258_);
v___y_3265_ = _res.v0;
v___y_3266_ = _res.v1;
}
lean_dec(v_x_3245_);
lean_dec(v___x_3264_);
struct lean_results_1 _res = {v___y_3265_, v___y_3266_};
return _res;
}
else
{
lean_dec(v_y_3247_);
lean_dec_ref(v_c_3246_);
lean_dec(v_x_3245_);
lean_dec(v_a_3244_);
struct lean_results_1 _res = {v___y_3262_, v___y_3263_};
return _res;
}
}
else
{
lean_dec(v_y_3247_);
lean_dec_ref(v_c_3246_);
lean_dec(v_x_3245_);
lean_dec(v_a_3244_);
struct lean_results_1 _res = {v___y_3260_, v___y_3261_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt___boxed(lean_object* v_a_3267_, lean_object* v_x_3268_, lean_object* v_c_3269_, lean_object* v_y_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_){
_start:
{
lean_object* v_res_3283_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_3267_, v_x_3268_, v_c_3269_, v_y_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_, v_a_3277_, v_a_3278_, v_a_3279_, v_a_3280_, v_a_3281_);
v_res_3283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3283_, 0, _res.v0);
}
lean_dec(v_a_3281_);
lean_dec_ref(v_a_3280_);
lean_dec(v_a_3279_);
lean_dec_ref(v_a_3278_);
lean_dec(v_a_3277_);
lean_dec_ref(v_a_3276_);
lean_dec(v_a_3275_);
lean_dec_ref(v_a_3274_);
lean_dec(v_a_3273_);
lean_dec(v_a_3272_);
lean_dec(v_a_3271_);
return v_res_3283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(lean_object* v_a_3284_, lean_object* v_x_3285_, lean_object* v_s_3286_){
_start:
{
lean_object* v_structs_3287_; lean_object* v_typeIdOf_3288_; lean_object* v_exprToStructId_3289_; lean_object* v_exprToStructIdEntries_3290_; lean_object* v_forbiddenNatModules_3291_; lean_object* v_natStructs_3292_; lean_object* v_natTypeIdOf_3293_; lean_object* v_exprToNatStructId_3294_; lean_object* v___x_3295_; uint8_t v___x_3296_; 
v_structs_3287_ = lean_ctor_get(v_s_3286_, 0);
v_typeIdOf_3288_ = lean_ctor_get(v_s_3286_, 1);
v_exprToStructId_3289_ = lean_ctor_get(v_s_3286_, 2);
v_exprToStructIdEntries_3290_ = lean_ctor_get(v_s_3286_, 3);
v_forbiddenNatModules_3291_ = lean_ctor_get(v_s_3286_, 4);
v_natStructs_3292_ = lean_ctor_get(v_s_3286_, 5);
v_natTypeIdOf_3293_ = lean_ctor_get(v_s_3286_, 6);
v_exprToNatStructId_3294_ = lean_ctor_get(v_s_3286_, 7);
v___x_3295_ = lean_array_get_size(v_structs_3287_);
v___x_3296_ = lean_nat_dec_lt(v_a_3284_, v___x_3295_);
if (v___x_3296_ == 0)
{
return v_s_3286_;
}
else
{
lean_object* v___x_3298_; uint8_t v_isShared_3299_; uint8_t v_isSharedCheck_3359_; 
lean_inc_ref(v_exprToNatStructId_3294_);
lean_inc_ref(v_natTypeIdOf_3293_);
lean_inc_ref(v_natStructs_3292_);
lean_inc_ref(v_forbiddenNatModules_3291_);
lean_inc_ref(v_exprToStructIdEntries_3290_);
lean_inc_ref(v_exprToStructId_3289_);
lean_inc_ref(v_typeIdOf_3288_);
lean_inc_ref(v_structs_3287_);
v_isSharedCheck_3359_ = !lean_is_exclusive(v_s_3286_);
if (v_isSharedCheck_3359_ == 0)
{
lean_object* v_unused_3360_; lean_object* v_unused_3361_; lean_object* v_unused_3362_; lean_object* v_unused_3363_; lean_object* v_unused_3364_; lean_object* v_unused_3365_; lean_object* v_unused_3366_; lean_object* v_unused_3367_; 
v_unused_3360_ = lean_ctor_get(v_s_3286_, 7);
lean_dec(v_unused_3360_);
v_unused_3361_ = lean_ctor_get(v_s_3286_, 6);
lean_dec(v_unused_3361_);
v_unused_3362_ = lean_ctor_get(v_s_3286_, 5);
lean_dec(v_unused_3362_);
v_unused_3363_ = lean_ctor_get(v_s_3286_, 4);
lean_dec(v_unused_3363_);
v_unused_3364_ = lean_ctor_get(v_s_3286_, 3);
lean_dec(v_unused_3364_);
v_unused_3365_ = lean_ctor_get(v_s_3286_, 2);
lean_dec(v_unused_3365_);
v_unused_3366_ = lean_ctor_get(v_s_3286_, 1);
lean_dec(v_unused_3366_);
v_unused_3367_ = lean_ctor_get(v_s_3286_, 0);
lean_dec(v_unused_3367_);
v___x_3298_ = v_s_3286_;
v_isShared_3299_ = v_isSharedCheck_3359_;
goto v_resetjp_3297_;
}
else
{
lean_dec(v_s_3286_);
v___x_3298_ = lean_box(0);
v_isShared_3299_ = v_isSharedCheck_3359_;
goto v_resetjp_3297_;
}
v_resetjp_3297_:
{
lean_object* v_v_3300_; lean_object* v_id_3301_; lean_object* v_ringId_x3f_3302_; lean_object* v_type_3303_; lean_object* v_u_3304_; lean_object* v_intModuleInst_3305_; lean_object* v_leInst_x3f_3306_; lean_object* v_ltInst_x3f_3307_; lean_object* v_lawfulOrderLTInst_x3f_3308_; lean_object* v_isPreorderInst_x3f_3309_; lean_object* v_orderedAddInst_x3f_3310_; lean_object* v_isLinearInst_x3f_3311_; lean_object* v_noNatDivInst_x3f_3312_; lean_object* v_ringInst_x3f_3313_; lean_object* v_commRingInst_x3f_3314_; lean_object* v_orderedRingInst_x3f_3315_; lean_object* v_fieldInst_x3f_3316_; lean_object* v_charInst_x3f_3317_; lean_object* v_zero_3318_; lean_object* v_ofNatZero_3319_; lean_object* v_one_x3f_3320_; lean_object* v_leFn_x3f_3321_; lean_object* v_ltFn_x3f_3322_; lean_object* v_addFn_3323_; lean_object* v_zsmulFn_3324_; lean_object* v_nsmulFn_3325_; lean_object* v_zsmulFn_x3f_3326_; lean_object* v_nsmulFn_x3f_3327_; lean_object* v_homomulFn_x3f_3328_; lean_object* v_subFn_3329_; lean_object* v_negFn_3330_; lean_object* v_vars_3331_; lean_object* v_varMap_3332_; lean_object* v_lowers_3333_; lean_object* v_uppers_3334_; lean_object* v_diseqs_3335_; lean_object* v_assignment_3336_; uint8_t v_caseSplits_3337_; lean_object* v_conflict_x3f_3338_; lean_object* v_diseqSplits_3339_; lean_object* v_elimEqs_3340_; lean_object* v_elimStack_3341_; lean_object* v_occurs_3342_; lean_object* v_ignored_3343_; lean_object* v___x_3345_; uint8_t v_isShared_3346_; uint8_t v_isSharedCheck_3358_; 
v_v_3300_ = lean_array_fget(v_structs_3287_, v_a_3284_);
v_id_3301_ = lean_ctor_get(v_v_3300_, 0);
v_ringId_x3f_3302_ = lean_ctor_get(v_v_3300_, 1);
v_type_3303_ = lean_ctor_get(v_v_3300_, 2);
v_u_3304_ = lean_ctor_get(v_v_3300_, 3);
v_intModuleInst_3305_ = lean_ctor_get(v_v_3300_, 4);
v_leInst_x3f_3306_ = lean_ctor_get(v_v_3300_, 5);
v_ltInst_x3f_3307_ = lean_ctor_get(v_v_3300_, 6);
v_lawfulOrderLTInst_x3f_3308_ = lean_ctor_get(v_v_3300_, 7);
v_isPreorderInst_x3f_3309_ = lean_ctor_get(v_v_3300_, 8);
v_orderedAddInst_x3f_3310_ = lean_ctor_get(v_v_3300_, 9);
v_isLinearInst_x3f_3311_ = lean_ctor_get(v_v_3300_, 10);
v_noNatDivInst_x3f_3312_ = lean_ctor_get(v_v_3300_, 11);
v_ringInst_x3f_3313_ = lean_ctor_get(v_v_3300_, 12);
v_commRingInst_x3f_3314_ = lean_ctor_get(v_v_3300_, 13);
v_orderedRingInst_x3f_3315_ = lean_ctor_get(v_v_3300_, 14);
v_fieldInst_x3f_3316_ = lean_ctor_get(v_v_3300_, 15);
v_charInst_x3f_3317_ = lean_ctor_get(v_v_3300_, 16);
v_zero_3318_ = lean_ctor_get(v_v_3300_, 17);
v_ofNatZero_3319_ = lean_ctor_get(v_v_3300_, 18);
v_one_x3f_3320_ = lean_ctor_get(v_v_3300_, 19);
v_leFn_x3f_3321_ = lean_ctor_get(v_v_3300_, 20);
v_ltFn_x3f_3322_ = lean_ctor_get(v_v_3300_, 21);
v_addFn_3323_ = lean_ctor_get(v_v_3300_, 22);
v_zsmulFn_3324_ = lean_ctor_get(v_v_3300_, 23);
v_nsmulFn_3325_ = lean_ctor_get(v_v_3300_, 24);
v_zsmulFn_x3f_3326_ = lean_ctor_get(v_v_3300_, 25);
v_nsmulFn_x3f_3327_ = lean_ctor_get(v_v_3300_, 26);
v_homomulFn_x3f_3328_ = lean_ctor_get(v_v_3300_, 27);
v_subFn_3329_ = lean_ctor_get(v_v_3300_, 28);
v_negFn_3330_ = lean_ctor_get(v_v_3300_, 29);
v_vars_3331_ = lean_ctor_get(v_v_3300_, 30);
v_varMap_3332_ = lean_ctor_get(v_v_3300_, 31);
v_lowers_3333_ = lean_ctor_get(v_v_3300_, 32);
v_uppers_3334_ = lean_ctor_get(v_v_3300_, 33);
v_diseqs_3335_ = lean_ctor_get(v_v_3300_, 34);
v_assignment_3336_ = lean_ctor_get(v_v_3300_, 35);
v_caseSplits_3337_ = lean_ctor_get_uint8(v_v_3300_, sizeof(void*)*42);
v_conflict_x3f_3338_ = lean_ctor_get(v_v_3300_, 36);
v_diseqSplits_3339_ = lean_ctor_get(v_v_3300_, 37);
v_elimEqs_3340_ = lean_ctor_get(v_v_3300_, 38);
v_elimStack_3341_ = lean_ctor_get(v_v_3300_, 39);
v_occurs_3342_ = lean_ctor_get(v_v_3300_, 40);
v_ignored_3343_ = lean_ctor_get(v_v_3300_, 41);
v_isSharedCheck_3358_ = !lean_is_exclusive(v_v_3300_);
if (v_isSharedCheck_3358_ == 0)
{
v___x_3345_ = v_v_3300_;
v_isShared_3346_ = v_isSharedCheck_3358_;
goto v_resetjp_3344_;
}
else
{
lean_inc(v_ignored_3343_);
lean_inc(v_occurs_3342_);
lean_inc(v_elimStack_3341_);
lean_inc(v_elimEqs_3340_);
lean_inc(v_diseqSplits_3339_);
lean_inc(v_conflict_x3f_3338_);
lean_inc(v_assignment_3336_);
lean_inc(v_diseqs_3335_);
lean_inc(v_uppers_3334_);
lean_inc(v_lowers_3333_);
lean_inc(v_varMap_3332_);
lean_inc(v_vars_3331_);
lean_inc(v_negFn_3330_);
lean_inc(v_subFn_3329_);
lean_inc(v_homomulFn_x3f_3328_);
lean_inc(v_nsmulFn_x3f_3327_);
lean_inc(v_zsmulFn_x3f_3326_);
lean_inc(v_nsmulFn_3325_);
lean_inc(v_zsmulFn_3324_);
lean_inc(v_addFn_3323_);
lean_inc(v_ltFn_x3f_3322_);
lean_inc(v_leFn_x3f_3321_);
lean_inc(v_one_x3f_3320_);
lean_inc(v_ofNatZero_3319_);
lean_inc(v_zero_3318_);
lean_inc(v_charInst_x3f_3317_);
lean_inc(v_fieldInst_x3f_3316_);
lean_inc(v_orderedRingInst_x3f_3315_);
lean_inc(v_commRingInst_x3f_3314_);
lean_inc(v_ringInst_x3f_3313_);
lean_inc(v_noNatDivInst_x3f_3312_);
lean_inc(v_isLinearInst_x3f_3311_);
lean_inc(v_orderedAddInst_x3f_3310_);
lean_inc(v_isPreorderInst_x3f_3309_);
lean_inc(v_lawfulOrderLTInst_x3f_3308_);
lean_inc(v_ltInst_x3f_3307_);
lean_inc(v_leInst_x3f_3306_);
lean_inc(v_intModuleInst_3305_);
lean_inc(v_u_3304_);
lean_inc(v_type_3303_);
lean_inc(v_ringId_x3f_3302_);
lean_inc(v_id_3301_);
lean_dec(v_v_3300_);
v___x_3345_ = lean_box(0);
v_isShared_3346_ = v_isSharedCheck_3358_;
goto v_resetjp_3344_;
}
v_resetjp_3344_:
{
lean_object* v___x_3347_; lean_object* v_xs_x27_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3352_; 
v___x_3347_ = lean_box(0);
v_xs_x27_3348_ = lean_array_fset(v_structs_3287_, v_a_3284_, v___x_3347_);
v___x_3349_ = lean_box(1);
v___x_3350_ = l_Lean_PersistentArray_set___redArg(v_occurs_3342_, v_x_3285_, v___x_3349_);
if (v_isShared_3346_ == 0)
{
lean_ctor_set(v___x_3345_, 40, v___x_3350_);
v___x_3352_ = v___x_3345_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3357_; 
v_reuseFailAlloc_3357_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3357_, 0, v_id_3301_);
lean_ctor_set(v_reuseFailAlloc_3357_, 1, v_ringId_x3f_3302_);
lean_ctor_set(v_reuseFailAlloc_3357_, 2, v_type_3303_);
lean_ctor_set(v_reuseFailAlloc_3357_, 3, v_u_3304_);
lean_ctor_set(v_reuseFailAlloc_3357_, 4, v_intModuleInst_3305_);
lean_ctor_set(v_reuseFailAlloc_3357_, 5, v_leInst_x3f_3306_);
lean_ctor_set(v_reuseFailAlloc_3357_, 6, v_ltInst_x3f_3307_);
lean_ctor_set(v_reuseFailAlloc_3357_, 7, v_lawfulOrderLTInst_x3f_3308_);
lean_ctor_set(v_reuseFailAlloc_3357_, 8, v_isPreorderInst_x3f_3309_);
lean_ctor_set(v_reuseFailAlloc_3357_, 9, v_orderedAddInst_x3f_3310_);
lean_ctor_set(v_reuseFailAlloc_3357_, 10, v_isLinearInst_x3f_3311_);
lean_ctor_set(v_reuseFailAlloc_3357_, 11, v_noNatDivInst_x3f_3312_);
lean_ctor_set(v_reuseFailAlloc_3357_, 12, v_ringInst_x3f_3313_);
lean_ctor_set(v_reuseFailAlloc_3357_, 13, v_commRingInst_x3f_3314_);
lean_ctor_set(v_reuseFailAlloc_3357_, 14, v_orderedRingInst_x3f_3315_);
lean_ctor_set(v_reuseFailAlloc_3357_, 15, v_fieldInst_x3f_3316_);
lean_ctor_set(v_reuseFailAlloc_3357_, 16, v_charInst_x3f_3317_);
lean_ctor_set(v_reuseFailAlloc_3357_, 17, v_zero_3318_);
lean_ctor_set(v_reuseFailAlloc_3357_, 18, v_ofNatZero_3319_);
lean_ctor_set(v_reuseFailAlloc_3357_, 19, v_one_x3f_3320_);
lean_ctor_set(v_reuseFailAlloc_3357_, 20, v_leFn_x3f_3321_);
lean_ctor_set(v_reuseFailAlloc_3357_, 21, v_ltFn_x3f_3322_);
lean_ctor_set(v_reuseFailAlloc_3357_, 22, v_addFn_3323_);
lean_ctor_set(v_reuseFailAlloc_3357_, 23, v_zsmulFn_3324_);
lean_ctor_set(v_reuseFailAlloc_3357_, 24, v_nsmulFn_3325_);
lean_ctor_set(v_reuseFailAlloc_3357_, 25, v_zsmulFn_x3f_3326_);
lean_ctor_set(v_reuseFailAlloc_3357_, 26, v_nsmulFn_x3f_3327_);
lean_ctor_set(v_reuseFailAlloc_3357_, 27, v_homomulFn_x3f_3328_);
lean_ctor_set(v_reuseFailAlloc_3357_, 28, v_subFn_3329_);
lean_ctor_set(v_reuseFailAlloc_3357_, 29, v_negFn_3330_);
lean_ctor_set(v_reuseFailAlloc_3357_, 30, v_vars_3331_);
lean_ctor_set(v_reuseFailAlloc_3357_, 31, v_varMap_3332_);
lean_ctor_set(v_reuseFailAlloc_3357_, 32, v_lowers_3333_);
lean_ctor_set(v_reuseFailAlloc_3357_, 33, v_uppers_3334_);
lean_ctor_set(v_reuseFailAlloc_3357_, 34, v_diseqs_3335_);
lean_ctor_set(v_reuseFailAlloc_3357_, 35, v_assignment_3336_);
lean_ctor_set(v_reuseFailAlloc_3357_, 36, v_conflict_x3f_3338_);
lean_ctor_set(v_reuseFailAlloc_3357_, 37, v_diseqSplits_3339_);
lean_ctor_set(v_reuseFailAlloc_3357_, 38, v_elimEqs_3340_);
lean_ctor_set(v_reuseFailAlloc_3357_, 39, v_elimStack_3341_);
lean_ctor_set(v_reuseFailAlloc_3357_, 40, v___x_3350_);
lean_ctor_set(v_reuseFailAlloc_3357_, 41, v_ignored_3343_);
lean_ctor_set_uint8(v_reuseFailAlloc_3357_, sizeof(void*)*42, v_caseSplits_3337_);
v___x_3352_ = v_reuseFailAlloc_3357_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
lean_object* v___x_3353_; lean_object* v___x_3355_; 
v___x_3353_ = lean_array_fset(v_xs_x27_3348_, v_a_3284_, v___x_3352_);
if (v_isShared_3299_ == 0)
{
lean_ctor_set(v___x_3298_, 0, v___x_3353_);
v___x_3355_ = v___x_3298_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v___x_3353_);
lean_ctor_set(v_reuseFailAlloc_3356_, 1, v_typeIdOf_3288_);
lean_ctor_set(v_reuseFailAlloc_3356_, 2, v_exprToStructId_3289_);
lean_ctor_set(v_reuseFailAlloc_3356_, 3, v_exprToStructIdEntries_3290_);
lean_ctor_set(v_reuseFailAlloc_3356_, 4, v_forbiddenNatModules_3291_);
lean_ctor_set(v_reuseFailAlloc_3356_, 5, v_natStructs_3292_);
lean_ctor_set(v_reuseFailAlloc_3356_, 6, v_natTypeIdOf_3293_);
lean_ctor_set(v_reuseFailAlloc_3356_, 7, v_exprToNatStructId_3294_);
v___x_3355_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
return v___x_3355_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed(lean_object* v_a_3368_, lean_object* v_x_3369_, lean_object* v_s_3370_){
_start:
{
lean_object* v_res_3371_; 
v_res_3371_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0(v_a_3368_, v_x_3369_, v_s_3370_);
lean_dec(v_x_3369_);
lean_dec(v_a_3368_);
return v_res_3371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(lean_object* v_a_3372_, lean_object* v_x_3373_, lean_object* v_c_3374_, lean_object* v_init_3375_, lean_object* v_x_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_){
_start:
{
if (!lean_is_scalar(v_x_3376_))
{
lean_object* v_k_3389_; lean_object* v_l_3390_; lean_object* v_r_3391_; lean_object* v___x_3392_; lean_object* v___y_3393_; uint8_t v___y_3394_; 
v_k_3389_ = lean_ctor_get(v_x_3376_, 1);
lean_inc(v_k_3389_);
v_l_3390_ = lean_ctor_get(v_x_3376_, 3);
lean_inc(v_l_3390_);
v_r_3391_ = lean_ctor_get(v_x_3376_, 4);
lean_inc(v_r_3391_);
lean_dec_ref_known(v_x_3376_, 5);
v___x_3392_ = lean_box(0);
lean_inc_ref(v_c_3374_);
lean_inc(v_x_3373_);
lean_inc(v_a_3372_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_3372_, v_x_3373_, v_c_3374_, v_init_3375_, v_l_3390_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_);
v___y_3393_ = _res.v0;
v___y_3394_ = _res.v1;
}
if (v___y_3394_ == 0)
{
lean_object* v___y_3395_; uint8_t v___y_3396_; 
lean_dec(v___y_3393_);
lean_inc_ref(v_c_3374_);
lean_inc(v_x_3373_);
lean_inc(v_a_3372_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_3372_, v_x_3373_, v_c_3374_, v_k_3389_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_);
v___y_3395_ = _res.v0;
v___y_3396_ = _res.v1;
}
if (v___y_3396_ == 0)
{
lean_dec(v___y_3395_);
v_init_3375_ = v___x_3392_;
v_x_3376_ = v_r_3391_;
goto _start;
}
else
{
uint8_t v_tag_3399_; 
lean_dec(v_r_3391_);
lean_dec_ref(v_c_3374_);
lean_dec(v_x_3373_);
lean_dec(v_a_3372_);
v_tag_3399_ = 1;
struct lean_results_1 _res = {v___y_3395_, v_tag_3399_};
return _res;
}
}
else
{
lean_dec(v_r_3391_);
lean_dec(v_k_3389_);
lean_dec_ref(v_c_3374_);
lean_dec(v_x_3373_);
lean_dec(v_a_3372_);
struct lean_results_1 _res = {v___y_3393_, v___y_3394_};
return _res;
}
}
else
{
lean_object* v___x_3400_; uint8_t v_tag_3401_; 
lean_dec_ref(v_c_3374_);
lean_dec(v_x_3373_);
lean_dec(v_a_3372_);
v___x_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3400_, 0, v_init_3375_);
v_tag_3401_ = 0;
struct lean_results_1 _res = {v___x_3400_, v_tag_3401_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0___boxed(lean_object** _args){
lean_object* v_a_3402_ = _args[0];
lean_object* v_x_3403_ = _args[1];
lean_object* v_c_3404_ = _args[2];
lean_object* v_init_3405_ = _args[3];
lean_object* v_x_3406_ = _args[4];
lean_object* v___y_3407_ = _args[5];
lean_object* v___y_3408_ = _args[6];
lean_object* v___y_3409_ = _args[7];
lean_object* v___y_3410_ = _args[8];
lean_object* v___y_3411_ = _args[9];
lean_object* v___y_3412_ = _args[10];
lean_object* v___y_3413_ = _args[11];
lean_object* v___y_3414_ = _args[12];
lean_object* v___y_3415_ = _args[13];
lean_object* v___y_3416_ = _args[14];
lean_object* v___y_3417_ = _args[15];
lean_object* v___y_3418_ = _args[16];
_start:
{
lean_object* v_res_3419_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_3402_, v_x_3403_, v_c_3404_, v_init_3405_, v_x_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_);
v_res_3419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3419_, 0, _res.v0);
}
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
lean_dec(v___y_3415_);
lean_dec_ref(v___y_3414_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
lean_dec(v___y_3411_);
lean_dec_ref(v___y_3410_);
lean_dec(v___y_3409_);
lean_dec(v___y_3408_);
lean_dec(v___y_3407_);
return v_res_3419_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(lean_object* v_a_3420_, lean_object* v_x_3421_, lean_object* v_c_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_, lean_object* v_a_3425_, lean_object* v_a_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_){
_start:
{
lean_object* v___f_3435_; lean_object* v___y_3436_; uint8_t v___y_3437_; 
lean_inc(v_x_3421_);
lean_inc(v_a_3423_);
v___f_3435_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3435_, 0, v_a_3423_);
lean_closure_set(v___f_3435_, 1, v_x_3421_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_, v_a_3433_);
v___y_3436_ = _res.v0;
v___y_3437_ = _res.v1;
}
if (v___y_3437_ == 0)
{
lean_object* v___y_3439_; lean_object* v_occurs_3450_; lean_object* v_size_3451_; lean_object* v___x_3452_; uint8_t v___x_3453_; 
v_occurs_3450_ = lean_ctor_get(v___y_3436_, 40);
lean_inc_ref(v_occurs_3450_);
lean_dec(v___y_3436_);
v_size_3451_ = lean_ctor_get(v_occurs_3450_, 2);
v___x_3452_ = lean_box(1);
v___x_3453_ = lean_nat_dec_lt(v_x_3421_, v_size_3451_);
if (v___x_3453_ == 0)
{
lean_object* v___x_3454_; 
lean_dec_ref(v_occurs_3450_);
v___x_3454_ = l_outOfBounds___redArg(v___x_3452_);
v___y_3439_ = v___x_3454_;
goto v___jp_3438_;
}
else
{
lean_object* v___x_3455_; 
v___x_3455_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3452_, v_occurs_3450_, v_x_3421_);
lean_dec_ref(v_occurs_3450_);
v___y_3439_ = v___x_3455_;
goto v___jp_3438_;
}
v___jp_3438_:
{
lean_object* v___x_3440_; lean_object* v___y_3441_; uint8_t v___y_3442_; 
v___x_3440_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3440_, v___f_3435_, v_a_3424_);
v___y_3441_ = _res.v0;
v___y_3442_ = _res.v1;
}
if (v___y_3442_ == 0)
{
lean_object* v___y_3443_; uint8_t v___y_3444_; 
lean_dec(v___y_3441_);
lean_inc_ref(v_c_3422_);
lean_inc_n(v_x_3421_, 2);
lean_inc(v_a_3420_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccsAt(v_a_3420_, v_x_3421_, v_c_3422_, v_x_3421_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_, v_a_3433_);
v___y_3443_ = _res.v0;
v___y_3444_ = _res.v1;
}
if (v___y_3444_ == 0)
{
lean_object* v___x_3445_; lean_object* v___y_3446_; uint8_t v___y_3447_; 
lean_dec(v___y_3443_);
v___x_3445_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs_spec__0(v_a_3420_, v_x_3421_, v_c_3422_, v___x_3445_, v___y_3439_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_, v_a_3433_);
v___y_3446_ = _res.v0;
v___y_3447_ = _res.v1;
}
if (v___y_3447_ == 0)
{
uint8_t v_tag_3448_; 
lean_dec(v___y_3446_);
v_tag_3448_ = 0;
struct lean_results_1 _res = {v___x_3445_, v_tag_3448_};
return _res;
}
else
{
uint8_t v_tag_3449_; 
v_tag_3449_ = 1;
struct lean_results_1 _res = {v___y_3446_, v_tag_3449_};
return _res;
}
}
else
{
lean_dec(v___y_3439_);
lean_dec_ref(v_c_3422_);
lean_dec(v_x_3421_);
lean_dec(v_a_3420_);
struct lean_results_1 _res = {v___y_3443_, v___y_3444_};
return _res;
}
}
else
{
lean_dec(v___y_3439_);
lean_dec_ref(v_c_3422_);
lean_dec(v_x_3421_);
lean_dec(v_a_3420_);
struct lean_results_1 _res = {v___y_3441_, v___y_3442_};
return _res;
}
}
}
else
{
uint8_t v_tag_3456_; 
lean_dec_ref(v___f_3435_);
lean_dec_ref(v_c_3422_);
lean_dec(v_x_3421_);
lean_dec(v_a_3420_);
v_tag_3456_ = 1;
struct lean_results_1 _res = {v___y_3436_, v_tag_3456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs___boxed(lean_object* v_a_3457_, lean_object* v_x_3458_, lean_object* v_c_3459_, lean_object* v_a_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_){
_start:
{
lean_object* v_res_3472_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(v_a_3457_, v_x_3458_, v_c_3459_, v_a_3460_, v_a_3461_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_);
v_res_3472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3472_, 0, _res.v0);
}
lean_dec(v_a_3470_);
lean_dec_ref(v_a_3469_);
lean_dec(v_a_3468_);
lean_dec_ref(v_a_3467_);
lean_dec(v_a_3466_);
lean_dec_ref(v_a_3465_);
lean_dec(v_a_3464_);
lean_dec_ref(v_a_3463_);
lean_dec(v_a_3462_);
lean_dec(v_a_3461_);
lean_dec(v_a_3460_);
return v_res_3472_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(lean_object* v_c_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_, lean_object* v_a_3477_, lean_object* v_a_3478_, lean_object* v_a_3479_, lean_object* v_a_3480_, lean_object* v_a_3481_, lean_object* v_a_3482_, lean_object* v_a_3483_, lean_object* v_a_3484_){
_start:
{
lean_object* v_p_3490_; 
v_p_3490_ = lean_ctor_get(v_c_3473_, 0);
if (lean_obj_tag(v_p_3490_) == 1)
{
lean_object* v_k_3491_; lean_object* v_v_3492_; lean_object* v_p_3493_; lean_object* v_y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___x_3522_; lean_object* v___x_3523_; uint8_t v___x_3524_; 
v_k_3491_ = lean_ctor_get(v_p_3490_, 0);
v_v_3492_ = lean_ctor_get(v_p_3490_, 1);
v_p_3493_ = lean_ctor_get(v_p_3490_, 2);
v___x_3522_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__0_spec__0___closed__0);
v___x_3523_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_3524_ = lean_int_dec_eq(v_k_3491_, v___x_3523_);
if (v___x_3524_ == 0)
{
uint8_t v___x_3525_; 
v___x_3525_ = lean_int_dec_eq(v_k_3491_, v___x_3522_);
if (v___x_3525_ == 0)
{
goto v___jp_3486_;
}
else
{
if (lean_obj_tag(v_p_3493_) == 1)
{
lean_object* v_k_3526_; lean_object* v_v_3527_; lean_object* v_p_3528_; uint8_t v___x_3529_; 
v_k_3526_ = lean_ctor_get(v_p_3493_, 0);
v_v_3527_ = lean_ctor_get(v_p_3493_, 1);
v_p_3528_ = lean_ctor_get(v_p_3493_, 2);
v___x_3529_ = lean_int_dec_eq(v_k_3526_, v___x_3523_);
if (v___x_3529_ == 0)
{
goto v___jp_3486_;
}
else
{
if (lean_obj_tag(v_p_3528_) == 0)
{
v_y_3495_ = v_v_3527_;
v___y_3496_ = v_a_3474_;
v___y_3497_ = v_a_3475_;
v___y_3498_ = v_a_3476_;
v___y_3499_ = v_a_3477_;
v___y_3500_ = v_a_3478_;
v___y_3501_ = v_a_3479_;
v___y_3502_ = v_a_3480_;
v___y_3503_ = v_a_3481_;
v___y_3504_ = v_a_3482_;
v___y_3505_ = v_a_3483_;
v___y_3506_ = v_a_3484_;
goto v___jp_3494_;
}
else
{
goto v___jp_3486_;
}
}
}
else
{
goto v___jp_3486_;
}
}
}
else
{
if (lean_obj_tag(v_p_3493_) == 1)
{
lean_object* v_k_3530_; lean_object* v_v_3531_; lean_object* v_p_3532_; uint8_t v___x_3533_; 
v_k_3530_ = lean_ctor_get(v_p_3493_, 0);
v_v_3531_ = lean_ctor_get(v_p_3493_, 1);
v_p_3532_ = lean_ctor_get(v_p_3493_, 2);
v___x_3533_ = lean_int_dec_eq(v_k_3530_, v___x_3522_);
if (v___x_3533_ == 0)
{
goto v___jp_3486_;
}
else
{
if (lean_obj_tag(v_p_3532_) == 0)
{
v_y_3495_ = v_v_3531_;
v___y_3496_ = v_a_3474_;
v___y_3497_ = v_a_3475_;
v___y_3498_ = v_a_3476_;
v___y_3499_ = v_a_3477_;
v___y_3500_ = v_a_3478_;
v___y_3501_ = v_a_3479_;
v___y_3502_ = v_a_3480_;
v___y_3503_ = v_a_3481_;
v___y_3504_ = v_a_3482_;
v___y_3505_ = v_a_3483_;
v___y_3506_ = v_a_3484_;
goto v___jp_3494_;
}
else
{
goto v___jp_3486_;
}
}
}
else
{
goto v___jp_3486_;
}
}
v___jp_3494_:
{
lean_object* v___y_3507_; uint8_t v___y_3508_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_v_3492_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_);
v___y_3507_ = _res.v0;
v___y_3508_ = _res.v1;
}
if (v___y_3508_ == 0)
{
lean_object* v___y_3509_; uint8_t v___y_3510_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_);
v___y_3509_ = _res.v0;
v___y_3510_ = _res.v1;
}
if (v___y_3510_ == 0)
{
lean_object* v___y_3511_; uint8_t v___y_3512_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___y_3507_, v___y_3509_, v___y_3497_);
v___y_3511_ = _res.v0;
v___y_3512_ = _res.v1;
}
lean_dec(v___y_3509_);
lean_dec(v___y_3507_);
if (v___y_3512_ == 0)
{
uint8_t v___x_3513_; 
v___x_3513_ = lean_unbox(v___y_3511_);
lean_dec(v___y_3511_);
if (v___x_3513_ == 0)
{
uint8_t v___x_3514_; uint8_t v_tag_3515_; lean_object* v___x_3516_; 
v___x_3514_ = 1;
v_tag_3515_ = 0;
v___x_3516_ = lean_box(v___x_3514_);
struct lean_results_1 _res = {v___x_3516_, v_tag_3515_};
return _res;
}
else
{
uint8_t v___x_3517_; uint8_t v_tag_3518_; lean_object* v___x_3519_; 
v___x_3517_ = 0;
v_tag_3518_ = 0;
v___x_3519_ = lean_box(v___x_3517_);
struct lean_results_1 _res = {v___x_3519_, v_tag_3518_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3511_, v___y_3512_};
return _res;
}
}
else
{
uint8_t v_tag_3520_; 
lean_dec(v___y_3507_);
v_tag_3520_ = 1;
struct lean_results_1 _res = {v___y_3509_, v_tag_3520_};
return _res;
}
}
else
{
uint8_t v_tag_3521_; 
v_tag_3521_ = 1;
struct lean_results_1 _res = {v___y_3507_, v_tag_3521_};
return _res;
}
}
}
else
{
goto v___jp_3486_;
}
v___jp_3486_:
{
uint8_t v___x_3487_; uint8_t v_tag_3488_; lean_object* v___x_3489_; 
v___x_3487_ = 0;
v_tag_3488_ = 0;
v___x_3489_ = lean_box(v___x_3487_);
struct lean_results_1 _res = {v___x_3489_, v_tag_3488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq___boxed(lean_object* v_c_3534_, lean_object* v_a_3535_, lean_object* v_a_3536_, lean_object* v_a_3537_, lean_object* v_a_3538_, lean_object* v_a_3539_, lean_object* v_a_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_){
_start:
{
lean_object* v_res_3547_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(v_c_3534_, v_a_3535_, v_a_3536_, v_a_3537_, v_a_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_, v_a_3545_);
v_res_3547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3547_, 0, _res.v0);
}
lean_dec(v_a_3545_);
lean_dec_ref(v_a_3544_);
lean_dec(v_a_3543_);
lean_dec_ref(v_a_3542_);
lean_dec(v_a_3541_);
lean_dec_ref(v_a_3540_);
lean_dec(v_a_3539_);
lean_dec_ref(v_a_3538_);
lean_dec(v_a_3537_);
lean_dec(v_a_3536_);
lean_dec(v_a_3535_);
lean_dec_ref(v_c_3534_);
return v_res_3547_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(lean_object* v_c_3548_){
_start:
{
lean_object* v_p_3550_; 
v_p_3550_ = lean_ctor_get(v_c_3548_, 0);
if (lean_obj_tag(v_p_3550_) == 1)
{
lean_object* v_k_3551_; lean_object* v___x_3552_; uint8_t v___x_3553_; 
v_k_3551_ = lean_ctor_get(v_p_3550_, 0);
v___x_3552_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_applyEq_x3f___closed__0);
v___x_3553_ = lean_int_dec_lt(v_k_3551_, v___x_3552_);
if (v___x_3553_ == 0)
{
uint8_t v_tag_3554_; 
v_tag_3554_ = 0;
struct lean_results_1 _res = {v_c_3548_, v_tag_3554_};
return _res;
}
else
{
lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; uint8_t v_tag_3559_; 
v___x_3555_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
lean_inc_ref(v_p_3550_);
v___x_3556_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3550_, v___x_3555_);
v___x_3557_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3557_, 0, v_c_3548_);
v___x_3558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3558_, 0, v___x_3556_);
lean_ctor_set(v___x_3558_, 1, v___x_3557_);
v_tag_3559_ = 0;
struct lean_results_1 _res = {v___x_3558_, v_tag_3559_};
return _res;
}
}
else
{
uint8_t v_tag_3560_; 
v_tag_3560_ = 0;
struct lean_results_1 _res = {v_c_3548_, v_tag_3560_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg___boxed(lean_object* v_c_3561_, lean_object* v_a_3562_){
_start:
{
lean_object* v_res_3563_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v_c_3561_);
v_res_3563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3563_, 0, _res.v0);
}
return v_res_3563_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(lean_object* v_c_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_, lean_object* v_a_3575_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v_c_3564_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___boxed(lean_object* v_c_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_){
_start:
{
lean_object* v_res_3592_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos(v_c_3579_, v_a_3580_, v_a_3581_, v_a_3582_, v_a_3583_, v_a_3584_, v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_);
v_res_3592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3592_, 0, _res.v0);
}
lean_dec(v_a_3590_);
lean_dec_ref(v_a_3589_);
lean_dec(v_a_3588_);
lean_dec_ref(v_a_3587_);
lean_dec(v_a_3586_);
lean_dec_ref(v_a_3585_);
lean_dec(v_a_3584_);
lean_dec_ref(v_a_3583_);
lean_dec(v_a_3582_);
lean_dec(v_a_3581_);
lean_dec(v_a_3580_);
return v_res_3592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0(lean_object* v___y_3593_, lean_object* v_snd_3594_, lean_object* v_fst_3595_, lean_object* v_s_3596_){
_start:
{
lean_object* v_structs_3597_; lean_object* v_typeIdOf_3598_; lean_object* v_exprToStructId_3599_; lean_object* v_exprToStructIdEntries_3600_; lean_object* v_forbiddenNatModules_3601_; lean_object* v_natStructs_3602_; lean_object* v_natTypeIdOf_3603_; lean_object* v_exprToNatStructId_3604_; lean_object* v___x_3605_; uint8_t v___x_3606_; 
v_structs_3597_ = lean_ctor_get(v_s_3596_, 0);
v_typeIdOf_3598_ = lean_ctor_get(v_s_3596_, 1);
v_exprToStructId_3599_ = lean_ctor_get(v_s_3596_, 2);
v_exprToStructIdEntries_3600_ = lean_ctor_get(v_s_3596_, 3);
v_forbiddenNatModules_3601_ = lean_ctor_get(v_s_3596_, 4);
v_natStructs_3602_ = lean_ctor_get(v_s_3596_, 5);
v_natTypeIdOf_3603_ = lean_ctor_get(v_s_3596_, 6);
v_exprToNatStructId_3604_ = lean_ctor_get(v_s_3596_, 7);
v___x_3605_ = lean_array_get_size(v_structs_3597_);
v___x_3606_ = lean_nat_dec_lt(v___y_3593_, v___x_3605_);
if (v___x_3606_ == 0)
{
lean_dec(v_fst_3595_);
lean_dec_ref(v_snd_3594_);
return v_s_3596_;
}
else
{
lean_object* v___x_3608_; uint8_t v_isShared_3609_; uint8_t v_isSharedCheck_3670_; 
lean_inc_ref(v_exprToNatStructId_3604_);
lean_inc_ref(v_natTypeIdOf_3603_);
lean_inc_ref(v_natStructs_3602_);
lean_inc_ref(v_forbiddenNatModules_3601_);
lean_inc_ref(v_exprToStructIdEntries_3600_);
lean_inc_ref(v_exprToStructId_3599_);
lean_inc_ref(v_typeIdOf_3598_);
lean_inc_ref(v_structs_3597_);
v_isSharedCheck_3670_ = !lean_is_exclusive(v_s_3596_);
if (v_isSharedCheck_3670_ == 0)
{
lean_object* v_unused_3671_; lean_object* v_unused_3672_; lean_object* v_unused_3673_; lean_object* v_unused_3674_; lean_object* v_unused_3675_; lean_object* v_unused_3676_; lean_object* v_unused_3677_; lean_object* v_unused_3678_; 
v_unused_3671_ = lean_ctor_get(v_s_3596_, 7);
lean_dec(v_unused_3671_);
v_unused_3672_ = lean_ctor_get(v_s_3596_, 6);
lean_dec(v_unused_3672_);
v_unused_3673_ = lean_ctor_get(v_s_3596_, 5);
lean_dec(v_unused_3673_);
v_unused_3674_ = lean_ctor_get(v_s_3596_, 4);
lean_dec(v_unused_3674_);
v_unused_3675_ = lean_ctor_get(v_s_3596_, 3);
lean_dec(v_unused_3675_);
v_unused_3676_ = lean_ctor_get(v_s_3596_, 2);
lean_dec(v_unused_3676_);
v_unused_3677_ = lean_ctor_get(v_s_3596_, 1);
lean_dec(v_unused_3677_);
v_unused_3678_ = lean_ctor_get(v_s_3596_, 0);
lean_dec(v_unused_3678_);
v___x_3608_ = v_s_3596_;
v_isShared_3609_ = v_isSharedCheck_3670_;
goto v_resetjp_3607_;
}
else
{
lean_dec(v_s_3596_);
v___x_3608_ = lean_box(0);
v_isShared_3609_ = v_isSharedCheck_3670_;
goto v_resetjp_3607_;
}
v_resetjp_3607_:
{
lean_object* v_v_3610_; lean_object* v_id_3611_; lean_object* v_ringId_x3f_3612_; lean_object* v_type_3613_; lean_object* v_u_3614_; lean_object* v_intModuleInst_3615_; lean_object* v_leInst_x3f_3616_; lean_object* v_ltInst_x3f_3617_; lean_object* v_lawfulOrderLTInst_x3f_3618_; lean_object* v_isPreorderInst_x3f_3619_; lean_object* v_orderedAddInst_x3f_3620_; lean_object* v_isLinearInst_x3f_3621_; lean_object* v_noNatDivInst_x3f_3622_; lean_object* v_ringInst_x3f_3623_; lean_object* v_commRingInst_x3f_3624_; lean_object* v_orderedRingInst_x3f_3625_; lean_object* v_fieldInst_x3f_3626_; lean_object* v_charInst_x3f_3627_; lean_object* v_zero_3628_; lean_object* v_ofNatZero_3629_; lean_object* v_one_x3f_3630_; lean_object* v_leFn_x3f_3631_; lean_object* v_ltFn_x3f_3632_; lean_object* v_addFn_3633_; lean_object* v_zsmulFn_3634_; lean_object* v_nsmulFn_3635_; lean_object* v_zsmulFn_x3f_3636_; lean_object* v_nsmulFn_x3f_3637_; lean_object* v_homomulFn_x3f_3638_; lean_object* v_subFn_3639_; lean_object* v_negFn_3640_; lean_object* v_vars_3641_; lean_object* v_varMap_3642_; lean_object* v_lowers_3643_; lean_object* v_uppers_3644_; lean_object* v_diseqs_3645_; lean_object* v_assignment_3646_; uint8_t v_caseSplits_3647_; lean_object* v_conflict_x3f_3648_; lean_object* v_diseqSplits_3649_; lean_object* v_elimEqs_3650_; lean_object* v_elimStack_3651_; lean_object* v_occurs_3652_; lean_object* v_ignored_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3669_; 
v_v_3610_ = lean_array_fget(v_structs_3597_, v___y_3593_);
v_id_3611_ = lean_ctor_get(v_v_3610_, 0);
v_ringId_x3f_3612_ = lean_ctor_get(v_v_3610_, 1);
v_type_3613_ = lean_ctor_get(v_v_3610_, 2);
v_u_3614_ = lean_ctor_get(v_v_3610_, 3);
v_intModuleInst_3615_ = lean_ctor_get(v_v_3610_, 4);
v_leInst_x3f_3616_ = lean_ctor_get(v_v_3610_, 5);
v_ltInst_x3f_3617_ = lean_ctor_get(v_v_3610_, 6);
v_lawfulOrderLTInst_x3f_3618_ = lean_ctor_get(v_v_3610_, 7);
v_isPreorderInst_x3f_3619_ = lean_ctor_get(v_v_3610_, 8);
v_orderedAddInst_x3f_3620_ = lean_ctor_get(v_v_3610_, 9);
v_isLinearInst_x3f_3621_ = lean_ctor_get(v_v_3610_, 10);
v_noNatDivInst_x3f_3622_ = lean_ctor_get(v_v_3610_, 11);
v_ringInst_x3f_3623_ = lean_ctor_get(v_v_3610_, 12);
v_commRingInst_x3f_3624_ = lean_ctor_get(v_v_3610_, 13);
v_orderedRingInst_x3f_3625_ = lean_ctor_get(v_v_3610_, 14);
v_fieldInst_x3f_3626_ = lean_ctor_get(v_v_3610_, 15);
v_charInst_x3f_3627_ = lean_ctor_get(v_v_3610_, 16);
v_zero_3628_ = lean_ctor_get(v_v_3610_, 17);
v_ofNatZero_3629_ = lean_ctor_get(v_v_3610_, 18);
v_one_x3f_3630_ = lean_ctor_get(v_v_3610_, 19);
v_leFn_x3f_3631_ = lean_ctor_get(v_v_3610_, 20);
v_ltFn_x3f_3632_ = lean_ctor_get(v_v_3610_, 21);
v_addFn_3633_ = lean_ctor_get(v_v_3610_, 22);
v_zsmulFn_3634_ = lean_ctor_get(v_v_3610_, 23);
v_nsmulFn_3635_ = lean_ctor_get(v_v_3610_, 24);
v_zsmulFn_x3f_3636_ = lean_ctor_get(v_v_3610_, 25);
v_nsmulFn_x3f_3637_ = lean_ctor_get(v_v_3610_, 26);
v_homomulFn_x3f_3638_ = lean_ctor_get(v_v_3610_, 27);
v_subFn_3639_ = lean_ctor_get(v_v_3610_, 28);
v_negFn_3640_ = lean_ctor_get(v_v_3610_, 29);
v_vars_3641_ = lean_ctor_get(v_v_3610_, 30);
v_varMap_3642_ = lean_ctor_get(v_v_3610_, 31);
v_lowers_3643_ = lean_ctor_get(v_v_3610_, 32);
v_uppers_3644_ = lean_ctor_get(v_v_3610_, 33);
v_diseqs_3645_ = lean_ctor_get(v_v_3610_, 34);
v_assignment_3646_ = lean_ctor_get(v_v_3610_, 35);
v_caseSplits_3647_ = lean_ctor_get_uint8(v_v_3610_, sizeof(void*)*42);
v_conflict_x3f_3648_ = lean_ctor_get(v_v_3610_, 36);
v_diseqSplits_3649_ = lean_ctor_get(v_v_3610_, 37);
v_elimEqs_3650_ = lean_ctor_get(v_v_3610_, 38);
v_elimStack_3651_ = lean_ctor_get(v_v_3610_, 39);
v_occurs_3652_ = lean_ctor_get(v_v_3610_, 40);
v_ignored_3653_ = lean_ctor_get(v_v_3610_, 41);
v_isSharedCheck_3669_ = !lean_is_exclusive(v_v_3610_);
if (v_isSharedCheck_3669_ == 0)
{
v___x_3655_ = v_v_3610_;
v_isShared_3656_ = v_isSharedCheck_3669_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_ignored_3653_);
lean_inc(v_occurs_3652_);
lean_inc(v_elimStack_3651_);
lean_inc(v_elimEqs_3650_);
lean_inc(v_diseqSplits_3649_);
lean_inc(v_conflict_x3f_3648_);
lean_inc(v_assignment_3646_);
lean_inc(v_diseqs_3645_);
lean_inc(v_uppers_3644_);
lean_inc(v_lowers_3643_);
lean_inc(v_varMap_3642_);
lean_inc(v_vars_3641_);
lean_inc(v_negFn_3640_);
lean_inc(v_subFn_3639_);
lean_inc(v_homomulFn_x3f_3638_);
lean_inc(v_nsmulFn_x3f_3637_);
lean_inc(v_zsmulFn_x3f_3636_);
lean_inc(v_nsmulFn_3635_);
lean_inc(v_zsmulFn_3634_);
lean_inc(v_addFn_3633_);
lean_inc(v_ltFn_x3f_3632_);
lean_inc(v_leFn_x3f_3631_);
lean_inc(v_one_x3f_3630_);
lean_inc(v_ofNatZero_3629_);
lean_inc(v_zero_3628_);
lean_inc(v_charInst_x3f_3627_);
lean_inc(v_fieldInst_x3f_3626_);
lean_inc(v_orderedRingInst_x3f_3625_);
lean_inc(v_commRingInst_x3f_3624_);
lean_inc(v_ringInst_x3f_3623_);
lean_inc(v_noNatDivInst_x3f_3622_);
lean_inc(v_isLinearInst_x3f_3621_);
lean_inc(v_orderedAddInst_x3f_3620_);
lean_inc(v_isPreorderInst_x3f_3619_);
lean_inc(v_lawfulOrderLTInst_x3f_3618_);
lean_inc(v_ltInst_x3f_3617_);
lean_inc(v_leInst_x3f_3616_);
lean_inc(v_intModuleInst_3615_);
lean_inc(v_u_3614_);
lean_inc(v_type_3613_);
lean_inc(v_ringId_x3f_3612_);
lean_inc(v_id_3611_);
lean_dec(v_v_3610_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3669_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v___x_3657_; lean_object* v_xs_x27_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3663_; 
v___x_3657_ = lean_box(0);
v_xs_x27_3658_ = lean_array_fset(v_structs_3597_, v___y_3593_, v___x_3657_);
v___x_3659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3659_, 0, v_snd_3594_);
v___x_3660_ = l_Lean_PersistentArray_set___redArg(v_elimEqs_3650_, v_fst_3595_, v___x_3659_);
v___x_3661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3661_, 0, v_fst_3595_);
lean_ctor_set(v___x_3661_, 1, v_elimStack_3651_);
if (v_isShared_3656_ == 0)
{
lean_ctor_set(v___x_3655_, 39, v___x_3661_);
lean_ctor_set(v___x_3655_, 38, v___x_3660_);
v___x_3663_ = v___x_3655_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v_id_3611_);
lean_ctor_set(v_reuseFailAlloc_3668_, 1, v_ringId_x3f_3612_);
lean_ctor_set(v_reuseFailAlloc_3668_, 2, v_type_3613_);
lean_ctor_set(v_reuseFailAlloc_3668_, 3, v_u_3614_);
lean_ctor_set(v_reuseFailAlloc_3668_, 4, v_intModuleInst_3615_);
lean_ctor_set(v_reuseFailAlloc_3668_, 5, v_leInst_x3f_3616_);
lean_ctor_set(v_reuseFailAlloc_3668_, 6, v_ltInst_x3f_3617_);
lean_ctor_set(v_reuseFailAlloc_3668_, 7, v_lawfulOrderLTInst_x3f_3618_);
lean_ctor_set(v_reuseFailAlloc_3668_, 8, v_isPreorderInst_x3f_3619_);
lean_ctor_set(v_reuseFailAlloc_3668_, 9, v_orderedAddInst_x3f_3620_);
lean_ctor_set(v_reuseFailAlloc_3668_, 10, v_isLinearInst_x3f_3621_);
lean_ctor_set(v_reuseFailAlloc_3668_, 11, v_noNatDivInst_x3f_3622_);
lean_ctor_set(v_reuseFailAlloc_3668_, 12, v_ringInst_x3f_3623_);
lean_ctor_set(v_reuseFailAlloc_3668_, 13, v_commRingInst_x3f_3624_);
lean_ctor_set(v_reuseFailAlloc_3668_, 14, v_orderedRingInst_x3f_3625_);
lean_ctor_set(v_reuseFailAlloc_3668_, 15, v_fieldInst_x3f_3626_);
lean_ctor_set(v_reuseFailAlloc_3668_, 16, v_charInst_x3f_3627_);
lean_ctor_set(v_reuseFailAlloc_3668_, 17, v_zero_3628_);
lean_ctor_set(v_reuseFailAlloc_3668_, 18, v_ofNatZero_3629_);
lean_ctor_set(v_reuseFailAlloc_3668_, 19, v_one_x3f_3630_);
lean_ctor_set(v_reuseFailAlloc_3668_, 20, v_leFn_x3f_3631_);
lean_ctor_set(v_reuseFailAlloc_3668_, 21, v_ltFn_x3f_3632_);
lean_ctor_set(v_reuseFailAlloc_3668_, 22, v_addFn_3633_);
lean_ctor_set(v_reuseFailAlloc_3668_, 23, v_zsmulFn_3634_);
lean_ctor_set(v_reuseFailAlloc_3668_, 24, v_nsmulFn_3635_);
lean_ctor_set(v_reuseFailAlloc_3668_, 25, v_zsmulFn_x3f_3636_);
lean_ctor_set(v_reuseFailAlloc_3668_, 26, v_nsmulFn_x3f_3637_);
lean_ctor_set(v_reuseFailAlloc_3668_, 27, v_homomulFn_x3f_3638_);
lean_ctor_set(v_reuseFailAlloc_3668_, 28, v_subFn_3639_);
lean_ctor_set(v_reuseFailAlloc_3668_, 29, v_negFn_3640_);
lean_ctor_set(v_reuseFailAlloc_3668_, 30, v_vars_3641_);
lean_ctor_set(v_reuseFailAlloc_3668_, 31, v_varMap_3642_);
lean_ctor_set(v_reuseFailAlloc_3668_, 32, v_lowers_3643_);
lean_ctor_set(v_reuseFailAlloc_3668_, 33, v_uppers_3644_);
lean_ctor_set(v_reuseFailAlloc_3668_, 34, v_diseqs_3645_);
lean_ctor_set(v_reuseFailAlloc_3668_, 35, v_assignment_3646_);
lean_ctor_set(v_reuseFailAlloc_3668_, 36, v_conflict_x3f_3648_);
lean_ctor_set(v_reuseFailAlloc_3668_, 37, v_diseqSplits_3649_);
lean_ctor_set(v_reuseFailAlloc_3668_, 38, v___x_3660_);
lean_ctor_set(v_reuseFailAlloc_3668_, 39, v___x_3661_);
lean_ctor_set(v_reuseFailAlloc_3668_, 40, v_occurs_3652_);
lean_ctor_set(v_reuseFailAlloc_3668_, 41, v_ignored_3653_);
lean_ctor_set_uint8(v_reuseFailAlloc_3668_, sizeof(void*)*42, v_caseSplits_3647_);
v___x_3663_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
lean_object* v___x_3664_; lean_object* v___x_3666_; 
v___x_3664_ = lean_array_fset(v_xs_x27_3658_, v___y_3593_, v___x_3663_);
if (v_isShared_3609_ == 0)
{
lean_ctor_set(v___x_3608_, 0, v___x_3664_);
v___x_3666_ = v___x_3608_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v___x_3664_);
lean_ctor_set(v_reuseFailAlloc_3667_, 1, v_typeIdOf_3598_);
lean_ctor_set(v_reuseFailAlloc_3667_, 2, v_exprToStructId_3599_);
lean_ctor_set(v_reuseFailAlloc_3667_, 3, v_exprToStructIdEntries_3600_);
lean_ctor_set(v_reuseFailAlloc_3667_, 4, v_forbiddenNatModules_3601_);
lean_ctor_set(v_reuseFailAlloc_3667_, 5, v_natStructs_3602_);
lean_ctor_set(v_reuseFailAlloc_3667_, 6, v_natTypeIdOf_3603_);
lean_ctor_set(v_reuseFailAlloc_3667_, 7, v_exprToNatStructId_3604_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0___boxed(lean_object* v___y_3679_, lean_object* v_snd_3680_, lean_object* v_fst_3681_, lean_object* v_s_3682_){
_start:
{
lean_object* v_res_3683_; 
v_res_3683_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0(v___y_3679_, v_snd_3680_, v_fst_3681_, v_s_3682_);
lean_dec(v___y_3679_);
return v_res_3683_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1(void){
_start:
{
lean_object* v___x_3685_; lean_object* v___x_3686_; 
v___x_3685_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__0));
v___x_3686_ = l_Lean_stringToMessageData(v___x_3685_);
return v___x_3686_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4(void){
_start:
{
lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; 
v___x_3692_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3));
v___x_3693_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3694_ = l_Lean_Name_append(v___x_3693_, v___x_3692_);
return v___x_3694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(lean_object* v_c_3695_, lean_object* v_a_3696_, lean_object* v_a_3697_, lean_object* v_a_3698_, lean_object* v_a_3699_, lean_object* v_a_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_){
_start:
{
lean_object* v___y_3712_; lean_object* v___y_3713_; lean_object* v___y_3714_; lean_object* v___y_3715_; lean_object* v___y_3716_; lean_object* v___y_3717_; lean_object* v___y_3718_; lean_object* v___y_3719_; lean_object* v___y_3720_; lean_object* v___y_3721_; lean_object* v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v___y_3725_; lean_object* v___y_3726_; lean_object* v___y_3727_; lean_object* v___y_3735_; lean_object* v___y_3736_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v_toCold_3763_; lean_object* v_options_3764_; lean_object* v_inheritedTraceOptions_3765_; uint8_t v_hasTrace_3766_; lean_object* v___y_3768_; lean_object* v___y_3769_; lean_object* v___y_3770_; lean_object* v___y_3771_; lean_object* v___y_3772_; lean_object* v___y_3773_; lean_object* v___y_3774_; lean_object* v___y_3775_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v_options_3783_; lean_object* v_inheritedTraceOptions_3784_; lean_object* v___y_3785_; lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; 
v_toCold_3763_ = lean_ctor_get(v_a_3705_, 0);
v_options_3764_ = lean_ctor_get(v_toCold_3763_, 2);
v_inheritedTraceOptions_3765_ = lean_ctor_get(v_toCold_3763_, 11);
v_hasTrace_3766_ = lean_ctor_get_uint8(v_options_3764_, sizeof(void*)*1);
if (v_hasTrace_3766_ == 0)
{
v___y_3796_ = v_a_3696_;
v___y_3797_ = v_a_3697_;
v___y_3798_ = v_a_3698_;
v___y_3799_ = v_a_3699_;
v___y_3800_ = v_a_3700_;
v___y_3801_ = v_a_3701_;
v___y_3802_ = v_a_3702_;
v___y_3803_ = v_a_3703_;
v___y_3804_ = v_a_3704_;
v___y_3805_ = v_a_3705_;
v___y_3806_ = v_a_3706_;
goto v___jp_3795_;
}
else
{
lean_object* v_cls_3871_; lean_object* v___x_3872_; uint8_t v___x_3873_; 
v_cls_3871_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__6));
v___x_3872_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__7);
v___x_3873_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3765_, v_options_3764_, v___x_3872_);
if (v___x_3873_ == 0)
{
v___y_3796_ = v_a_3696_;
v___y_3797_ = v_a_3697_;
v___y_3798_ = v_a_3698_;
v___y_3799_ = v_a_3699_;
v___y_3800_ = v_a_3700_;
v___y_3801_ = v_a_3701_;
v___y_3802_ = v_a_3702_;
v___y_3803_ = v_a_3703_;
v___y_3804_ = v_a_3704_;
v___y_3805_ = v_a_3705_;
v___y_3806_ = v_a_3706_;
goto v___jp_3795_;
}
else
{
lean_object* v___y_3874_; uint8_t v___y_3875_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_c_3695_, v_a_3696_, v_a_3697_, v_a_3698_, v_a_3699_, v_a_3700_, v_a_3701_, v_a_3702_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_);
v___y_3874_ = _res.v0;
v___y_3875_ = _res.v1;
}
if (v___y_3875_ == 0)
{
lean_object* v___x_3876_; lean_object* v___y_3877_; uint8_t v___y_3878_; 
v___x_3876_ = l_Lean_MessageData_ofExpr(v___y_3874_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_3871_, v___x_3876_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_);
v___y_3877_ = _res.v0;
v___y_3878_ = _res.v1;
}
if (v___y_3878_ == 0)
{
lean_dec(v___y_3877_);
v___y_3796_ = v_a_3696_;
v___y_3797_ = v_a_3697_;
v___y_3798_ = v_a_3698_;
v___y_3799_ = v_a_3699_;
v___y_3800_ = v_a_3700_;
v___y_3801_ = v_a_3701_;
v___y_3802_ = v_a_3702_;
v___y_3803_ = v_a_3703_;
v___y_3804_ = v_a_3704_;
v___y_3805_ = v_a_3705_;
v___y_3806_ = v_a_3706_;
goto v___jp_3795_;
}
else
{
lean_dec_ref(v_c_3695_);
struct lean_results_1 _res = {v___y_3877_, v___y_3878_};
return _res;
}
}
else
{
uint8_t v_tag_3879_; 
lean_dec_ref(v_c_3695_);
v_tag_3879_ = 1;
struct lean_results_1 _res = {v___y_3874_, v_tag_3879_};
return _res;
}
}
}
v___jp_3708_:
{
lean_object* v___x_3709_; uint8_t v_tag_3710_; 
v___x_3709_ = lean_box(0);
v_tag_3710_ = 0;
struct lean_results_1 _res = {v___x_3709_, v_tag_3710_};
return _res;
}
v___jp_3711_:
{
lean_object* v___f_3728_; lean_object* v___x_3729_; lean_object* v___y_3730_; uint8_t v___y_3731_; 
lean_inc(v___y_3717_);
v___f_3728_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3728_, 0, v___y_3717_);
lean_closure_set(v___f_3728_, 1, v___y_3713_);
lean_closure_set(v___f_3728_, 2, v___y_3712_);
v___x_3729_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3729_, v___f_3728_, v___y_3718_);
v___y_3730_ = _res.v0;
v___y_3731_ = _res.v1;
}
if (v___y_3731_ == 0)
{
lean_dec(v___y_3730_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_updateOccs(v___y_3714_, v___y_3716_, v___y_3715_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_);
}
else
{
lean_dec(v___y_3716_);
lean_dec_ref(v___y_3715_);
lean_dec(v___y_3714_);
struct lean_results_1 _res = {v___y_3730_, v___y_3731_};
return _res;
}
}
v___jp_3734_:
{
lean_object* v___y_3751_; uint8_t v___y_3752_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_);
v___y_3751_ = _res.v0;
v___y_3752_ = _res.v1;
}
if (v___y_3752_ == 0)
{
uint8_t v_caseSplits_3753_; 
v_caseSplits_3753_ = lean_ctor_get_uint8(v___y_3751_, sizeof(void*)*42);
lean_dec(v___y_3751_);
if (v_caseSplits_3753_ == 0)
{
lean_object* v___y_3754_; uint8_t v___y_3755_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_isImpliedEq(v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_);
v___y_3754_ = _res.v0;
v___y_3755_ = _res.v1;
}
if (v___y_3755_ == 0)
{
uint8_t v___x_3756_; 
v___x_3756_ = lean_unbox(v___y_3754_);
lean_dec(v___y_3754_);
if (v___x_3756_ == 0)
{
v___y_3712_ = v___y_3736_;
v___y_3713_ = v___y_3735_;
v___y_3714_ = v___y_3737_;
v___y_3715_ = v___y_3739_;
v___y_3716_ = v___y_3738_;
v___y_3717_ = v___y_3740_;
v___y_3718_ = v___y_3741_;
v___y_3719_ = v___y_3742_;
v___y_3720_ = v___y_3743_;
v___y_3721_ = v___y_3744_;
v___y_3722_ = v___y_3745_;
v___y_3723_ = v___y_3746_;
v___y_3724_ = v___y_3747_;
v___y_3725_ = v___y_3748_;
v___y_3726_ = v___y_3749_;
v___y_3727_ = v___y_3750_;
goto v___jp_3711_;
}
else
{
lean_object* v___y_3757_; uint8_t v___y_3758_; lean_object* v___y_3759_; uint8_t v___y_3760_; 
lean_inc_ref(v___y_3739_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_ensureLeadCoeffPos___redArg(v___y_3739_);
v___y_3757_ = _res.v0;
v___y_3758_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_propagateImpEq(v___y_3757_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_);
v___y_3759_ = _res.v0;
v___y_3760_ = _res.v1;
}
if (v___y_3760_ == 0)
{
lean_dec(v___y_3759_);
v___y_3712_ = v___y_3736_;
v___y_3713_ = v___y_3735_;
v___y_3714_ = v___y_3737_;
v___y_3715_ = v___y_3739_;
v___y_3716_ = v___y_3738_;
v___y_3717_ = v___y_3740_;
v___y_3718_ = v___y_3741_;
v___y_3719_ = v___y_3742_;
v___y_3720_ = v___y_3743_;
v___y_3721_ = v___y_3744_;
v___y_3722_ = v___y_3745_;
v___y_3723_ = v___y_3746_;
v___y_3724_ = v___y_3747_;
v___y_3725_ = v___y_3748_;
v___y_3726_ = v___y_3749_;
v___y_3727_ = v___y_3750_;
goto v___jp_3711_;
}
else
{
lean_dec_ref(v___y_3739_);
lean_dec(v___y_3738_);
lean_dec(v___y_3737_);
lean_dec(v___y_3736_);
lean_dec_ref(v___y_3735_);
struct lean_results_1 _res = {v___y_3759_, v___y_3760_};
return _res;
}
}
}
else
{
uint8_t v_tag_3761_; 
lean_dec_ref(v___y_3739_);
lean_dec(v___y_3738_);
lean_dec(v___y_3737_);
lean_dec(v___y_3736_);
lean_dec_ref(v___y_3735_);
v_tag_3761_ = 1;
struct lean_results_1 _res = {v___y_3754_, v_tag_3761_};
return _res;
}
}
else
{
v___y_3712_ = v___y_3736_;
v___y_3713_ = v___y_3735_;
v___y_3714_ = v___y_3737_;
v___y_3715_ = v___y_3739_;
v___y_3716_ = v___y_3738_;
v___y_3717_ = v___y_3740_;
v___y_3718_ = v___y_3741_;
v___y_3719_ = v___y_3742_;
v___y_3720_ = v___y_3743_;
v___y_3721_ = v___y_3744_;
v___y_3722_ = v___y_3745_;
v___y_3723_ = v___y_3746_;
v___y_3724_ = v___y_3747_;
v___y_3725_ = v___y_3748_;
v___y_3726_ = v___y_3749_;
v___y_3727_ = v___y_3750_;
goto v___jp_3711_;
}
}
else
{
uint8_t v_tag_3762_; 
lean_dec_ref(v___y_3739_);
lean_dec(v___y_3738_);
lean_dec(v___y_3737_);
lean_dec(v___y_3736_);
lean_dec_ref(v___y_3735_);
v_tag_3762_ = 1;
struct lean_results_1 _res = {v___y_3751_, v_tag_3762_};
return _res;
}
}
v___jp_3767_:
{
lean_object* v___x_3786_; lean_object* v___x_3787_; uint8_t v___x_3788_; 
v___x_3786_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__4));
v___x_3787_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert___closed__5);
v___x_3788_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3784_, v_options_3783_, v___x_3787_);
if (v___x_3788_ == 0)
{
v___y_3735_ = v___y_3769_;
v___y_3736_ = v___y_3768_;
v___y_3737_ = v___y_3770_;
v___y_3738_ = v___y_3772_;
v___y_3739_ = v___y_3771_;
v___y_3740_ = v___y_3773_;
v___y_3741_ = v___y_3774_;
v___y_3742_ = v___y_3775_;
v___y_3743_ = v___y_3776_;
v___y_3744_ = v___y_3777_;
v___y_3745_ = v___y_3778_;
v___y_3746_ = v___y_3779_;
v___y_3747_ = v___y_3780_;
v___y_3748_ = v___y_3781_;
v___y_3749_ = v___y_3782_;
v___y_3750_ = v___y_3785_;
goto v___jp_3734_;
}
else
{
lean_object* v___y_3789_; uint8_t v___y_3790_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v___y_3771_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3785_);
v___y_3789_ = _res.v0;
v___y_3790_ = _res.v1;
}
if (v___y_3790_ == 0)
{
lean_object* v___x_3791_; lean_object* v___y_3792_; uint8_t v___y_3793_; 
v___x_3791_ = l_Lean_MessageData_ofExpr(v___y_3789_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_3786_, v___x_3791_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3785_);
v___y_3792_ = _res.v0;
v___y_3793_ = _res.v1;
}
if (v___y_3793_ == 0)
{
lean_dec(v___y_3792_);
v___y_3735_ = v___y_3769_;
v___y_3736_ = v___y_3768_;
v___y_3737_ = v___y_3770_;
v___y_3738_ = v___y_3772_;
v___y_3739_ = v___y_3771_;
v___y_3740_ = v___y_3773_;
v___y_3741_ = v___y_3774_;
v___y_3742_ = v___y_3775_;
v___y_3743_ = v___y_3776_;
v___y_3744_ = v___y_3777_;
v___y_3745_ = v___y_3778_;
v___y_3746_ = v___y_3779_;
v___y_3747_ = v___y_3780_;
v___y_3748_ = v___y_3781_;
v___y_3749_ = v___y_3782_;
v___y_3750_ = v___y_3785_;
goto v___jp_3734_;
}
else
{
lean_dec(v___y_3772_);
lean_dec_ref(v___y_3771_);
lean_dec(v___y_3770_);
lean_dec_ref(v___y_3769_);
lean_dec(v___y_3768_);
struct lean_results_1 _res = {v___y_3792_, v___y_3793_};
return _res;
}
}
else
{
uint8_t v_tag_3794_; 
lean_dec(v___y_3772_);
lean_dec_ref(v___y_3771_);
lean_dec(v___y_3770_);
lean_dec_ref(v___y_3769_);
lean_dec(v___y_3768_);
v_tag_3794_ = 1;
struct lean_results_1 _res = {v___y_3789_, v_tag_3794_};
return _res;
}
}
}
v___jp_3795_:
{
lean_object* v___y_3807_; uint8_t v___y_3808_; 
lean_inc_ref(v___y_3805_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_applySubsts(v_c_3695_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3807_ = _res.v0;
v___y_3808_ = _res.v1;
}
if (v___y_3808_ == 0)
{
lean_object* v_p_3809_; lean_object* v___x_3810_; uint8_t v___x_3811_; 
v_p_3809_ = lean_ctor_get(v___y_3807_, 0);
v___x_3810_ = lean_box(0);
v___x_3811_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_p_3809_, v___x_3810_);
if (v___x_3811_ == 0)
{
lean_object* v___y_3812_; uint8_t v___y_3813_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_norm(v___y_3807_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3812_ = _res.v0;
v___y_3813_ = _res.v1;
}
if (v___y_3813_ == 0)
{
lean_object* v_snd_3814_; lean_object* v_toCold_3815_; lean_object* v_options_3816_; uint8_t v_hasTrace_3817_; 
v_snd_3814_ = lean_ctor_get(v___y_3812_, 1);
lean_inc(v_snd_3814_);
v_toCold_3815_ = lean_ctor_get(v___y_3805_, 0);
v_options_3816_ = lean_ctor_get(v_toCold_3815_, 2);
v_hasTrace_3817_ = lean_ctor_get_uint8(v_options_3816_, sizeof(void*)*1);
if (v_hasTrace_3817_ == 0)
{
lean_object* v_fst_3818_; lean_object* v_fst_3819_; lean_object* v_snd_3820_; 
v_fst_3818_ = lean_ctor_get(v___y_3812_, 0);
lean_inc(v_fst_3818_);
lean_dec(v___y_3812_);
v_fst_3819_ = lean_ctor_get(v_snd_3814_, 0);
lean_inc_n(v_fst_3819_, 2);
v_snd_3820_ = lean_ctor_get(v_snd_3814_, 1);
lean_inc_n(v_snd_3820_, 2);
lean_dec(v_snd_3814_);
v___y_3735_ = v_snd_3820_;
v___y_3736_ = v_fst_3819_;
v___y_3737_ = v_fst_3818_;
v___y_3738_ = v_fst_3819_;
v___y_3739_ = v_snd_3820_;
v___y_3740_ = v___y_3796_;
v___y_3741_ = v___y_3797_;
v___y_3742_ = v___y_3798_;
v___y_3743_ = v___y_3799_;
v___y_3744_ = v___y_3800_;
v___y_3745_ = v___y_3801_;
v___y_3746_ = v___y_3802_;
v___y_3747_ = v___y_3803_;
v___y_3748_ = v___y_3804_;
v___y_3749_ = v___y_3805_;
v___y_3750_ = v___y_3806_;
goto v___jp_3734_;
}
else
{
lean_object* v_fst_3821_; lean_object* v___x_3823_; uint8_t v_isShared_3824_; uint8_t v_isSharedCheck_3854_; 
v_fst_3821_ = lean_ctor_get(v___y_3812_, 0);
v_isSharedCheck_3854_ = !lean_is_exclusive(v___y_3812_);
if (v_isSharedCheck_3854_ == 0)
{
lean_object* v_unused_3855_; 
v_unused_3855_ = lean_ctor_get(v___y_3812_, 1);
lean_dec(v_unused_3855_);
v___x_3823_ = v___y_3812_;
v_isShared_3824_ = v_isSharedCheck_3854_;
goto v_resetjp_3822_;
}
else
{
lean_inc(v_fst_3821_);
lean_dec(v___y_3812_);
v___x_3823_ = lean_box(0);
v_isShared_3824_ = v_isSharedCheck_3854_;
goto v_resetjp_3822_;
}
v_resetjp_3822_:
{
lean_object* v_fst_3825_; lean_object* v_snd_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3853_; 
v_fst_3825_ = lean_ctor_get(v_snd_3814_, 0);
v_snd_3826_ = lean_ctor_get(v_snd_3814_, 1);
v_isSharedCheck_3853_ = !lean_is_exclusive(v_snd_3814_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3828_ = v_snd_3814_;
v_isShared_3829_ = v_isSharedCheck_3853_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_snd_3826_);
lean_inc(v_fst_3825_);
lean_dec(v_snd_3814_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3853_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v_inheritedTraceOptions_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; uint8_t v___x_3833_; 
v_inheritedTraceOptions_3830_ = lean_ctor_get(v_toCold_3815_, 11);
v___x_3831_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__4));
v___x_3832_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__7);
v___x_3833_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3830_, v_options_3816_, v___x_3832_);
if (v___x_3833_ == 0)
{
lean_del_object(v___x_3828_);
lean_del_object(v___x_3823_);
lean_inc(v_snd_3826_);
lean_inc(v_fst_3825_);
v___y_3768_ = v_fst_3825_;
v___y_3769_ = v_snd_3826_;
v___y_3770_ = v_fst_3821_;
v___y_3771_ = v_snd_3826_;
v___y_3772_ = v_fst_3825_;
v___y_3773_ = v___y_3796_;
v___y_3774_ = v___y_3797_;
v___y_3775_ = v___y_3798_;
v___y_3776_ = v___y_3799_;
v___y_3777_ = v___y_3800_;
v___y_3778_ = v___y_3801_;
v___y_3779_ = v___y_3802_;
v___y_3780_ = v___y_3803_;
v___y_3781_ = v___y_3804_;
v___y_3782_ = v___y_3805_;
v_options_3783_ = v_options_3816_;
v_inheritedTraceOptions_3784_ = v_inheritedTraceOptions_3830_;
v___y_3785_ = v___y_3806_;
goto v___jp_3767_;
}
else
{
lean_object* v___y_3834_; uint8_t v___y_3835_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_fst_3825_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3834_ = _res.v0;
v___y_3835_ = _res.v1;
}
if (v___y_3835_ == 0)
{
lean_object* v___y_3836_; uint8_t v___y_3837_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v_snd_3826_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3836_ = _res.v0;
v___y_3837_ = _res.v1;
}
if (v___y_3837_ == 0)
{
lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3841_; 
v___x_3838_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__1);
v___x_3839_ = l_Lean_MessageData_ofExpr(v___y_3834_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set_tag(v___x_3828_, 8);
lean_ctor_set(v___x_3828_, 1, v___x_3839_);
lean_ctor_set(v___x_3828_, 0, v___x_3838_);
v___x_3841_ = v___x_3828_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3850_; 
v_reuseFailAlloc_3850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3850_, 0, v___x_3838_);
lean_ctor_set(v_reuseFailAlloc_3850_, 1, v___x_3839_);
v___x_3841_ = v_reuseFailAlloc_3850_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
lean_object* v___x_3842_; lean_object* v___x_3844_; 
v___x_3842_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
if (v_isShared_3824_ == 0)
{
lean_ctor_set_tag(v___x_3823_, 8);
lean_ctor_set(v___x_3823_, 1, v___x_3842_);
lean_ctor_set(v___x_3823_, 0, v___x_3841_);
v___x_3844_ = v___x_3823_;
goto v_reusejp_3843_;
}
else
{
lean_object* v_reuseFailAlloc_3849_; 
v_reuseFailAlloc_3849_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3849_, 0, v___x_3841_);
lean_ctor_set(v_reuseFailAlloc_3849_, 1, v___x_3842_);
v___x_3844_ = v_reuseFailAlloc_3849_;
goto v_reusejp_3843_;
}
v_reusejp_3843_:
{
lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___y_3847_; uint8_t v___y_3848_; 
v___x_3845_ = l_Lean_MessageData_ofExpr(v___y_3836_);
v___x_3846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3846_, 0, v___x_3844_);
lean_ctor_set(v___x_3846_, 1, v___x_3845_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_3831_, v___x_3846_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3847_ = _res.v0;
v___y_3848_ = _res.v1;
}
if (v___y_3848_ == 0)
{
lean_dec(v___y_3847_);
lean_inc(v_snd_3826_);
lean_inc(v_fst_3825_);
v___y_3768_ = v_fst_3825_;
v___y_3769_ = v_snd_3826_;
v___y_3770_ = v_fst_3821_;
v___y_3771_ = v_snd_3826_;
v___y_3772_ = v_fst_3825_;
v___y_3773_ = v___y_3796_;
v___y_3774_ = v___y_3797_;
v___y_3775_ = v___y_3798_;
v___y_3776_ = v___y_3799_;
v___y_3777_ = v___y_3800_;
v___y_3778_ = v___y_3801_;
v___y_3779_ = v___y_3802_;
v___y_3780_ = v___y_3803_;
v___y_3781_ = v___y_3804_;
v___y_3782_ = v___y_3805_;
v_options_3783_ = v_options_3816_;
v_inheritedTraceOptions_3784_ = v_inheritedTraceOptions_3830_;
v___y_3785_ = v___y_3806_;
goto v___jp_3767_;
}
else
{
lean_dec(v_snd_3826_);
lean_dec(v_fst_3825_);
lean_dec(v_fst_3821_);
struct lean_results_1 _res = {v___y_3847_, v___y_3848_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3851_; 
lean_dec(v___y_3834_);
lean_del_object(v___x_3828_);
lean_dec(v_snd_3826_);
lean_dec(v_fst_3825_);
lean_del_object(v___x_3823_);
lean_dec(v_fst_3821_);
v_tag_3851_ = 1;
struct lean_results_1 _res = {v___y_3836_, v_tag_3851_};
return _res;
}
}
else
{
uint8_t v_tag_3852_; 
lean_del_object(v___x_3828_);
lean_dec(v_snd_3826_);
lean_dec(v_fst_3825_);
lean_del_object(v___x_3823_);
lean_dec(v_fst_3821_);
v_tag_3852_ = 1;
struct lean_results_1 _res = {v___y_3834_, v_tag_3852_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3856_; 
v_tag_3856_ = 1;
struct lean_results_1 _res = {v___y_3812_, v_tag_3856_};
return _res;
}
}
else
{
lean_object* v_toCold_3857_; lean_object* v_options_3858_; uint8_t v_hasTrace_3859_; 
v_toCold_3857_ = lean_ctor_get(v___y_3805_, 0);
v_options_3858_ = lean_ctor_get(v_toCold_3857_, 2);
v_hasTrace_3859_ = lean_ctor_get_uint8(v_options_3858_, sizeof(void*)*1);
if (v_hasTrace_3859_ == 0)
{
lean_dec(v___y_3807_);
goto v___jp_3708_;
}
else
{
lean_object* v_inheritedTraceOptions_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; uint8_t v___x_3863_; 
v_inheritedTraceOptions_3860_ = lean_ctor_get(v_toCold_3857_, 11);
v___x_3861_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__3));
v___x_3862_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___closed__4);
v___x_3863_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3860_, v_options_3858_, v___x_3862_);
if (v___x_3863_ == 0)
{
lean_dec(v___y_3807_);
goto v___jp_3708_;
}
else
{
lean_object* v___y_3864_; uint8_t v___y_3865_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__1(v___y_3807_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3864_ = _res.v0;
v___y_3865_ = _res.v1;
}
lean_dec(v___y_3807_);
if (v___y_3865_ == 0)
{
lean_object* v___x_3866_; lean_object* v___y_3867_; uint8_t v___y_3868_; 
v___x_3866_ = l_Lean_MessageData_ofExpr(v___y_3864_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v___x_3861_, v___x_3866_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3867_ = _res.v0;
v___y_3868_ = _res.v1;
}
if (v___y_3868_ == 0)
{
lean_dec(v___y_3867_);
goto v___jp_3708_;
}
else
{
struct lean_results_1 _res = {v___y_3867_, v___y_3868_};
return _res;
}
}
else
{
uint8_t v_tag_3869_; 
v_tag_3869_ = 1;
struct lean_results_1 _res = {v___y_3864_, v_tag_3869_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3870_; 
v_tag_3870_ = 1;
struct lean_results_1 _res = {v___y_3807_, v_tag_3870_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert___boxed(lean_object* v_c_3880_, lean_object* v_a_3881_, lean_object* v_a_3882_, lean_object* v_a_3883_, lean_object* v_a_3884_, lean_object* v_a_3885_, lean_object* v_a_3886_, lean_object* v_a_3887_, lean_object* v_a_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_){
_start:
{
lean_object* v_res_3893_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v_c_3880_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_, v_a_3885_, v_a_3886_, v_a_3887_, v_a_3888_, v_a_3889_, v_a_3890_, v_a_3891_);
v_res_3893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3893_, 0, _res.v0);
}
lean_dec(v_a_3891_);
lean_dec_ref(v_a_3890_);
lean_dec(v_a_3889_);
lean_dec_ref(v_a_3888_);
lean_dec(v_a_3887_);
lean_dec_ref(v_a_3886_);
lean_dec(v_a_3885_);
lean_dec_ref(v_a_3884_);
lean_dec(v_a_3883_);
lean_dec(v_a_3882_);
lean_dec(v_a_3881_);
return v_res_3893_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2(void){
_start:
{
lean_object* v_cls_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; 
v_cls_3898_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1));
v___x_3899_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__6));
v___x_3900_ = l_Lean_Name_append(v___x_3899_, v_cls_3898_);
return v___x_3900_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(lean_object* v_a_3901_, lean_object* v_b_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_){
_start:
{
lean_object* v_toCold_3911_; lean_object* v_options_3912_; uint8_t v_hasTrace_3913_; 
v_toCold_3911_ = lean_ctor_get(v_a_3905_, 0);
v_options_3912_ = lean_ctor_get(v_toCold_3911_, 2);
v_hasTrace_3913_ = lean_ctor_get_uint8(v_options_3912_, sizeof(void*)*1);
if (v_hasTrace_3913_ == 0)
{
lean_dec_ref(v_b_3902_);
lean_dec_ref(v_a_3901_);
goto v___jp_3908_;
}
else
{
lean_object* v_inheritedTraceOptions_3914_; lean_object* v_cls_3915_; lean_object* v___x_3916_; uint8_t v___x_3917_; 
v_inheritedTraceOptions_3914_ = lean_ctor_get(v_toCold_3911_, 11);
v_cls_3915_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__1));
v___x_3916_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___closed__2);
v___x_3917_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3914_, v_options_3912_, v___x_3916_);
if (v___x_3917_ == 0)
{
lean_dec_ref(v_b_3902_);
lean_dec_ref(v_a_3901_);
goto v___jp_3908_;
}
else
{
lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; 
v___x_3918_ = l_Lean_MessageData_ofExpr(v_a_3901_);
v___x_3919_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar___closed__9);
v___x_3920_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3920_, 0, v___x_3918_);
lean_ctor_set(v___x_3920_, 1, v___x_3919_);
v___x_3921_ = l_Lean_MessageData_ofExpr(v_b_3902_);
v___x_3922_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3922_, 0, v___x_3920_);
lean_ctor_set(v___x_3922_, 1, v___x_3921_);
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Grind_Linarith_Poly_substVar_spec__2___redArg(v_cls_3915_, v___x_3922_, v_a_3903_, v_a_3904_, v_a_3905_, v_a_3906_);
}
}
v___jp_3908_:
{
lean_object* v___x_3909_; uint8_t v_tag_3910_; 
v___x_3909_ = lean_box(0);
v_tag_3910_ = 0;
struct lean_results_1 _res = {v___x_3909_, v_tag_3910_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg___boxed(lean_object* v_a_3925_, lean_object* v_b_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_){
_start:
{
lean_object* v_res_3932_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_3925_, v_b_3926_, v_a_3927_, v_a_3928_, v_a_3929_, v_a_3930_);
v_res_3932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3932_, 0, _res.v0);
}
lean_dec(v_a_3930_);
lean_dec_ref(v_a_3929_);
lean_dec(v_a_3928_);
lean_dec_ref(v_a_3927_);
return v_res_3932_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(lean_object* v_a_3933_, lean_object* v_b_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_, lean_object* v_a_3945_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_3933_, v_b_3934_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___boxed(lean_object* v_a_3949_, lean_object* v_b_3950_, lean_object* v_a_3951_, lean_object* v_a_3952_, lean_object* v_a_3953_, lean_object* v_a_3954_, lean_object* v_a_3955_, lean_object* v_a_3956_, lean_object* v_a_3957_, lean_object* v_a_3958_, lean_object* v_a_3959_, lean_object* v_a_3960_, lean_object* v_a_3961_, lean_object* v_a_3962_){
_start:
{
lean_object* v_res_3963_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq(v_a_3949_, v_b_3950_, v_a_3951_, v_a_3952_, v_a_3953_, v_a_3954_, v_a_3955_, v_a_3956_, v_a_3957_, v_a_3958_, v_a_3959_, v_a_3960_, v_a_3961_);
v_res_3963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3963_, 0, _res.v0);
}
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(lean_object* v_a_3964_, lean_object* v_b_3965_, lean_object* v_a_3966_, lean_object* v_a_3967_, lean_object* v_a_3968_, lean_object* v_a_3969_, lean_object* v_a_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_, lean_object* v_a_3975_, lean_object* v_a_3976_){
_start:
{
uint8_t v___x_3978_; lean_object* v___y_3979_; uint8_t v___y_3980_; 
v___x_3978_ = 0;
lean_inc_ref(v_a_3964_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_3964_, v___x_3978_, v_a_3966_, v_a_3967_, v_a_3968_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_, v_a_3976_);
v___y_3979_ = _res.v0;
v___y_3980_ = _res.v1;
}
if (v___y_3980_ == 0)
{
if (lean_obj_tag(v___y_3979_) == 1)
{
lean_object* v_val_3981_; lean_object* v___y_3982_; uint8_t v___y_3983_; 
v_val_3981_ = lean_ctor_get(v___y_3979_, 0);
lean_inc(v_val_3981_);
lean_dec_ref_known(v___y_3979_, 1);
lean_inc_ref(v_b_3965_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_3965_, v___x_3978_, v_a_3966_, v_a_3967_, v_a_3968_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_, v_a_3976_);
v___y_3982_ = _res.v0;
v___y_3983_ = _res.v1;
}
if (v___y_3983_ == 0)
{
if (lean_obj_tag(v___y_3982_) == 1)
{
lean_object* v_val_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; uint8_t v___x_3988_; 
v_val_3984_ = lean_ctor_get(v___y_3982_, 0);
lean_inc_n(v_val_3984_, 2);
lean_dec_ref_known(v___y_3982_, 1);
lean_inc(v_val_3981_);
v___x_3985_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3985_, 0, v_val_3981_);
lean_ctor_set(v___x_3985_, 1, v_val_3984_);
v___x_3986_ = l_Lean_Grind_Linarith_Expr_norm(v___x_3985_);
v___x_3987_ = lean_box(0);
v___x_3988_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_3986_, v___x_3987_);
if (v___x_3988_ == 0)
{
lean_object* v___x_3989_; lean_object* v___x_3990_; 
v___x_3989_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3989_, 0, v_a_3964_);
lean_ctor_set(v___x_3989_, 1, v_b_3965_);
lean_ctor_set(v___x_3989_, 2, v_val_3981_);
lean_ctor_set(v___x_3989_, 3, v_val_3984_);
v___x_3990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3986_);
lean_ctor_set(v___x_3990_, 1, v___x_3989_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v___x_3990_, v_a_3966_, v_a_3967_, v_a_3968_, v_a_3969_, v_a_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_, v_a_3976_);
}
else
{
lean_object* v___x_3993_; uint8_t v_tag_3994_; 
lean_dec(v___x_3986_);
lean_dec(v_val_3984_);
lean_dec(v_val_3981_);
lean_dec_ref(v_b_3965_);
lean_dec_ref(v_a_3964_);
v___x_3993_ = lean_box(0);
v_tag_3994_ = 0;
struct lean_results_1 _res = {v___x_3993_, v_tag_3994_};
return _res;
}
}
else
{
lean_object* v___x_3995_; uint8_t v_tag_3996_; 
lean_dec(v___y_3982_);
lean_dec(v_val_3981_);
lean_dec_ref(v_b_3965_);
lean_dec_ref(v_a_3964_);
v___x_3995_ = lean_box(0);
v_tag_3996_ = 0;
struct lean_results_1 _res = {v___x_3995_, v_tag_3996_};
return _res;
}
}
else
{
uint8_t v_tag_3997_; 
lean_dec(v_val_3981_);
lean_dec_ref(v_b_3965_);
lean_dec_ref(v_a_3964_);
v_tag_3997_ = 1;
struct lean_results_1 _res = {v___y_3982_, v_tag_3997_};
return _res;
}
}
else
{
lean_object* v___x_3998_; uint8_t v_tag_3999_; 
lean_dec(v___y_3979_);
lean_dec_ref(v_b_3965_);
lean_dec_ref(v_a_3964_);
v___x_3998_ = lean_box(0);
v_tag_3999_ = 0;
struct lean_results_1 _res = {v___x_3998_, v_tag_3999_};
return _res;
}
}
else
{
uint8_t v_tag_4000_; 
lean_dec_ref(v_b_3965_);
lean_dec_ref(v_a_3964_);
v_tag_4000_ = 1;
struct lean_results_1 _res = {v___y_3979_, v_tag_4000_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq___boxed(lean_object* v_a_4001_, lean_object* v_b_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_, lean_object* v_a_4014_){
_start:
{
lean_object* v_res_4015_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(v_a_4001_, v_b_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_);
v_res_4015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4015_, 0, _res.v0);
}
lean_dec(v_a_4013_);
lean_dec_ref(v_a_4012_);
lean_dec(v_a_4011_);
lean_dec_ref(v_a_4010_);
lean_dec(v_a_4009_);
lean_dec_ref(v_a_4008_);
lean_dec(v_a_4007_);
lean_dec_ref(v_a_4006_);
lean_dec(v_a_4005_);
lean_dec(v_a_4004_);
lean_dec(v_a_4003_);
return v_res_4015_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(lean_object* v_a_4016_, lean_object* v_b_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_){
_start:
{
lean_object* v___y_4030_; uint8_t v___y_4031_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4030_ = _res.v0;
v___y_4031_ = _res.v1;
}
if (v___y_4031_ == 0)
{
lean_object* v___y_4032_; uint8_t v___y_4033_; 
lean_inc_ref(v_a_4016_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_4016_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4032_ = _res.v0;
v___y_4033_ = _res.v1;
}
if (v___y_4033_ == 0)
{
lean_object* v_fst_4034_; lean_object* v___y_4035_; uint8_t v___y_4036_; 
v_fst_4034_ = lean_ctor_get(v___y_4032_, 0);
lean_inc(v_fst_4034_);
lean_dec(v___y_4032_);
lean_inc_ref(v_b_4017_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4035_ = _res.v0;
v___y_4036_ = _res.v1;
}
if (v___y_4036_ == 0)
{
lean_object* v_fst_4037_; lean_object* v___x_4039_; uint8_t v_isShared_4040_; uint8_t v_isSharedCheck_4074_; 
v_fst_4037_ = lean_ctor_get(v___y_4035_, 0);
v_isSharedCheck_4074_ = !lean_is_exclusive(v___y_4035_);
if (v_isSharedCheck_4074_ == 0)
{
lean_object* v_unused_4075_; 
v_unused_4075_ = lean_ctor_get(v___y_4035_, 1);
lean_dec(v_unused_4075_);
v___x_4039_ = v___y_4035_;
v_isShared_4040_ = v_isSharedCheck_4074_;
goto v_resetjp_4038_;
}
else
{
lean_inc(v_fst_4037_);
lean_dec(v___y_4035_);
v___x_4039_ = lean_box(0);
v_isShared_4040_ = v_isSharedCheck_4074_;
goto v_resetjp_4038_;
}
v_resetjp_4038_:
{
lean_object* v_id_4041_; lean_object* v_structId_4042_; uint8_t v___x_4043_; lean_object* v___y_4044_; uint8_t v___y_4045_; 
v_id_4041_ = lean_ctor_get(v___y_4030_, 0);
lean_inc(v_id_4041_);
v_structId_4042_ = lean_ctor_get(v___y_4030_, 1);
lean_inc(v_structId_4042_);
lean_dec(v___y_4030_);
v___x_4043_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4034_, v___x_4043_, v_structId_4042_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4044_ = _res.v0;
v___y_4045_ = _res.v1;
}
if (v___y_4045_ == 0)
{
if (lean_obj_tag(v___y_4044_) == 1)
{
lean_object* v_val_4046_; lean_object* v___y_4047_; uint8_t v___y_4048_; 
v_val_4046_ = lean_ctor_get(v___y_4044_, 0);
lean_inc(v_val_4046_);
lean_dec_ref_known(v___y_4044_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4037_, v___x_4043_, v_structId_4042_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4047_ = _res.v0;
v___y_4048_ = _res.v1;
}
if (v___y_4048_ == 0)
{
if (lean_obj_tag(v___y_4047_) == 1)
{
lean_object* v_val_4049_; lean_object* v___x_4051_; 
v_val_4049_ = lean_ctor_get(v___y_4047_, 0);
lean_inc_n(v_val_4049_, 2);
lean_dec_ref_known(v___y_4047_, 1);
lean_inc(v_val_4046_);
if (v_isShared_4040_ == 0)
{
lean_ctor_set_tag(v___x_4039_, 3);
lean_ctor_set(v___x_4039_, 1, v_val_4049_);
lean_ctor_set(v___x_4039_, 0, v_val_4046_);
v___x_4051_ = v___x_4039_;
goto v_reusejp_4050_;
}
else
{
lean_object* v_reuseFailAlloc_4067_; 
v_reuseFailAlloc_4067_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4067_, 0, v_val_4046_);
lean_ctor_set(v_reuseFailAlloc_4067_, 1, v_val_4049_);
v___x_4051_ = v_reuseFailAlloc_4067_;
goto v_reusejp_4050_;
}
v_reusejp_4050_:
{
lean_object* v___x_4052_; lean_object* v___x_4053_; uint8_t v___x_4054_; 
v___x_4052_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4051_);
v___x_4053_ = lean_box(0);
v___x_4054_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4052_, v___x_4053_);
if (v___x_4054_ == 0)
{
lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___y_4057_; uint8_t v___y_4058_; 
lean_inc(v_val_4049_);
lean_inc(v_val_4046_);
lean_inc(v_id_4041_);
lean_inc_ref(v_b_4017_);
lean_inc_ref(v_a_4016_);
v___x_4055_ = lean_alloc_ctor(11, 5, 0);
lean_ctor_set(v___x_4055_, 0, v_a_4016_);
lean_ctor_set(v___x_4055_, 1, v_b_4017_);
lean_ctor_set(v___x_4055_, 2, v_id_4041_);
lean_ctor_set(v___x_4055_, 3, v_val_4046_);
lean_ctor_set(v___x_4055_, 4, v_val_4049_);
lean_inc(v___x_4052_);
v___x_4056_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4056_, 0, v___x_4052_);
lean_ctor_set(v___x_4056_, 1, v___x_4055_);
lean_ctor_set_uint8(v___x_4056_, sizeof(void*)*2, v___x_4043_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_4056_, v_structId_4042_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4057_ = _res.v0;
v___y_4058_ = _res.v1;
}
if (v___y_4058_ == 0)
{
lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___y_4063_; uint8_t v___y_4064_; 
lean_dec(v___y_4057_);
v___x_4059_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27___closed__0);
v___x_4060_ = l_Lean_Grind_Linarith_Poly_mul(v___x_4052_, v___x_4059_);
v___x_4061_ = lean_alloc_ctor(11, 5, 0);
lean_ctor_set(v___x_4061_, 0, v_b_4017_);
lean_ctor_set(v___x_4061_, 1, v_a_4016_);
lean_ctor_set(v___x_4061_, 2, v_id_4041_);
lean_ctor_set(v___x_4061_, 3, v_val_4049_);
lean_ctor_set(v___x_4061_, 4, v_val_4046_);
v___x_4062_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4062_, 0, v___x_4060_);
lean_ctor_set(v___x_4062_, 1, v___x_4061_);
lean_ctor_set_uint8(v___x_4062_, sizeof(void*)*2, v___x_4043_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_4062_, v_structId_4042_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4063_ = _res.v0;
v___y_4064_ = _res.v1;
}
lean_dec(v_structId_4042_);
struct lean_results_1 _res = {v___y_4063_, v___y_4064_};
return _res;
}
else
{
lean_dec(v___x_4052_);
lean_dec(v_val_4049_);
lean_dec(v_val_4046_);
lean_dec(v_structId_4042_);
lean_dec(v_id_4041_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
struct lean_results_1 _res = {v___y_4057_, v___y_4058_};
return _res;
}
}
else
{
lean_object* v___x_4065_; uint8_t v_tag_4066_; 
lean_dec(v___x_4052_);
lean_dec(v_val_4049_);
lean_dec(v_val_4046_);
lean_dec(v_structId_4042_);
lean_dec(v_id_4041_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v___x_4065_ = lean_box(0);
v_tag_4066_ = 0;
struct lean_results_1 _res = {v___x_4065_, v_tag_4066_};
return _res;
}
}
}
else
{
lean_object* v___x_4068_; uint8_t v_tag_4069_; 
lean_dec(v___y_4047_);
lean_dec(v_val_4046_);
lean_dec(v_structId_4042_);
lean_dec(v_id_4041_);
lean_del_object(v___x_4039_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v___x_4068_ = lean_box(0);
v_tag_4069_ = 0;
struct lean_results_1 _res = {v___x_4068_, v_tag_4069_};
return _res;
}
}
else
{
uint8_t v_tag_4070_; 
lean_dec(v_val_4046_);
lean_dec(v_structId_4042_);
lean_dec(v_id_4041_);
lean_del_object(v___x_4039_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v_tag_4070_ = 1;
struct lean_results_1 _res = {v___y_4047_, v_tag_4070_};
return _res;
}
}
else
{
lean_object* v___x_4071_; uint8_t v_tag_4072_; 
lean_dec(v___y_4044_);
lean_dec(v_structId_4042_);
lean_dec(v_id_4041_);
lean_del_object(v___x_4039_);
lean_dec(v_fst_4037_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v___x_4071_ = lean_box(0);
v_tag_4072_ = 0;
struct lean_results_1 _res = {v___x_4071_, v_tag_4072_};
return _res;
}
}
else
{
uint8_t v_tag_4073_; 
lean_dec(v_structId_4042_);
lean_dec(v_id_4041_);
lean_del_object(v___x_4039_);
lean_dec(v_fst_4037_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v_tag_4073_ = 1;
struct lean_results_1 _res = {v___y_4044_, v_tag_4073_};
return _res;
}
}
}
else
{
uint8_t v_tag_4076_; 
lean_dec(v_fst_4034_);
lean_dec(v___y_4030_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v_tag_4076_ = 1;
struct lean_results_1 _res = {v___y_4035_, v_tag_4076_};
return _res;
}
}
else
{
uint8_t v_tag_4077_; 
lean_dec(v___y_4030_);
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v_tag_4077_ = 1;
struct lean_results_1 _res = {v___y_4032_, v_tag_4077_};
return _res;
}
}
else
{
uint8_t v_tag_4078_; 
lean_dec_ref(v_b_4017_);
lean_dec_ref(v_a_4016_);
v_tag_4078_ = 1;
struct lean_results_1 _res = {v___y_4030_, v_tag_4078_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27___boxed(lean_object* v_a_4079_, lean_object* v_b_4080_, lean_object* v_a_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_, lean_object* v_a_4084_, lean_object* v_a_4085_, lean_object* v_a_4086_, lean_object* v_a_4087_, lean_object* v_a_4088_, lean_object* v_a_4089_, lean_object* v_a_4090_, lean_object* v_a_4091_, lean_object* v_a_4092_){
_start:
{
lean_object* v_res_4093_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(v_a_4079_, v_b_4080_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_, v_a_4085_, v_a_4086_, v_a_4087_, v_a_4088_, v_a_4089_, v_a_4090_, v_a_4091_);
v_res_4093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4093_, 0, _res.v0);
}
lean_dec(v_a_4091_);
lean_dec_ref(v_a_4090_);
lean_dec(v_a_4089_);
lean_dec_ref(v_a_4088_);
lean_dec(v_a_4087_);
lean_dec_ref(v_a_4086_);
lean_dec(v_a_4085_);
lean_dec_ref(v_a_4084_);
lean_dec(v_a_4083_);
lean_dec(v_a_4082_);
lean_dec(v_a_4081_);
return v_res_4093_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(lean_object* v_a_4094_, lean_object* v_b_4095_, lean_object* v_a_4096_, lean_object* v_a_4097_, lean_object* v_a_4098_, lean_object* v_a_4099_, lean_object* v_a_4100_, lean_object* v_a_4101_, lean_object* v_a_4102_, lean_object* v_a_4103_, lean_object* v_a_4104_, lean_object* v_a_4105_, lean_object* v_a_4106_){
_start:
{
lean_object* v___y_4108_; uint8_t v___y_4109_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_4096_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_, v_a_4105_, v_a_4106_);
v___y_4108_ = _res.v0;
v___y_4109_ = _res.v1;
}
if (v___y_4109_ == 0)
{
lean_object* v___y_4110_; uint8_t v___y_4111_; 
lean_inc_ref(v_a_4094_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_4094_, v_a_4096_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_, v_a_4105_, v_a_4106_);
v___y_4110_ = _res.v0;
v___y_4111_ = _res.v1;
}
if (v___y_4111_ == 0)
{
lean_object* v_fst_4112_; lean_object* v___x_4114_; uint8_t v_isShared_4115_; uint8_t v_isSharedCheck_4154_; 
v_fst_4112_ = lean_ctor_get(v___y_4110_, 0);
v_isSharedCheck_4154_ = !lean_is_exclusive(v___y_4110_);
if (v_isSharedCheck_4154_ == 0)
{
lean_object* v_unused_4155_; 
v_unused_4155_ = lean_ctor_get(v___y_4110_, 1);
lean_dec(v_unused_4155_);
v___x_4114_ = v___y_4110_;
v_isShared_4115_ = v_isSharedCheck_4154_;
goto v_resetjp_4113_;
}
else
{
lean_inc(v_fst_4112_);
lean_dec(v___y_4110_);
v___x_4114_ = lean_box(0);
v_isShared_4115_ = v_isSharedCheck_4154_;
goto v_resetjp_4113_;
}
v_resetjp_4113_:
{
lean_object* v___y_4116_; uint8_t v___y_4117_; 
lean_inc_ref(v_b_4095_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_4095_, v_a_4096_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_, v_a_4105_, v_a_4106_);
v___y_4116_ = _res.v0;
v___y_4117_ = _res.v1;
}
if (v___y_4117_ == 0)
{
lean_object* v_fst_4118_; lean_object* v___x_4120_; uint8_t v_isShared_4121_; uint8_t v_isSharedCheck_4151_; 
v_fst_4118_ = lean_ctor_get(v___y_4116_, 0);
v_isSharedCheck_4151_ = !lean_is_exclusive(v___y_4116_);
if (v_isSharedCheck_4151_ == 0)
{
lean_object* v_unused_4152_; 
v_unused_4152_ = lean_ctor_get(v___y_4116_, 1);
lean_dec(v_unused_4152_);
v___x_4120_ = v___y_4116_;
v_isShared_4121_ = v_isSharedCheck_4151_;
goto v_resetjp_4119_;
}
else
{
lean_inc(v_fst_4118_);
lean_dec(v___y_4116_);
v___x_4120_ = lean_box(0);
v_isShared_4121_ = v_isSharedCheck_4151_;
goto v_resetjp_4119_;
}
v_resetjp_4119_:
{
lean_object* v_id_4122_; lean_object* v_structId_4123_; uint8_t v___x_4124_; lean_object* v___y_4125_; uint8_t v___y_4126_; 
v_id_4122_ = lean_ctor_get(v___y_4108_, 0);
lean_inc(v_id_4122_);
v_structId_4123_ = lean_ctor_get(v___y_4108_, 1);
lean_inc(v_structId_4123_);
lean_dec(v___y_4108_);
v___x_4124_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4112_, v___x_4124_, v_structId_4123_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_, v_a_4105_, v_a_4106_);
v___y_4125_ = _res.v0;
v___y_4126_ = _res.v1;
}
if (v___y_4126_ == 0)
{
if (lean_obj_tag(v___y_4125_) == 1)
{
lean_object* v_val_4127_; lean_object* v___y_4128_; uint8_t v___y_4129_; 
v_val_4127_ = lean_ctor_get(v___y_4125_, 0);
lean_inc(v_val_4127_);
lean_dec_ref_known(v___y_4125_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4118_, v___x_4124_, v_structId_4123_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_, v_a_4105_, v_a_4106_);
v___y_4128_ = _res.v0;
v___y_4129_ = _res.v1;
}
if (v___y_4129_ == 0)
{
if (lean_obj_tag(v___y_4128_) == 1)
{
lean_object* v_val_4130_; lean_object* v___x_4132_; 
v_val_4130_ = lean_ctor_get(v___y_4128_, 0);
lean_inc_n(v_val_4130_, 2);
lean_dec_ref_known(v___y_4128_, 1);
lean_inc(v_val_4127_);
if (v_isShared_4121_ == 0)
{
lean_ctor_set_tag(v___x_4120_, 3);
lean_ctor_set(v___x_4120_, 1, v_val_4130_);
lean_ctor_set(v___x_4120_, 0, v_val_4127_);
v___x_4132_ = v___x_4120_;
goto v_reusejp_4131_;
}
else
{
lean_object* v_reuseFailAlloc_4144_; 
v_reuseFailAlloc_4144_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4144_, 0, v_val_4127_);
lean_ctor_set(v_reuseFailAlloc_4144_, 1, v_val_4130_);
v___x_4132_ = v_reuseFailAlloc_4144_;
goto v_reusejp_4131_;
}
v_reusejp_4131_:
{
lean_object* v___x_4133_; lean_object* v___x_4134_; uint8_t v___x_4135_; 
v___x_4133_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4132_);
v___x_4134_ = lean_box(0);
v___x_4135_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4133_, v___x_4134_);
if (v___x_4135_ == 0)
{
lean_object* v___x_4136_; lean_object* v___x_4138_; 
v___x_4136_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_4136_, 0, v_a_4094_);
lean_ctor_set(v___x_4136_, 1, v_b_4095_);
lean_ctor_set(v___x_4136_, 2, v_id_4122_);
lean_ctor_set(v___x_4136_, 3, v_val_4127_);
lean_ctor_set(v___x_4136_, 4, v_val_4130_);
if (v_isShared_4115_ == 0)
{
lean_ctor_set(v___x_4114_, 1, v___x_4136_);
lean_ctor_set(v___x_4114_, 0, v___x_4133_);
v___x_4138_ = v___x_4114_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v___x_4133_);
lean_ctor_set(v_reuseFailAlloc_4141_, 1, v___x_4136_);
v___x_4138_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
lean_object* v___y_4139_; uint8_t v___y_4140_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_EqCnstr_assert(v___x_4138_, v_structId_4123_, v_a_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_, v_a_4102_, v_a_4103_, v_a_4104_, v_a_4105_, v_a_4106_);
v___y_4139_ = _res.v0;
v___y_4140_ = _res.v1;
}
lean_dec(v_structId_4123_);
struct lean_results_1 _res = {v___y_4139_, v___y_4140_};
return _res;
}
}
else
{
lean_object* v___x_4142_; uint8_t v_tag_4143_; 
lean_dec(v___x_4133_);
lean_dec(v_val_4130_);
lean_dec(v_val_4127_);
lean_dec(v_structId_4123_);
lean_dec(v_id_4122_);
lean_del_object(v___x_4114_);
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v___x_4142_ = lean_box(0);
v_tag_4143_ = 0;
struct lean_results_1 _res = {v___x_4142_, v_tag_4143_};
return _res;
}
}
}
else
{
lean_object* v___x_4145_; uint8_t v_tag_4146_; 
lean_dec(v___y_4128_);
lean_dec(v_val_4127_);
lean_dec(v_structId_4123_);
lean_dec(v_id_4122_);
lean_del_object(v___x_4120_);
lean_del_object(v___x_4114_);
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v___x_4145_ = lean_box(0);
v_tag_4146_ = 0;
struct lean_results_1 _res = {v___x_4145_, v_tag_4146_};
return _res;
}
}
else
{
uint8_t v_tag_4147_; 
lean_dec(v_val_4127_);
lean_dec(v_structId_4123_);
lean_dec(v_id_4122_);
lean_del_object(v___x_4120_);
lean_del_object(v___x_4114_);
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v_tag_4147_ = 1;
struct lean_results_1 _res = {v___y_4128_, v_tag_4147_};
return _res;
}
}
else
{
lean_object* v___x_4148_; uint8_t v_tag_4149_; 
lean_dec(v___y_4125_);
lean_dec(v_structId_4123_);
lean_dec(v_id_4122_);
lean_del_object(v___x_4120_);
lean_dec(v_fst_4118_);
lean_del_object(v___x_4114_);
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v___x_4148_ = lean_box(0);
v_tag_4149_ = 0;
struct lean_results_1 _res = {v___x_4148_, v_tag_4149_};
return _res;
}
}
else
{
uint8_t v_tag_4150_; 
lean_dec(v_structId_4123_);
lean_dec(v_id_4122_);
lean_del_object(v___x_4120_);
lean_dec(v_fst_4118_);
lean_del_object(v___x_4114_);
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v_tag_4150_ = 1;
struct lean_results_1 _res = {v___y_4125_, v_tag_4150_};
return _res;
}
}
}
else
{
uint8_t v_tag_4153_; 
lean_del_object(v___x_4114_);
lean_dec(v_fst_4112_);
lean_dec(v___y_4108_);
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v_tag_4153_ = 1;
struct lean_results_1 _res = {v___y_4116_, v_tag_4153_};
return _res;
}
}
}
else
{
uint8_t v_tag_4156_; 
lean_dec(v___y_4108_);
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v_tag_4156_ = 1;
struct lean_results_1 _res = {v___y_4110_, v_tag_4156_};
return _res;
}
}
else
{
uint8_t v_tag_4157_; 
lean_dec_ref(v_b_4095_);
lean_dec_ref(v_a_4094_);
v_tag_4157_ = 1;
struct lean_results_1 _res = {v___y_4108_, v_tag_4157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq___boxed(lean_object* v_a_4158_, lean_object* v_b_4159_, lean_object* v_a_4160_, lean_object* v_a_4161_, lean_object* v_a_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_, lean_object* v_a_4166_, lean_object* v_a_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_){
_start:
{
lean_object* v_res_4172_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(v_a_4158_, v_b_4159_, v_a_4160_, v_a_4161_, v_a_4162_, v_a_4163_, v_a_4164_, v_a_4165_, v_a_4166_, v_a_4167_, v_a_4168_, v_a_4169_, v_a_4170_);
v_res_4172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4172_, 0, _res.v0);
}
lean_dec(v_a_4170_);
lean_dec_ref(v_a_4169_);
lean_dec(v_a_4168_);
lean_dec_ref(v_a_4167_);
lean_dec(v_a_4166_);
lean_dec_ref(v_a_4165_);
lean_dec(v_a_4164_);
lean_dec_ref(v_a_4163_);
lean_dec(v_a_4162_);
lean_dec(v_a_4161_);
lean_dec(v_a_4160_);
return v_res_4172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_processNewEq(lean_object* v_a_4173_, lean_object* v_b_4174_, lean_object* v_a_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_, lean_object* v_a_4178_, lean_object* v_a_4179_, lean_object* v_a_4180_, lean_object* v_a_4181_, lean_object* v_a_4182_, lean_object* v_a_4183_, lean_object* v_a_4184_){
_start:
{
size_t v___x_4186_; size_t v___x_4187_; uint8_t v___x_4188_; 
v___x_4186_ = lean_ptr_addr(v_a_4173_);
v___x_4187_ = lean_ptr_addr(v_b_4174_);
v___x_4188_ = lean_usize_dec_eq(v___x_4186_, v___x_4187_);
if (v___x_4188_ == 0)
{
lean_object* v___y_4189_; uint8_t v___y_4190_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_4173_, v_b_4174_, v_a_4175_, v_a_4183_);
v___y_4189_ = _res.v0;
v___y_4190_ = _res.v1;
}
if (v___y_4190_ == 0)
{
if (lean_obj_tag(v___y_4189_) == 1)
{
lean_object* v_val_4191_; lean_object* v___y_4192_; uint8_t v___y_4193_; 
v_val_4191_ = lean_ctor_get(v___y_4189_, 0);
lean_inc(v_val_4191_);
lean_dec_ref_known(v___y_4189_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(v_val_4191_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4192_ = _res.v0;
v___y_4193_ = _res.v1;
}
if (v___y_4193_ == 0)
{
uint8_t v___x_4194_; 
v___x_4194_ = lean_unbox(v___y_4192_);
lean_dec(v___y_4192_);
if (v___x_4194_ == 0)
{
lean_object* v___y_4195_; uint8_t v___y_4196_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_4191_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4195_ = _res.v0;
v___y_4196_ = _res.v1;
}
if (v___y_4196_ == 0)
{
uint8_t v___x_4197_; 
v___x_4197_ = lean_unbox(v___y_4195_);
lean_dec(v___y_4195_);
if (v___x_4197_ == 0)
{
lean_object* v___y_4198_; uint8_t v___y_4199_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq(v_a_4173_, v_b_4174_, v_val_4191_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4198_ = _res.v0;
v___y_4199_ = _res.v1;
}
lean_dec(v_val_4191_);
struct lean_results_1 _res = {v___y_4198_, v___y_4199_};
return _res;
}
else
{
lean_dec(v_val_4191_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq___redArg(v_a_4173_, v_b_4174_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
}
}
else
{
uint8_t v_tag_4202_; 
lean_dec(v_val_4191_);
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v_tag_4202_ = 1;
struct lean_results_1 _res = {v___y_4195_, v_tag_4202_};
return _res;
}
}
else
{
lean_object* v___y_4203_; uint8_t v___y_4204_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_4191_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4203_ = _res.v0;
v___y_4204_ = _res.v1;
}
if (v___y_4204_ == 0)
{
uint8_t v___x_4205_; 
v___x_4205_ = lean_unbox(v___y_4203_);
lean_dec(v___y_4203_);
if (v___x_4205_ == 0)
{
lean_object* v___y_4206_; uint8_t v___y_4207_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleEq_x27(v_a_4173_, v_b_4174_, v_val_4191_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4206_ = _res.v0;
v___y_4207_ = _res.v1;
}
lean_dec(v_val_4191_);
struct lean_results_1 _res = {v___y_4206_, v___y_4207_};
return _res;
}
else
{
lean_object* v___y_4208_; uint8_t v___y_4209_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingEq_x27(v_a_4173_, v_b_4174_, v_val_4191_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4208_ = _res.v0;
v___y_4209_ = _res.v1;
}
lean_dec(v_val_4191_);
struct lean_results_1 _res = {v___y_4208_, v___y_4209_};
return _res;
}
}
else
{
uint8_t v_tag_4210_; 
lean_dec(v_val_4191_);
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v_tag_4210_ = 1;
struct lean_results_1 _res = {v___y_4203_, v_tag_4210_};
return _res;
}
}
}
else
{
uint8_t v_tag_4211_; 
lean_dec(v_val_4191_);
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v_tag_4211_ = 1;
struct lean_results_1 _res = {v___y_4192_, v_tag_4211_};
return _res;
}
}
else
{
lean_object* v___y_4212_; uint8_t v___y_4213_; 
lean_dec(v___y_4189_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_4173_, v_b_4174_, v_a_4175_, v_a_4183_);
v___y_4212_ = _res.v0;
v___y_4213_ = _res.v1;
}
if (v___y_4213_ == 0)
{
if (lean_obj_tag(v___y_4212_) == 1)
{
lean_object* v_val_4214_; lean_object* v___y_4215_; uint8_t v___y_4216_; 
v_val_4214_ = lean_ctor_get(v___y_4212_, 0);
lean_inc(v_val_4214_);
lean_dec_ref_known(v___y_4212_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_val_4214_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4215_ = _res.v0;
v___y_4216_ = _res.v1;
}
if (v___y_4216_ == 0)
{
lean_object* v_orderedAddInst_x3f_4217_; 
v_orderedAddInst_x3f_4217_ = lean_ctor_get(v___y_4215_, 9);
lean_inc(v_orderedAddInst_x3f_4217_);
lean_dec(v___y_4215_);
if (!lean_is_scalar(v_orderedAddInst_x3f_4217_))
{
lean_object* v___y_4220_; uint8_t v___y_4221_; 
lean_dec_ref_known(v_orderedAddInst_x3f_4217_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq_x27(v_a_4173_, v_b_4174_, v_val_4214_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4220_ = _res.v0;
v___y_4221_ = _res.v1;
}
lean_dec(v_val_4214_);
struct lean_results_1 _res = {v___y_4220_, v___y_4221_};
return _res;
}
else
{
lean_object* v___y_4218_; uint8_t v___y_4219_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleEq(v_a_4173_, v_b_4174_, v_val_4214_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
v___y_4218_ = _res.v0;
v___y_4219_ = _res.v1;
}
lean_dec(v_val_4214_);
struct lean_results_1 _res = {v___y_4218_, v___y_4219_};
return _res;
}
}
else
{
uint8_t v_tag_4222_; 
lean_dec(v_val_4214_);
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v_tag_4222_ = 1;
struct lean_results_1 _res = {v___y_4215_, v_tag_4222_};
return _res;
}
}
else
{
lean_object* v___x_4223_; uint8_t v_tag_4224_; 
lean_dec(v___y_4212_);
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v___x_4223_ = lean_box(0);
v_tag_4224_ = 0;
struct lean_results_1 _res = {v___x_4223_, v_tag_4224_};
return _res;
}
}
else
{
uint8_t v_tag_4225_; 
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v_tag_4225_ = 1;
struct lean_results_1 _res = {v___y_4212_, v_tag_4225_};
return _res;
}
}
}
else
{
uint8_t v_tag_4226_; 
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v_tag_4226_ = 1;
struct lean_results_1 _res = {v___y_4189_, v_tag_4226_};
return _res;
}
}
else
{
lean_object* v___x_4227_; uint8_t v_tag_4228_; 
lean_dec_ref(v_b_4174_);
lean_dec_ref(v_a_4173_);
v___x_4227_ = lean_box(0);
v_tag_4228_ = 0;
struct lean_results_1 _res = {v___x_4227_, v_tag_4228_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewEq___boxed(lean_object* v_a_4229_, lean_object* v_b_4230_, lean_object* v_a_4231_, lean_object* v_a_4232_, lean_object* v_a_4233_, lean_object* v_a_4234_, lean_object* v_a_4235_, lean_object* v_a_4236_, lean_object* v_a_4237_, lean_object* v_a_4238_, lean_object* v_a_4239_, lean_object* v_a_4240_, lean_object* v_a_4241_){
_start:
{
lean_object* v_res_4242_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_processNewEq(v_a_4229_, v_b_4230_, v_a_4231_, v_a_4232_, v_a_4233_, v_a_4234_, v_a_4235_, v_a_4236_, v_a_4237_, v_a_4238_, v_a_4239_, v_a_4240_);
v_res_4242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4242_, 0, _res.v0);
}
lean_dec(v_a_4240_);
lean_dec_ref(v_a_4239_);
lean_dec(v_a_4238_);
lean_dec_ref(v_a_4237_);
lean_dec(v_a_4236_);
lean_dec_ref(v_a_4235_);
lean_dec(v_a_4234_);
lean_dec_ref(v_a_4233_);
lean_dec(v_a_4232_);
lean_dec(v_a_4231_);
return v_res_4242_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(lean_object* v_a_4243_, lean_object* v_b_4244_, lean_object* v_a_4245_, lean_object* v_a_4246_, lean_object* v_a_4247_, lean_object* v_a_4248_, lean_object* v_a_4249_, lean_object* v_a_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_, lean_object* v_a_4255_){
_start:
{
uint8_t v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___y_4260_; uint8_t v___y_4261_; 
v___x_4257_ = 0;
v___x_4258_ = lean_box(v___x_4257_);
lean_inc_ref(v_a_4243_);
v___x_4259_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_4259_, 0, v_a_4243_);
lean_closure_set(v___x_4259_, 1, v___x_4258_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_4259_, v_a_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
v___y_4260_ = _res.v0;
v___y_4261_ = _res.v1;
}
if (v___y_4261_ == 0)
{
if (lean_obj_tag(v___y_4260_) == 1)
{
lean_object* v_val_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___y_4265_; uint8_t v___y_4266_; 
v_val_4262_ = lean_ctor_get(v___y_4260_, 0);
lean_inc(v_val_4262_);
lean_dec_ref_known(v___y_4260_, 1);
v___x_4263_ = lean_box(v___x_4257_);
lean_inc_ref(v_b_4244_);
v___x_4264_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_4264_, 0, v_b_4244_);
lean_closure_set(v___x_4264_, 1, v___x_4263_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_4264_, v_a_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
v___y_4265_ = _res.v0;
v___y_4266_ = _res.v1;
}
if (v___y_4266_ == 0)
{
if (lean_obj_tag(v___y_4265_) == 1)
{
lean_object* v_val_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___y_4272_; uint8_t v___y_4273_; 
v_val_4267_ = lean_ctor_get(v___y_4265_, 0);
lean_inc_n(v_val_4267_, 2);
lean_dec_ref_known(v___y_4265_, 1);
lean_inc(v_val_4262_);
v___x_4268_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_4268_, 0, v_val_4262_);
lean_ctor_set(v___x_4268_, 1, v_val_4267_);
v___x_4269_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_4268_);
lean_inc_ref(v_b_4244_);
lean_inc_ref(v_a_4243_);
v___x_4270_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4270_, 0, v_a_4243_);
lean_ctor_set(v___x_4270_, 1, v_b_4244_);
lean_ctor_set(v___x_4270_, 2, v_val_4262_);
lean_ctor_set(v___x_4270_, 3, v_val_4267_);
v___x_4271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4271_, 0, v___x_4269_);
lean_ctor_set(v___x_4271_, 1, v___x_4270_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_RingDiseqCnstr_cleanupDenominators(v___x_4271_, v_a_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
v___y_4272_ = _res.v0;
v___y_4273_ = _res.v1;
}
if (v___y_4273_ == 0)
{
lean_object* v_p_4274_; lean_object* v___y_4275_; uint8_t v___y_4276_; 
v_p_4274_ = lean_ctor_get(v___y_4272_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_a_4243_, v_a_4246_);
v___y_4275_ = _res.v0;
v___y_4276_ = _res.v1;
}
lean_dec_ref(v_a_4243_);
if (v___y_4276_ == 0)
{
lean_object* v___y_4277_; uint8_t v___y_4278_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_b_4244_, v_a_4246_);
v___y_4277_ = _res.v0;
v___y_4278_ = _res.v1;
}
lean_dec_ref(v_b_4244_);
if (v___y_4278_ == 0)
{
lean_object* v___y_4280_; uint8_t v___x_4295_; 
v___x_4295_ = lean_nat_dec_le(v___y_4275_, v___y_4277_);
if (v___x_4295_ == 0)
{
lean_dec(v___y_4277_);
v___y_4280_ = v___y_4275_;
goto v___jp_4279_;
}
else
{
lean_dec(v___y_4275_);
v___y_4280_ = v___y_4277_;
goto v___jp_4279_;
}
v___jp_4279_:
{
lean_object* v___y_4281_; uint8_t v___y_4282_; 
lean_inc_ref(v_p_4274_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_4274_, v___y_4280_, v_a_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
v___y_4281_ = _res.v0;
v___y_4282_ = _res.v1;
}
if (v___y_4282_ == 0)
{
lean_object* v___y_4283_; uint8_t v___y_4284_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v___y_4281_, v___x_4257_, v_a_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
v___y_4283_ = _res.v0;
v___y_4284_ = _res.v1;
}
if (v___y_4284_ == 0)
{
if (lean_obj_tag(v___y_4283_) == 1)
{
lean_object* v_val_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; 
v_val_4285_ = lean_ctor_get(v___y_4283_, 0);
lean_inc_n(v_val_4285_, 2);
lean_dec_ref_known(v___y_4283_, 1);
v___x_4286_ = l_Lean_Grind_Linarith_Expr_norm(v_val_4285_);
v___x_4287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4287_, 0, v___y_4272_);
lean_ctor_set(v___x_4287_, 1, v_val_4285_);
v___x_4288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4288_, 0, v___x_4286_);
lean_ctor_set(v___x_4288_, 1, v___x_4287_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_4288_, v_a_4245_, v_a_4246_, v_a_4247_, v_a_4248_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
}
else
{
lean_object* v___x_4291_; uint8_t v_tag_4292_; 
lean_dec(v___y_4283_);
lean_dec(v___y_4272_);
v___x_4291_ = lean_box(0);
v_tag_4292_ = 0;
struct lean_results_1 _res = {v___x_4291_, v_tag_4292_};
return _res;
}
}
else
{
uint8_t v_tag_4293_; 
lean_dec(v___y_4272_);
v_tag_4293_ = 1;
struct lean_results_1 _res = {v___y_4283_, v_tag_4293_};
return _res;
}
}
else
{
uint8_t v_tag_4294_; 
lean_dec(v___y_4272_);
v_tag_4294_ = 1;
struct lean_results_1 _res = {v___y_4281_, v_tag_4294_};
return _res;
}
}
}
else
{
uint8_t v_tag_4296_; 
lean_dec(v___y_4275_);
lean_dec(v___y_4272_);
v_tag_4296_ = 1;
struct lean_results_1 _res = {v___y_4277_, v_tag_4296_};
return _res;
}
}
else
{
uint8_t v_tag_4297_; 
lean_dec(v___y_4272_);
lean_dec_ref(v_b_4244_);
v_tag_4297_ = 1;
struct lean_results_1 _res = {v___y_4275_, v_tag_4297_};
return _res;
}
}
else
{
uint8_t v_tag_4298_; 
lean_dec_ref(v_b_4244_);
lean_dec_ref(v_a_4243_);
v_tag_4298_ = 1;
struct lean_results_1 _res = {v___y_4272_, v_tag_4298_};
return _res;
}
}
else
{
lean_object* v___x_4299_; uint8_t v_tag_4300_; 
lean_dec(v___y_4265_);
lean_dec(v_val_4262_);
lean_dec_ref(v_b_4244_);
lean_dec_ref(v_a_4243_);
v___x_4299_ = lean_box(0);
v_tag_4300_ = 0;
struct lean_results_1 _res = {v___x_4299_, v_tag_4300_};
return _res;
}
}
else
{
uint8_t v_tag_4301_; 
lean_dec(v_val_4262_);
lean_dec_ref(v_b_4244_);
lean_dec_ref(v_a_4243_);
v_tag_4301_ = 1;
struct lean_results_1 _res = {v___y_4265_, v_tag_4301_};
return _res;
}
}
else
{
lean_object* v___x_4302_; uint8_t v_tag_4303_; 
lean_dec(v___y_4260_);
lean_dec_ref(v_b_4244_);
lean_dec_ref(v_a_4243_);
v___x_4302_ = lean_box(0);
v_tag_4303_ = 0;
struct lean_results_1 _res = {v___x_4302_, v_tag_4303_};
return _res;
}
}
else
{
uint8_t v_tag_4304_; 
lean_dec_ref(v_b_4244_);
lean_dec_ref(v_a_4243_);
v_tag_4304_ = 1;
struct lean_results_1 _res = {v___y_4260_, v_tag_4304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq___boxed(lean_object* v_a_4305_, lean_object* v_b_4306_, lean_object* v_a_4307_, lean_object* v_a_4308_, lean_object* v_a_4309_, lean_object* v_a_4310_, lean_object* v_a_4311_, lean_object* v_a_4312_, lean_object* v_a_4313_, lean_object* v_a_4314_, lean_object* v_a_4315_, lean_object* v_a_4316_, lean_object* v_a_4317_, lean_object* v_a_4318_){
_start:
{
lean_object* v_res_4319_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(v_a_4305_, v_b_4306_, v_a_4307_, v_a_4308_, v_a_4309_, v_a_4310_, v_a_4311_, v_a_4312_, v_a_4313_, v_a_4314_, v_a_4315_, v_a_4316_, v_a_4317_);
v_res_4319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4319_, 0, _res.v0);
}
lean_dec(v_a_4317_);
lean_dec_ref(v_a_4316_);
lean_dec(v_a_4315_);
lean_dec_ref(v_a_4314_);
lean_dec(v_a_4313_);
lean_dec_ref(v_a_4312_);
lean_dec(v_a_4311_);
lean_dec_ref(v_a_4310_);
lean_dec(v_a_4309_);
lean_dec(v_a_4308_);
lean_dec(v_a_4307_);
return v_res_4319_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(lean_object* v_a_4320_, lean_object* v_b_4321_, lean_object* v_a_4322_, lean_object* v_a_4323_, lean_object* v_a_4324_, lean_object* v_a_4325_, lean_object* v_a_4326_, lean_object* v_a_4327_, lean_object* v_a_4328_, lean_object* v_a_4329_, lean_object* v_a_4330_, lean_object* v_a_4331_, lean_object* v_a_4332_){
_start:
{
uint8_t v___x_4334_; lean_object* v___y_4335_; uint8_t v___y_4336_; 
v___x_4334_ = 0;
lean_inc_ref(v_a_4320_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_4320_, v___x_4334_, v_a_4322_, v_a_4323_, v_a_4324_, v_a_4325_, v_a_4326_, v_a_4327_, v_a_4328_, v_a_4329_, v_a_4330_, v_a_4331_, v_a_4332_);
v___y_4335_ = _res.v0;
v___y_4336_ = _res.v1;
}
if (v___y_4336_ == 0)
{
if (lean_obj_tag(v___y_4335_) == 1)
{
lean_object* v_val_4337_; lean_object* v___y_4338_; uint8_t v___y_4339_; 
v_val_4337_ = lean_ctor_get(v___y_4335_, 0);
lean_inc(v_val_4337_);
lean_dec_ref_known(v___y_4335_, 1);
lean_inc_ref(v_b_4321_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_b_4321_, v___x_4334_, v_a_4322_, v_a_4323_, v_a_4324_, v_a_4325_, v_a_4326_, v_a_4327_, v_a_4328_, v_a_4329_, v_a_4330_, v_a_4331_, v_a_4332_);
v___y_4338_ = _res.v0;
v___y_4339_ = _res.v1;
}
if (v___y_4339_ == 0)
{
if (lean_obj_tag(v___y_4338_) == 1)
{
lean_object* v_val_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; 
v_val_4340_ = lean_ctor_get(v___y_4338_, 0);
lean_inc_n(v_val_4340_, 2);
lean_dec_ref_known(v___y_4338_, 1);
lean_inc(v_val_4337_);
v___x_4341_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_4341_, 0, v_val_4337_);
lean_ctor_set(v___x_4341_, 1, v_val_4340_);
v___x_4342_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4341_);
v___x_4343_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4343_, 0, v_a_4320_);
lean_ctor_set(v___x_4343_, 1, v_b_4321_);
lean_ctor_set(v___x_4343_, 2, v_val_4337_);
lean_ctor_set(v___x_4343_, 3, v_val_4340_);
v___x_4344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4344_, 0, v___x_4342_);
lean_ctor_set(v___x_4344_, 1, v___x_4343_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_4344_, v_a_4322_, v_a_4323_, v_a_4324_, v_a_4325_, v_a_4326_, v_a_4327_, v_a_4328_, v_a_4329_, v_a_4330_, v_a_4331_, v_a_4332_);
}
else
{
lean_object* v___x_4347_; uint8_t v_tag_4348_; 
lean_dec(v___y_4338_);
lean_dec(v_val_4337_);
lean_dec_ref(v_b_4321_);
lean_dec_ref(v_a_4320_);
v___x_4347_ = lean_box(0);
v_tag_4348_ = 0;
struct lean_results_1 _res = {v___x_4347_, v_tag_4348_};
return _res;
}
}
else
{
uint8_t v_tag_4349_; 
lean_dec(v_val_4337_);
lean_dec_ref(v_b_4321_);
lean_dec_ref(v_a_4320_);
v_tag_4349_ = 1;
struct lean_results_1 _res = {v___y_4338_, v_tag_4349_};
return _res;
}
}
else
{
lean_object* v___x_4350_; uint8_t v_tag_4351_; 
lean_dec(v___y_4335_);
lean_dec_ref(v_b_4321_);
lean_dec_ref(v_a_4320_);
v___x_4350_ = lean_box(0);
v_tag_4351_ = 0;
struct lean_results_1 _res = {v___x_4350_, v_tag_4351_};
return _res;
}
}
else
{
uint8_t v_tag_4352_; 
lean_dec_ref(v_b_4321_);
lean_dec_ref(v_a_4320_);
v_tag_4352_ = 1;
struct lean_results_1 _res = {v___y_4335_, v_tag_4352_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq___boxed(lean_object* v_a_4353_, lean_object* v_b_4354_, lean_object* v_a_4355_, lean_object* v_a_4356_, lean_object* v_a_4357_, lean_object* v_a_4358_, lean_object* v_a_4359_, lean_object* v_a_4360_, lean_object* v_a_4361_, lean_object* v_a_4362_, lean_object* v_a_4363_, lean_object* v_a_4364_, lean_object* v_a_4365_, lean_object* v_a_4366_){
_start:
{
lean_object* v_res_4367_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(v_a_4353_, v_b_4354_, v_a_4355_, v_a_4356_, v_a_4357_, v_a_4358_, v_a_4359_, v_a_4360_, v_a_4361_, v_a_4362_, v_a_4363_, v_a_4364_, v_a_4365_);
v_res_4367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4367_, 0, _res.v0);
}
lean_dec(v_a_4365_);
lean_dec_ref(v_a_4364_);
lean_dec(v_a_4363_);
lean_dec_ref(v_a_4362_);
lean_dec(v_a_4361_);
lean_dec_ref(v_a_4360_);
lean_dec(v_a_4359_);
lean_dec_ref(v_a_4358_);
lean_dec(v_a_4357_);
lean_dec(v_a_4356_);
lean_dec(v_a_4355_);
return v_res_4367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(lean_object* v_a_4368_, lean_object* v_b_4369_, lean_object* v_a_4370_, lean_object* v_a_4371_, lean_object* v_a_4372_, lean_object* v_a_4373_, lean_object* v_a_4374_, lean_object* v_a_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_, lean_object* v_a_4380_){
_start:
{
lean_object* v___y_4382_; uint8_t v___y_4383_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_4370_, v_a_4371_, v_a_4372_, v_a_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_);
v___y_4382_ = _res.v0;
v___y_4383_ = _res.v1;
}
if (v___y_4383_ == 0)
{
lean_object* v_addRightCancelInst_x3f_4384_; 
v_addRightCancelInst_x3f_4384_ = lean_ctor_get(v___y_4382_, 11);
if (!lean_is_scalar(v_addRightCancelInst_x3f_4384_))
{
lean_object* v_id_4387_; lean_object* v_structId_4388_; lean_object* v___y_4389_; uint8_t v___y_4390_; 
v_id_4387_ = lean_ctor_get(v___y_4382_, 0);
lean_inc(v_id_4387_);
v_structId_4388_ = lean_ctor_get(v___y_4382_, 1);
lean_inc(v_structId_4388_);
lean_dec(v___y_4382_);
lean_inc_ref(v_a_4368_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_a_4368_, v_a_4370_, v_a_4371_, v_a_4372_, v_a_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_);
v___y_4389_ = _res.v0;
v___y_4390_ = _res.v1;
}
if (v___y_4390_ == 0)
{
lean_object* v_fst_4391_; lean_object* v___x_4393_; uint8_t v_isShared_4394_; uint8_t v_isSharedCheck_4427_; 
v_fst_4391_ = lean_ctor_get(v___y_4389_, 0);
v_isSharedCheck_4427_ = !lean_is_exclusive(v___y_4389_);
if (v_isSharedCheck_4427_ == 0)
{
lean_object* v_unused_4428_; 
v_unused_4428_ = lean_ctor_get(v___y_4389_, 1);
lean_dec(v_unused_4428_);
v___x_4393_ = v___y_4389_;
v_isShared_4394_ = v_isSharedCheck_4427_;
goto v_resetjp_4392_;
}
else
{
lean_inc(v_fst_4391_);
lean_dec(v___y_4389_);
v___x_4393_ = lean_box(0);
v_isShared_4394_ = v_isSharedCheck_4427_;
goto v_resetjp_4392_;
}
v_resetjp_4392_:
{
lean_object* v___y_4395_; uint8_t v___y_4396_; 
lean_inc_ref(v_b_4369_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_b_4369_, v_a_4370_, v_a_4371_, v_a_4372_, v_a_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_);
v___y_4395_ = _res.v0;
v___y_4396_ = _res.v1;
}
if (v___y_4396_ == 0)
{
lean_object* v_fst_4397_; lean_object* v___x_4399_; uint8_t v_isShared_4400_; uint8_t v_isSharedCheck_4424_; 
v_fst_4397_ = lean_ctor_get(v___y_4395_, 0);
v_isSharedCheck_4424_ = !lean_is_exclusive(v___y_4395_);
if (v_isSharedCheck_4424_ == 0)
{
lean_object* v_unused_4425_; 
v_unused_4425_ = lean_ctor_get(v___y_4395_, 1);
lean_dec(v_unused_4425_);
v___x_4399_ = v___y_4395_;
v_isShared_4400_ = v_isSharedCheck_4424_;
goto v_resetjp_4398_;
}
else
{
lean_inc(v_fst_4397_);
lean_dec(v___y_4395_);
v___x_4399_ = lean_box(0);
v_isShared_4400_ = v_isSharedCheck_4424_;
goto v_resetjp_4398_;
}
v_resetjp_4398_:
{
uint8_t v___x_4401_; lean_object* v___y_4402_; uint8_t v___y_4403_; 
v___x_4401_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4391_, v___x_4401_, v_structId_4388_, v_a_4371_, v_a_4372_, v_a_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_);
v___y_4402_ = _res.v0;
v___y_4403_ = _res.v1;
}
if (v___y_4403_ == 0)
{
if (lean_obj_tag(v___y_4402_) == 1)
{
lean_object* v_val_4404_; lean_object* v___y_4405_; uint8_t v___y_4406_; 
v_val_4404_ = lean_ctor_get(v___y_4402_, 0);
lean_inc(v_val_4404_);
lean_dec_ref_known(v___y_4402_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_4397_, v___x_4401_, v_structId_4388_, v_a_4371_, v_a_4372_, v_a_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_);
v___y_4405_ = _res.v0;
v___y_4406_ = _res.v1;
}
if (v___y_4406_ == 0)
{
if (lean_obj_tag(v___y_4405_) == 1)
{
lean_object* v_val_4407_; lean_object* v___x_4409_; 
v_val_4407_ = lean_ctor_get(v___y_4405_, 0);
lean_inc_n(v_val_4407_, 2);
lean_dec_ref_known(v___y_4405_, 1);
lean_inc(v_val_4404_);
if (v_isShared_4400_ == 0)
{
lean_ctor_set_tag(v___x_4399_, 3);
lean_ctor_set(v___x_4399_, 1, v_val_4407_);
lean_ctor_set(v___x_4399_, 0, v_val_4404_);
v___x_4409_ = v___x_4399_;
goto v_reusejp_4408_;
}
else
{
lean_object* v_reuseFailAlloc_4417_; 
v_reuseFailAlloc_4417_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4417_, 0, v_val_4404_);
lean_ctor_set(v_reuseFailAlloc_4417_, 1, v_val_4407_);
v___x_4409_ = v_reuseFailAlloc_4417_;
goto v_reusejp_4408_;
}
v_reusejp_4408_:
{
lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4413_; 
v___x_4410_ = l_Lean_Grind_Linarith_Expr_norm(v___x_4409_);
v___x_4411_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_4411_, 0, v_a_4368_);
lean_ctor_set(v___x_4411_, 1, v_b_4369_);
lean_ctor_set(v___x_4411_, 2, v_id_4387_);
lean_ctor_set(v___x_4411_, 3, v_val_4404_);
lean_ctor_set(v___x_4411_, 4, v_val_4407_);
if (v_isShared_4394_ == 0)
{
lean_ctor_set(v___x_4393_, 1, v___x_4411_);
lean_ctor_set(v___x_4393_, 0, v___x_4410_);
v___x_4413_ = v___x_4393_;
goto v_reusejp_4412_;
}
else
{
lean_object* v_reuseFailAlloc_4416_; 
v_reuseFailAlloc_4416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4416_, 0, v___x_4410_);
lean_ctor_set(v_reuseFailAlloc_4416_, 1, v___x_4411_);
v___x_4413_ = v_reuseFailAlloc_4416_;
goto v_reusejp_4412_;
}
v_reusejp_4412_:
{
lean_object* v___y_4414_; uint8_t v___y_4415_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_DiseqCnstr_assert(v___x_4413_, v_structId_4388_, v_a_4371_, v_a_4372_, v_a_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_);
v___y_4414_ = _res.v0;
v___y_4415_ = _res.v1;
}
lean_dec(v_structId_4388_);
struct lean_results_1 _res = {v___y_4414_, v___y_4415_};
return _res;
}
}
}
else
{
lean_object* v___x_4418_; uint8_t v_tag_4419_; 
lean_dec(v___y_4405_);
lean_dec(v_val_4404_);
lean_del_object(v___x_4399_);
lean_del_object(v___x_4393_);
lean_dec(v_structId_4388_);
lean_dec(v_id_4387_);
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_a_4368_);
v___x_4418_ = lean_box(0);
v_tag_4419_ = 0;
struct lean_results_1 _res = {v___x_4418_, v_tag_4419_};
return _res;
}
}
else
{
uint8_t v_tag_4420_; 
lean_dec(v_val_4404_);
lean_del_object(v___x_4399_);
lean_del_object(v___x_4393_);
lean_dec(v_structId_4388_);
lean_dec(v_id_4387_);
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_a_4368_);
v_tag_4420_ = 1;
struct lean_results_1 _res = {v___y_4405_, v_tag_4420_};
return _res;
}
}
else
{
lean_object* v___x_4421_; uint8_t v_tag_4422_; 
lean_dec(v___y_4402_);
lean_del_object(v___x_4399_);
lean_dec(v_fst_4397_);
lean_del_object(v___x_4393_);
lean_dec(v_structId_4388_);
lean_dec(v_id_4387_);
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_a_4368_);
v___x_4421_ = lean_box(0);
v_tag_4422_ = 0;
struct lean_results_1 _res = {v___x_4421_, v_tag_4422_};
return _res;
}
}
else
{
uint8_t v_tag_4423_; 
lean_del_object(v___x_4399_);
lean_dec(v_fst_4397_);
lean_del_object(v___x_4393_);
lean_dec(v_structId_4388_);
lean_dec(v_id_4387_);
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_a_4368_);
v_tag_4423_ = 1;
struct lean_results_1 _res = {v___y_4402_, v_tag_4423_};
return _res;
}
}
}
else
{
uint8_t v_tag_4426_; 
lean_del_object(v___x_4393_);
lean_dec(v_fst_4391_);
lean_dec(v_structId_4388_);
lean_dec(v_id_4387_);
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_a_4368_);
v_tag_4426_ = 1;
struct lean_results_1 _res = {v___y_4395_, v_tag_4426_};
return _res;
}
}
}
else
{
uint8_t v_tag_4429_; 
lean_dec(v_structId_4388_);
lean_dec(v_id_4387_);
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_a_4368_);
v_tag_4429_ = 1;
struct lean_results_1 _res = {v___y_4389_, v_tag_4429_};
return _res;
}
}
else
{
lean_dec(v___y_4382_);
return l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(v_a_4368_, v_b_4369_, v_a_4370_, v_a_4371_, v_a_4372_, v_a_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_);
}
}
else
{
uint8_t v_tag_4430_; 
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_a_4368_);
v_tag_4430_ = 1;
struct lean_results_1 _res = {v___y_4382_, v_tag_4430_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq___boxed(lean_object* v_a_4431_, lean_object* v_b_4432_, lean_object* v_a_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_, lean_object* v_a_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_, lean_object* v_a_4442_, lean_object* v_a_4443_, lean_object* v_a_4444_){
_start:
{
lean_object* v_res_4445_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(v_a_4431_, v_b_4432_, v_a_4433_, v_a_4434_, v_a_4435_, v_a_4436_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_, v_a_4441_, v_a_4442_, v_a_4443_);
v_res_4445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4445_, 0, _res.v0);
}
lean_dec(v_a_4443_);
lean_dec_ref(v_a_4442_);
lean_dec(v_a_4441_);
lean_dec_ref(v_a_4440_);
lean_dec(v_a_4439_);
lean_dec_ref(v_a_4438_);
lean_dec(v_a_4437_);
lean_dec_ref(v_a_4436_);
lean_dec(v_a_4435_);
lean_dec(v_a_4434_);
lean_dec(v_a_4433_);
return v_res_4445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(lean_object* v_a_4446_, lean_object* v_b_4447_, lean_object* v_a_4448_, lean_object* v_a_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_, lean_object* v_a_4455_, lean_object* v_a_4456_, lean_object* v_a_4457_){
_start:
{
lean_object* v___y_4459_; uint8_t v___y_4460_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_inSameStruct_x3f___redArg(v_a_4446_, v_b_4447_, v_a_4448_, v_a_4456_);
v___y_4459_ = _res.v0;
v___y_4460_ = _res.v1;
}
if (v___y_4460_ == 0)
{
if (lean_obj_tag(v___y_4459_) == 1)
{
lean_object* v_val_4461_; lean_object* v___y_4462_; uint8_t v___y_4463_; 
v_val_4461_ = lean_ctor_get(v___y_4459_, 0);
lean_inc(v_val_4461_);
lean_dec_ref_known(v___y_4459_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_val_4461_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_, v_a_4456_, v_a_4457_);
v___y_4462_ = _res.v0;
v___y_4463_ = _res.v1;
}
if (v___y_4463_ == 0)
{
uint8_t v___x_4464_; 
v___x_4464_ = lean_unbox(v___y_4462_);
lean_dec(v___y_4462_);
if (v___x_4464_ == 0)
{
lean_object* v___y_4465_; uint8_t v___y_4466_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewIntModuleDiseq(v_a_4446_, v_b_4447_, v_val_4461_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_, v_a_4456_, v_a_4457_);
v___y_4465_ = _res.v0;
v___y_4466_ = _res.v1;
}
lean_dec(v_val_4461_);
struct lean_results_1 _res = {v___y_4465_, v___y_4466_};
return _res;
}
else
{
lean_object* v___y_4467_; uint8_t v___y_4468_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewCommRingDiseq(v_a_4446_, v_b_4447_, v_val_4461_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_, v_a_4456_, v_a_4457_);
v___y_4467_ = _res.v0;
v___y_4468_ = _res.v1;
}
lean_dec(v_val_4461_);
struct lean_results_1 _res = {v___y_4467_, v___y_4468_};
return _res;
}
}
else
{
uint8_t v_tag_4469_; 
lean_dec(v_val_4461_);
lean_dec_ref(v_b_4447_);
lean_dec_ref(v_a_4446_);
v_tag_4469_ = 1;
struct lean_results_1 _res = {v___y_4462_, v_tag_4469_};
return _res;
}
}
else
{
lean_object* v___y_4470_; uint8_t v___y_4471_; 
lean_dec(v___y_4459_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_4446_, v_b_4447_, v_a_4448_, v_a_4456_);
v___y_4470_ = _res.v0;
v___y_4471_ = _res.v1;
}
if (v___y_4471_ == 0)
{
if (lean_obj_tag(v___y_4470_) == 1)
{
lean_object* v_val_4472_; lean_object* v___y_4473_; uint8_t v___y_4474_; 
v_val_4472_ = lean_ctor_get(v___y_4470_, 0);
lean_inc(v_val_4472_);
lean_dec_ref_known(v___y_4470_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_PropagateEq_0__Lean_Meta_Grind_Arith_Linear_processNewNatModuleDiseq(v_a_4446_, v_b_4447_, v_val_4472_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_, v_a_4456_, v_a_4457_);
v___y_4473_ = _res.v0;
v___y_4474_ = _res.v1;
}
lean_dec(v_val_4472_);
struct lean_results_1 _res = {v___y_4473_, v___y_4474_};
return _res;
}
else
{
lean_object* v___x_4475_; uint8_t v_tag_4476_; 
lean_dec(v___y_4470_);
lean_dec_ref(v_b_4447_);
lean_dec_ref(v_a_4446_);
v___x_4475_ = lean_box(0);
v_tag_4476_ = 0;
struct lean_results_1 _res = {v___x_4475_, v_tag_4476_};
return _res;
}
}
else
{
uint8_t v_tag_4477_; 
lean_dec_ref(v_b_4447_);
lean_dec_ref(v_a_4446_);
v_tag_4477_ = 1;
struct lean_results_1 _res = {v___y_4470_, v_tag_4477_};
return _res;
}
}
}
else
{
uint8_t v_tag_4478_; 
lean_dec_ref(v_b_4447_);
lean_dec_ref(v_a_4446_);
v_tag_4478_ = 1;
struct lean_results_1 _res = {v___y_4459_, v_tag_4478_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processNewDiseq___boxed(lean_object* v_a_4479_, lean_object* v_b_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_, lean_object* v_a_4483_, lean_object* v_a_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_, lean_object* v_a_4491_){
_start:
{
lean_object* v_res_4492_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_processNewDiseq(v_a_4479_, v_b_4480_, v_a_4481_, v_a_4482_, v_a_4483_, v_a_4484_, v_a_4485_, v_a_4486_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v_res_4492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4492_, 0, _res.v0);
}
lean_dec(v_a_4490_);
lean_dec_ref(v_a_4489_);
lean_dec(v_a_4488_);
lean_dec_ref(v_a_4487_);
lean_dec(v_a_4486_);
lean_dec_ref(v_a_4485_);
lean_dec(v_a_4484_);
lean_dec_ref(v_a_4483_);
lean_dec(v_a_4482_);
lean_dec(v_a_4481_);
return v_res_4492_;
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
