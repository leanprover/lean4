// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.LinearM import Lean.Meta.Tactic.Grind.Arith.CommRing.Reify import Lean.Meta.Tactic.Grind.Arith.Linear.Den import Lean.Meta.Tactic.Grind.Arith.Linear.StructId import Lean.Meta.Tactic.Grind.Arith.Linear.Reify import Lean.Meta.Tactic.Grind.Arith.Linear.Proof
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
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_reify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Expr_norm(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setInconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Grind_Linarith_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_ofNatModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_RingIneqCnstr_cleanupDenominators(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Grind_CommRing_Poly_toIntModuleExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`grind linarith` internal error, structure is not an ordered module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind linarith` internal error, structure is not an ordered int module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "linarith"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trivial"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__4_value),LEAN_SCALAR_PTR_LITERAL(111, 219, 223, 129, 16, 82, 214, 104)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "unsat"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__9_value),LEAN_SCALAR_PTR_LITERAL(30, 205, 246, 167, 183, 132, 208, 174)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "store"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 36, 82, 219, 127, 154, 201, 164)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__12_value),LEAN_SCALAR_PTR_LITERAL(108, 151, 24, 43, 11, 190, 144, 191)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 36, 82, 219, 127, 154, 201, 164)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq___boxed(lean_object**);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_propagateIneq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf(lean_object* v_fn_x3f_1_, lean_object* v_inst_2_){
_start:
{
if (lean_obj_tag(v_fn_x3f_1_) == 1)
{
lean_object* v_val_3_; lean_object* v___x_4_; size_t v___x_5_; size_t v___x_6_; uint8_t v___x_7_; 
v_val_3_ = lean_ctor_get(v_fn_x3f_1_, 0);
v___x_4_ = l_Lean_Expr_appArg_x21(v_val_3_);
v___x_5_ = lean_ptr_addr(v___x_4_);
lean_dec_ref(v___x_4_);
v___x_6_ = lean_ptr_addr(v_inst_2_);
v___x_7_ = lean_usize_dec_eq(v___x_5_, v___x_6_);
return v___x_7_;
}
else
{
uint8_t v___x_8_; 
v___x_8_ = 0;
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf___boxed(lean_object* v_fn_x3f_9_, lean_object* v_inst_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf(v_fn_x3f_9_, v_inst_10_);
lean_dec_ref(v_inst_10_);
lean_dec(v_fn_x3f_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2_spec__4(lean_object* v_c_13_, lean_object* v_x_14_, size_t v_x_15_, size_t v_x_16_){
_start:
{
if (lean_ptr_tag(v_x_14_) == 0)
{
lean_object* v_cs_17_; size_t v_j_18_; lean_object* v___x_19_; lean_object* v___x_20_; uint8_t v___x_21_; 
v_cs_17_ = lean_ctor_get(v_x_14_, 0);
v_j_18_ = lean_usize_shift_right(v_x_15_, v_x_16_);
v___x_19_ = lean_usize_to_nat(v_j_18_);
v___x_20_ = lean_array_get_size(v_cs_17_);
v___x_21_ = lean_nat_dec_lt(v___x_19_, v___x_20_);
if (v___x_21_ == 0)
{
lean_dec(v___x_19_);
lean_dec_ref(v_c_13_);
return v_x_14_;
}
else
{
lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_40_; 
lean_inc_ref(v_cs_17_);
v_isSharedCheck_40_ = !lean_is_exclusive(v_x_14_);
if (v_isSharedCheck_40_ == 0)
{
lean_object* v_unused_41_; 
v_unused_41_ = lean_ctor_get(v_x_14_, 0);
lean_dec(v_unused_41_);
v___x_23_ = v_x_14_;
v_isShared_24_ = v_isSharedCheck_40_;
goto v_resetjp_22_;
}
else
{
lean_dec(v_x_14_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_40_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
size_t v___x_25_; size_t v___x_26_; size_t v___x_27_; size_t v_i_28_; size_t v___x_29_; size_t v_shift_30_; lean_object* v_xs_31_; lean_object* v_v_32_; lean_object* v___x_33_; lean_object* v_xs_x27_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_38_; 
v___x_25_ = ((size_t)1ULL);
v___x_26_ = lean_usize_shift_left(v___x_25_, v_x_16_);
v___x_27_ = lean_usize_sub(v___x_26_, v___x_25_);
v_i_28_ = lean_usize_land(v_x_15_, v___x_27_);
v___x_29_ = ((size_t)5ULL);
v_shift_30_ = lean_usize_sub(v_x_16_, v___x_29_);
v_xs_31_ = lean_ensure_exclusive_array(v_cs_17_);
v_v_32_ = lean_array_fget_borrowed(v_xs_31_, v___x_19_);
v___x_33_ = lean_box(0);
v_xs_x27_34_ = lean_array_fset_exclusive_no_dec(v_xs_31_, v___x_19_, v___x_33_);
v___x_35_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2_spec__4(v_c_13_, v_v_32_, v_i_28_, v_shift_30_);
v___x_36_ = lean_array_fset(v_xs_x27_34_, v___x_19_, v___x_35_);
lean_dec(v___x_19_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 0, v___x_36_);
v___x_38_ = v___x_23_;
goto v_reusejp_37_;
}
else
{
lean_object* v_reuseFailAlloc_39_; 
v_reuseFailAlloc_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_39_, 0, v___x_36_);
v___x_38_ = v_reuseFailAlloc_39_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
return v___x_38_;
}
}
}
}
else
{
lean_object* v_vs_42_; lean_object* v___x_43_; lean_object* v___x_44_; uint8_t v___x_45_; 
v_vs_42_ = lean_ctor_get(v_x_14_, 0);
v___x_43_ = lean_usize_to_nat(v_x_15_);
v___x_44_ = lean_array_get_size(v_vs_42_);
v___x_45_ = lean_nat_dec_lt(v___x_43_, v___x_44_);
if (v___x_45_ == 0)
{
lean_dec(v___x_43_);
lean_dec_ref(v_c_13_);
return v_x_14_;
}
else
{
lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_58_; 
lean_inc_ref(v_vs_42_);
v_isSharedCheck_58_ = !lean_is_exclusive(v_x_14_);
if (v_isSharedCheck_58_ == 0)
{
lean_object* v_unused_59_; 
v_unused_59_ = lean_ctor_get(v_x_14_, 0);
lean_dec(v_unused_59_);
v___x_47_ = v_x_14_;
v_isShared_48_ = v_isSharedCheck_58_;
goto v_resetjp_46_;
}
else
{
lean_dec(v_x_14_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_58_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v_xs_49_; lean_object* v_v_50_; lean_object* v___x_51_; lean_object* v_xs_x27_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_56_; 
v_xs_49_ = lean_ensure_exclusive_array(v_vs_42_);
v_v_50_ = lean_array_fget_borrowed(v_xs_49_, v___x_43_);
v___x_51_ = lean_box(0);
v_xs_x27_52_ = lean_array_fset_exclusive_no_dec(v_xs_49_, v___x_43_, v___x_51_);
v___x_53_ = l_Lean_PersistentArray_push___redArg(v_v_50_, v_c_13_);
v___x_54_ = lean_array_fset(v_xs_x27_52_, v___x_43_, v___x_53_);
lean_dec(v___x_43_);
if (v_isShared_48_ == 0)
{
lean_ctor_set(v___x_47_, 0, v___x_54_);
v___x_56_ = v___x_47_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v___x_54_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
return v___x_56_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2_spec__4___boxed(lean_object* v_c_60_, lean_object* v_x_61_, lean_object* v_x_62_, lean_object* v_x_63_){
_start:
{
size_t v_x_61561__boxed_64_; size_t v_x_61562__boxed_65_; lean_object* v_res_66_; 
v_x_61561__boxed_64_ = lean_unbox_usize(v_x_62_);
lean_dec(v_x_62_);
v_x_61562__boxed_65_ = lean_unbox_usize(v_x_63_);
lean_dec(v_x_63_);
v_res_66_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2_spec__4(v_c_60_, v_x_61_, v_x_61561__boxed_64_, v_x_61562__boxed_65_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2(lean_object* v_c_67_, lean_object* v_t_68_, lean_object* v_i_69_){
_start:
{
lean_object* v_root_70_; lean_object* v_tail_71_; lean_object* v_size_72_; size_t v_shift_73_; lean_object* v_tailOff_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_99_; 
v_root_70_ = lean_ctor_get(v_t_68_, 0);
v_tail_71_ = lean_ctor_get(v_t_68_, 1);
v_size_72_ = lean_ctor_get(v_t_68_, 2);
v_shift_73_ = lean_ctor_get_usize(v_t_68_, 4);
v_tailOff_74_ = lean_ctor_get(v_t_68_, 3);
v_isSharedCheck_99_ = !lean_is_exclusive(v_t_68_);
if (v_isSharedCheck_99_ == 0)
{
v___x_76_ = v_t_68_;
v_isShared_77_ = v_isSharedCheck_99_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_tailOff_74_);
lean_inc(v_size_72_);
lean_inc(v_tail_71_);
lean_inc(v_root_70_);
lean_dec(v_t_68_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_99_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
uint8_t v___x_78_; 
v___x_78_ = lean_nat_dec_le(v_tailOff_74_, v_i_69_);
if (v___x_78_ == 0)
{
size_t v___x_79_; lean_object* v___x_80_; lean_object* v___x_82_; 
v___x_79_ = lean_usize_of_nat(v_i_69_);
v___x_80_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2_spec__4(v_c_67_, v_root_70_, v___x_79_, v_shift_73_);
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 0, v___x_80_);
v___x_82_ = v___x_76_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_80_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_tail_71_);
lean_ctor_set(v_reuseFailAlloc_83_, 2, v_size_72_);
lean_ctor_set(v_reuseFailAlloc_83_, 3, v_tailOff_74_);
lean_ctor_set_usize(v_reuseFailAlloc_83_, 4, v_shift_73_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
else
{
lean_object* v___x_84_; lean_object* v___x_85_; uint8_t v___x_86_; 
v___x_84_ = lean_nat_sub(v_i_69_, v_tailOff_74_);
v___x_85_ = lean_array_get_size(v_tail_71_);
v___x_86_ = lean_nat_dec_lt(v___x_84_, v___x_85_);
if (v___x_86_ == 0)
{
lean_object* v___x_88_; 
lean_dec(v___x_84_);
lean_dec_ref(v_c_67_);
if (v_isShared_77_ == 0)
{
v___x_88_ = v___x_76_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_root_70_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v_tail_71_);
lean_ctor_set(v_reuseFailAlloc_89_, 2, v_size_72_);
lean_ctor_set(v_reuseFailAlloc_89_, 3, v_tailOff_74_);
lean_ctor_set_usize(v_reuseFailAlloc_89_, 4, v_shift_73_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
return v___x_88_;
}
}
else
{
lean_object* v_xs_90_; lean_object* v_v_91_; lean_object* v___x_92_; lean_object* v_xs_x27_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_97_; 
v_xs_90_ = lean_ensure_exclusive_array(v_tail_71_);
v_v_91_ = lean_array_fget_borrowed(v_xs_90_, v___x_84_);
v___x_92_ = lean_box(0);
v_xs_x27_93_ = lean_array_fset_exclusive_no_dec(v_xs_90_, v___x_84_, v___x_92_);
v___x_94_ = l_Lean_PersistentArray_push___redArg(v_v_91_, v_c_67_);
v___x_95_ = lean_array_fset(v_xs_x27_93_, v___x_84_, v___x_94_);
lean_dec(v___x_84_);
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 1, v___x_95_);
v___x_97_ = v___x_76_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_root_70_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v___x_95_);
lean_ctor_set(v_reuseFailAlloc_98_, 2, v_size_72_);
lean_ctor_set(v_reuseFailAlloc_98_, 3, v_tailOff_74_);
lean_ctor_set_usize(v_reuseFailAlloc_98_, 4, v_shift_73_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2___boxed(lean_object* v_c_100_, lean_object* v_t_101_, lean_object* v_i_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2(v_c_100_, v_t_101_, v_i_102_);
lean_dec(v_i_102_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__0(lean_object* v___y_104_, lean_object* v_c_105_, lean_object* v_v_106_, lean_object* v_s_107_){
_start:
{
lean_object* v_structs_108_; lean_object* v_typeIdOf_109_; lean_object* v_exprToStructId_110_; lean_object* v_exprToStructIdEntries_111_; lean_object* v_forbiddenNatModules_112_; lean_object* v_natStructs_113_; lean_object* v_natTypeIdOf_114_; lean_object* v_exprToNatStructId_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v_structs_108_ = lean_ctor_get(v_s_107_, 0);
v_typeIdOf_109_ = lean_ctor_get(v_s_107_, 1);
v_exprToStructId_110_ = lean_ctor_get(v_s_107_, 2);
v_exprToStructIdEntries_111_ = lean_ctor_get(v_s_107_, 3);
v_forbiddenNatModules_112_ = lean_ctor_get(v_s_107_, 4);
v_natStructs_113_ = lean_ctor_get(v_s_107_, 5);
v_natTypeIdOf_114_ = lean_ctor_get(v_s_107_, 6);
v_exprToNatStructId_115_ = lean_ctor_get(v_s_107_, 7);
v___x_116_ = lean_array_get_size(v_structs_108_);
v___x_117_ = lean_nat_dec_lt(v___y_104_, v___x_116_);
if (v___x_117_ == 0)
{
lean_dec_ref(v_c_105_);
return v_s_107_;
}
else
{
lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_179_; 
lean_inc_ref(v_exprToNatStructId_115_);
lean_inc_ref(v_natTypeIdOf_114_);
lean_inc_ref(v_natStructs_113_);
lean_inc_ref(v_forbiddenNatModules_112_);
lean_inc_ref(v_exprToStructIdEntries_111_);
lean_inc_ref(v_exprToStructId_110_);
lean_inc_ref(v_typeIdOf_109_);
lean_inc_ref(v_structs_108_);
v_isSharedCheck_179_ = !lean_is_exclusive(v_s_107_);
if (v_isSharedCheck_179_ == 0)
{
lean_object* v_unused_180_; lean_object* v_unused_181_; lean_object* v_unused_182_; lean_object* v_unused_183_; lean_object* v_unused_184_; lean_object* v_unused_185_; lean_object* v_unused_186_; lean_object* v_unused_187_; 
v_unused_180_ = lean_ctor_get(v_s_107_, 7);
lean_dec(v_unused_180_);
v_unused_181_ = lean_ctor_get(v_s_107_, 6);
lean_dec(v_unused_181_);
v_unused_182_ = lean_ctor_get(v_s_107_, 5);
lean_dec(v_unused_182_);
v_unused_183_ = lean_ctor_get(v_s_107_, 4);
lean_dec(v_unused_183_);
v_unused_184_ = lean_ctor_get(v_s_107_, 3);
lean_dec(v_unused_184_);
v_unused_185_ = lean_ctor_get(v_s_107_, 2);
lean_dec(v_unused_185_);
v_unused_186_ = lean_ctor_get(v_s_107_, 1);
lean_dec(v_unused_186_);
v_unused_187_ = lean_ctor_get(v_s_107_, 0);
lean_dec(v_unused_187_);
v___x_119_ = v_s_107_;
v_isShared_120_ = v_isSharedCheck_179_;
goto v_resetjp_118_;
}
else
{
lean_dec(v_s_107_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_179_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v_v_121_; lean_object* v_id_122_; lean_object* v_ringId_x3f_123_; lean_object* v_type_124_; lean_object* v_u_125_; lean_object* v_intModuleInst_126_; lean_object* v_leInst_x3f_127_; lean_object* v_ltInst_x3f_128_; lean_object* v_lawfulOrderLTInst_x3f_129_; lean_object* v_isPreorderInst_x3f_130_; lean_object* v_orderedAddInst_x3f_131_; lean_object* v_isLinearInst_x3f_132_; lean_object* v_noNatDivInst_x3f_133_; lean_object* v_ringInst_x3f_134_; lean_object* v_commRingInst_x3f_135_; lean_object* v_orderedRingInst_x3f_136_; lean_object* v_fieldInst_x3f_137_; lean_object* v_charInst_x3f_138_; lean_object* v_zero_139_; lean_object* v_ofNatZero_140_; lean_object* v_one_x3f_141_; lean_object* v_leFn_x3f_142_; lean_object* v_ltFn_x3f_143_; lean_object* v_addFn_144_; lean_object* v_zsmulFn_145_; lean_object* v_nsmulFn_146_; lean_object* v_zsmulFn_x3f_147_; lean_object* v_nsmulFn_x3f_148_; lean_object* v_homomulFn_x3f_149_; lean_object* v_subFn_150_; lean_object* v_negFn_151_; lean_object* v_vars_152_; lean_object* v_varMap_153_; lean_object* v_lowers_154_; lean_object* v_uppers_155_; lean_object* v_diseqs_156_; lean_object* v_assignment_157_; uint8_t v_caseSplits_158_; lean_object* v_conflict_x3f_159_; lean_object* v_diseqSplits_160_; lean_object* v_elimEqs_161_; lean_object* v_elimStack_162_; lean_object* v_occurs_163_; lean_object* v_ignored_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_178_; 
v_v_121_ = lean_array_fget(v_structs_108_, v___y_104_);
v_id_122_ = lean_ctor_get(v_v_121_, 0);
v_ringId_x3f_123_ = lean_ctor_get(v_v_121_, 1);
v_type_124_ = lean_ctor_get(v_v_121_, 2);
v_u_125_ = lean_ctor_get(v_v_121_, 3);
v_intModuleInst_126_ = lean_ctor_get(v_v_121_, 4);
v_leInst_x3f_127_ = lean_ctor_get(v_v_121_, 5);
v_ltInst_x3f_128_ = lean_ctor_get(v_v_121_, 6);
v_lawfulOrderLTInst_x3f_129_ = lean_ctor_get(v_v_121_, 7);
v_isPreorderInst_x3f_130_ = lean_ctor_get(v_v_121_, 8);
v_orderedAddInst_x3f_131_ = lean_ctor_get(v_v_121_, 9);
v_isLinearInst_x3f_132_ = lean_ctor_get(v_v_121_, 10);
v_noNatDivInst_x3f_133_ = lean_ctor_get(v_v_121_, 11);
v_ringInst_x3f_134_ = lean_ctor_get(v_v_121_, 12);
v_commRingInst_x3f_135_ = lean_ctor_get(v_v_121_, 13);
v_orderedRingInst_x3f_136_ = lean_ctor_get(v_v_121_, 14);
v_fieldInst_x3f_137_ = lean_ctor_get(v_v_121_, 15);
v_charInst_x3f_138_ = lean_ctor_get(v_v_121_, 16);
v_zero_139_ = lean_ctor_get(v_v_121_, 17);
v_ofNatZero_140_ = lean_ctor_get(v_v_121_, 18);
v_one_x3f_141_ = lean_ctor_get(v_v_121_, 19);
v_leFn_x3f_142_ = lean_ctor_get(v_v_121_, 20);
v_ltFn_x3f_143_ = lean_ctor_get(v_v_121_, 21);
v_addFn_144_ = lean_ctor_get(v_v_121_, 22);
v_zsmulFn_145_ = lean_ctor_get(v_v_121_, 23);
v_nsmulFn_146_ = lean_ctor_get(v_v_121_, 24);
v_zsmulFn_x3f_147_ = lean_ctor_get(v_v_121_, 25);
v_nsmulFn_x3f_148_ = lean_ctor_get(v_v_121_, 26);
v_homomulFn_x3f_149_ = lean_ctor_get(v_v_121_, 27);
v_subFn_150_ = lean_ctor_get(v_v_121_, 28);
v_negFn_151_ = lean_ctor_get(v_v_121_, 29);
v_vars_152_ = lean_ctor_get(v_v_121_, 30);
v_varMap_153_ = lean_ctor_get(v_v_121_, 31);
v_lowers_154_ = lean_ctor_get(v_v_121_, 32);
v_uppers_155_ = lean_ctor_get(v_v_121_, 33);
v_diseqs_156_ = lean_ctor_get(v_v_121_, 34);
v_assignment_157_ = lean_ctor_get(v_v_121_, 35);
v_caseSplits_158_ = lean_ctor_get_uint8(v_v_121_, sizeof(void*)*42);
v_conflict_x3f_159_ = lean_ctor_get(v_v_121_, 36);
v_diseqSplits_160_ = lean_ctor_get(v_v_121_, 37);
v_elimEqs_161_ = lean_ctor_get(v_v_121_, 38);
v_elimStack_162_ = lean_ctor_get(v_v_121_, 39);
v_occurs_163_ = lean_ctor_get(v_v_121_, 40);
v_ignored_164_ = lean_ctor_get(v_v_121_, 41);
v_isSharedCheck_178_ = !lean_is_exclusive(v_v_121_);
if (v_isSharedCheck_178_ == 0)
{
v___x_166_ = v_v_121_;
v_isShared_167_ = v_isSharedCheck_178_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_ignored_164_);
lean_inc(v_occurs_163_);
lean_inc(v_elimStack_162_);
lean_inc(v_elimEqs_161_);
lean_inc(v_diseqSplits_160_);
lean_inc(v_conflict_x3f_159_);
lean_inc(v_assignment_157_);
lean_inc(v_diseqs_156_);
lean_inc(v_uppers_155_);
lean_inc(v_lowers_154_);
lean_inc(v_varMap_153_);
lean_inc(v_vars_152_);
lean_inc(v_negFn_151_);
lean_inc(v_subFn_150_);
lean_inc(v_homomulFn_x3f_149_);
lean_inc(v_nsmulFn_x3f_148_);
lean_inc(v_zsmulFn_x3f_147_);
lean_inc(v_nsmulFn_146_);
lean_inc(v_zsmulFn_145_);
lean_inc(v_addFn_144_);
lean_inc(v_ltFn_x3f_143_);
lean_inc(v_leFn_x3f_142_);
lean_inc(v_one_x3f_141_);
lean_inc(v_ofNatZero_140_);
lean_inc(v_zero_139_);
lean_inc(v_charInst_x3f_138_);
lean_inc(v_fieldInst_x3f_137_);
lean_inc(v_orderedRingInst_x3f_136_);
lean_inc(v_commRingInst_x3f_135_);
lean_inc(v_ringInst_x3f_134_);
lean_inc(v_noNatDivInst_x3f_133_);
lean_inc(v_isLinearInst_x3f_132_);
lean_inc(v_orderedAddInst_x3f_131_);
lean_inc(v_isPreorderInst_x3f_130_);
lean_inc(v_lawfulOrderLTInst_x3f_129_);
lean_inc(v_ltInst_x3f_128_);
lean_inc(v_leInst_x3f_127_);
lean_inc(v_intModuleInst_126_);
lean_inc(v_u_125_);
lean_inc(v_type_124_);
lean_inc(v_ringId_x3f_123_);
lean_inc(v_id_122_);
lean_dec(v_v_121_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_178_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_168_; lean_object* v_xs_x27_169_; lean_object* v___x_170_; lean_object* v___x_172_; 
v___x_168_ = lean_box(0);
v_xs_x27_169_ = lean_array_fset(v_structs_108_, v___y_104_, v___x_168_);
v___x_170_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2(v_c_105_, v_lowers_154_, v_v_106_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 32, v___x_170_);
v___x_172_ = v___x_166_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v_id_122_);
lean_ctor_set(v_reuseFailAlloc_177_, 1, v_ringId_x3f_123_);
lean_ctor_set(v_reuseFailAlloc_177_, 2, v_type_124_);
lean_ctor_set(v_reuseFailAlloc_177_, 3, v_u_125_);
lean_ctor_set(v_reuseFailAlloc_177_, 4, v_intModuleInst_126_);
lean_ctor_set(v_reuseFailAlloc_177_, 5, v_leInst_x3f_127_);
lean_ctor_set(v_reuseFailAlloc_177_, 6, v_ltInst_x3f_128_);
lean_ctor_set(v_reuseFailAlloc_177_, 7, v_lawfulOrderLTInst_x3f_129_);
lean_ctor_set(v_reuseFailAlloc_177_, 8, v_isPreorderInst_x3f_130_);
lean_ctor_set(v_reuseFailAlloc_177_, 9, v_orderedAddInst_x3f_131_);
lean_ctor_set(v_reuseFailAlloc_177_, 10, v_isLinearInst_x3f_132_);
lean_ctor_set(v_reuseFailAlloc_177_, 11, v_noNatDivInst_x3f_133_);
lean_ctor_set(v_reuseFailAlloc_177_, 12, v_ringInst_x3f_134_);
lean_ctor_set(v_reuseFailAlloc_177_, 13, v_commRingInst_x3f_135_);
lean_ctor_set(v_reuseFailAlloc_177_, 14, v_orderedRingInst_x3f_136_);
lean_ctor_set(v_reuseFailAlloc_177_, 15, v_fieldInst_x3f_137_);
lean_ctor_set(v_reuseFailAlloc_177_, 16, v_charInst_x3f_138_);
lean_ctor_set(v_reuseFailAlloc_177_, 17, v_zero_139_);
lean_ctor_set(v_reuseFailAlloc_177_, 18, v_ofNatZero_140_);
lean_ctor_set(v_reuseFailAlloc_177_, 19, v_one_x3f_141_);
lean_ctor_set(v_reuseFailAlloc_177_, 20, v_leFn_x3f_142_);
lean_ctor_set(v_reuseFailAlloc_177_, 21, v_ltFn_x3f_143_);
lean_ctor_set(v_reuseFailAlloc_177_, 22, v_addFn_144_);
lean_ctor_set(v_reuseFailAlloc_177_, 23, v_zsmulFn_145_);
lean_ctor_set(v_reuseFailAlloc_177_, 24, v_nsmulFn_146_);
lean_ctor_set(v_reuseFailAlloc_177_, 25, v_zsmulFn_x3f_147_);
lean_ctor_set(v_reuseFailAlloc_177_, 26, v_nsmulFn_x3f_148_);
lean_ctor_set(v_reuseFailAlloc_177_, 27, v_homomulFn_x3f_149_);
lean_ctor_set(v_reuseFailAlloc_177_, 28, v_subFn_150_);
lean_ctor_set(v_reuseFailAlloc_177_, 29, v_negFn_151_);
lean_ctor_set(v_reuseFailAlloc_177_, 30, v_vars_152_);
lean_ctor_set(v_reuseFailAlloc_177_, 31, v_varMap_153_);
lean_ctor_set(v_reuseFailAlloc_177_, 32, v___x_170_);
lean_ctor_set(v_reuseFailAlloc_177_, 33, v_uppers_155_);
lean_ctor_set(v_reuseFailAlloc_177_, 34, v_diseqs_156_);
lean_ctor_set(v_reuseFailAlloc_177_, 35, v_assignment_157_);
lean_ctor_set(v_reuseFailAlloc_177_, 36, v_conflict_x3f_159_);
lean_ctor_set(v_reuseFailAlloc_177_, 37, v_diseqSplits_160_);
lean_ctor_set(v_reuseFailAlloc_177_, 38, v_elimEqs_161_);
lean_ctor_set(v_reuseFailAlloc_177_, 39, v_elimStack_162_);
lean_ctor_set(v_reuseFailAlloc_177_, 40, v_occurs_163_);
lean_ctor_set(v_reuseFailAlloc_177_, 41, v_ignored_164_);
lean_ctor_set_uint8(v_reuseFailAlloc_177_, sizeof(void*)*42, v_caseSplits_158_);
v___x_172_ = v_reuseFailAlloc_177_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_object* v___x_173_; lean_object* v___x_175_; 
v___x_173_ = lean_array_fset(v_xs_x27_169_, v___y_104_, v___x_172_);
if (v_isShared_120_ == 0)
{
lean_ctor_set(v___x_119_, 0, v___x_173_);
v___x_175_ = v___x_119_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_173_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v_typeIdOf_109_);
lean_ctor_set(v_reuseFailAlloc_176_, 2, v_exprToStructId_110_);
lean_ctor_set(v_reuseFailAlloc_176_, 3, v_exprToStructIdEntries_111_);
lean_ctor_set(v_reuseFailAlloc_176_, 4, v_forbiddenNatModules_112_);
lean_ctor_set(v_reuseFailAlloc_176_, 5, v_natStructs_113_);
lean_ctor_set(v_reuseFailAlloc_176_, 6, v_natTypeIdOf_114_);
lean_ctor_set(v_reuseFailAlloc_176_, 7, v_exprToNatStructId_115_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__0___boxed(lean_object* v___y_188_, lean_object* v_c_189_, lean_object* v_v_190_, lean_object* v_s_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__0(v___y_188_, v_c_189_, v_v_190_, v_s_191_);
lean_dec(v_v_190_);
lean_dec(v___y_188_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__1(lean_object* v___y_193_, lean_object* v_c_194_, lean_object* v_v_195_, lean_object* v_s_196_){
_start:
{
lean_object* v_structs_197_; lean_object* v_typeIdOf_198_; lean_object* v_exprToStructId_199_; lean_object* v_exprToStructIdEntries_200_; lean_object* v_forbiddenNatModules_201_; lean_object* v_natStructs_202_; lean_object* v_natTypeIdOf_203_; lean_object* v_exprToNatStructId_204_; lean_object* v___x_205_; uint8_t v___x_206_; 
v_structs_197_ = lean_ctor_get(v_s_196_, 0);
v_typeIdOf_198_ = lean_ctor_get(v_s_196_, 1);
v_exprToStructId_199_ = lean_ctor_get(v_s_196_, 2);
v_exprToStructIdEntries_200_ = lean_ctor_get(v_s_196_, 3);
v_forbiddenNatModules_201_ = lean_ctor_get(v_s_196_, 4);
v_natStructs_202_ = lean_ctor_get(v_s_196_, 5);
v_natTypeIdOf_203_ = lean_ctor_get(v_s_196_, 6);
v_exprToNatStructId_204_ = lean_ctor_get(v_s_196_, 7);
v___x_205_ = lean_array_get_size(v_structs_197_);
v___x_206_ = lean_nat_dec_lt(v___y_193_, v___x_205_);
if (v___x_206_ == 0)
{
lean_dec_ref(v_c_194_);
return v_s_196_;
}
else
{
lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_268_; 
lean_inc_ref(v_exprToNatStructId_204_);
lean_inc_ref(v_natTypeIdOf_203_);
lean_inc_ref(v_natStructs_202_);
lean_inc_ref(v_forbiddenNatModules_201_);
lean_inc_ref(v_exprToStructIdEntries_200_);
lean_inc_ref(v_exprToStructId_199_);
lean_inc_ref(v_typeIdOf_198_);
lean_inc_ref(v_structs_197_);
v_isSharedCheck_268_ = !lean_is_exclusive(v_s_196_);
if (v_isSharedCheck_268_ == 0)
{
lean_object* v_unused_269_; lean_object* v_unused_270_; lean_object* v_unused_271_; lean_object* v_unused_272_; lean_object* v_unused_273_; lean_object* v_unused_274_; lean_object* v_unused_275_; lean_object* v_unused_276_; 
v_unused_269_ = lean_ctor_get(v_s_196_, 7);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v_s_196_, 6);
lean_dec(v_unused_270_);
v_unused_271_ = lean_ctor_get(v_s_196_, 5);
lean_dec(v_unused_271_);
v_unused_272_ = lean_ctor_get(v_s_196_, 4);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_s_196_, 3);
lean_dec(v_unused_273_);
v_unused_274_ = lean_ctor_get(v_s_196_, 2);
lean_dec(v_unused_274_);
v_unused_275_ = lean_ctor_get(v_s_196_, 1);
lean_dec(v_unused_275_);
v_unused_276_ = lean_ctor_get(v_s_196_, 0);
lean_dec(v_unused_276_);
v___x_208_ = v_s_196_;
v_isShared_209_ = v_isSharedCheck_268_;
goto v_resetjp_207_;
}
else
{
lean_dec(v_s_196_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_268_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v_v_210_; lean_object* v_id_211_; lean_object* v_ringId_x3f_212_; lean_object* v_type_213_; lean_object* v_u_214_; lean_object* v_intModuleInst_215_; lean_object* v_leInst_x3f_216_; lean_object* v_ltInst_x3f_217_; lean_object* v_lawfulOrderLTInst_x3f_218_; lean_object* v_isPreorderInst_x3f_219_; lean_object* v_orderedAddInst_x3f_220_; lean_object* v_isLinearInst_x3f_221_; lean_object* v_noNatDivInst_x3f_222_; lean_object* v_ringInst_x3f_223_; lean_object* v_commRingInst_x3f_224_; lean_object* v_orderedRingInst_x3f_225_; lean_object* v_fieldInst_x3f_226_; lean_object* v_charInst_x3f_227_; lean_object* v_zero_228_; lean_object* v_ofNatZero_229_; lean_object* v_one_x3f_230_; lean_object* v_leFn_x3f_231_; lean_object* v_ltFn_x3f_232_; lean_object* v_addFn_233_; lean_object* v_zsmulFn_234_; lean_object* v_nsmulFn_235_; lean_object* v_zsmulFn_x3f_236_; lean_object* v_nsmulFn_x3f_237_; lean_object* v_homomulFn_x3f_238_; lean_object* v_subFn_239_; lean_object* v_negFn_240_; lean_object* v_vars_241_; lean_object* v_varMap_242_; lean_object* v_lowers_243_; lean_object* v_uppers_244_; lean_object* v_diseqs_245_; lean_object* v_assignment_246_; uint8_t v_caseSplits_247_; lean_object* v_conflict_x3f_248_; lean_object* v_diseqSplits_249_; lean_object* v_elimEqs_250_; lean_object* v_elimStack_251_; lean_object* v_occurs_252_; lean_object* v_ignored_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_267_; 
v_v_210_ = lean_array_fget(v_structs_197_, v___y_193_);
v_id_211_ = lean_ctor_get(v_v_210_, 0);
v_ringId_x3f_212_ = lean_ctor_get(v_v_210_, 1);
v_type_213_ = lean_ctor_get(v_v_210_, 2);
v_u_214_ = lean_ctor_get(v_v_210_, 3);
v_intModuleInst_215_ = lean_ctor_get(v_v_210_, 4);
v_leInst_x3f_216_ = lean_ctor_get(v_v_210_, 5);
v_ltInst_x3f_217_ = lean_ctor_get(v_v_210_, 6);
v_lawfulOrderLTInst_x3f_218_ = lean_ctor_get(v_v_210_, 7);
v_isPreorderInst_x3f_219_ = lean_ctor_get(v_v_210_, 8);
v_orderedAddInst_x3f_220_ = lean_ctor_get(v_v_210_, 9);
v_isLinearInst_x3f_221_ = lean_ctor_get(v_v_210_, 10);
v_noNatDivInst_x3f_222_ = lean_ctor_get(v_v_210_, 11);
v_ringInst_x3f_223_ = lean_ctor_get(v_v_210_, 12);
v_commRingInst_x3f_224_ = lean_ctor_get(v_v_210_, 13);
v_orderedRingInst_x3f_225_ = lean_ctor_get(v_v_210_, 14);
v_fieldInst_x3f_226_ = lean_ctor_get(v_v_210_, 15);
v_charInst_x3f_227_ = lean_ctor_get(v_v_210_, 16);
v_zero_228_ = lean_ctor_get(v_v_210_, 17);
v_ofNatZero_229_ = lean_ctor_get(v_v_210_, 18);
v_one_x3f_230_ = lean_ctor_get(v_v_210_, 19);
v_leFn_x3f_231_ = lean_ctor_get(v_v_210_, 20);
v_ltFn_x3f_232_ = lean_ctor_get(v_v_210_, 21);
v_addFn_233_ = lean_ctor_get(v_v_210_, 22);
v_zsmulFn_234_ = lean_ctor_get(v_v_210_, 23);
v_nsmulFn_235_ = lean_ctor_get(v_v_210_, 24);
v_zsmulFn_x3f_236_ = lean_ctor_get(v_v_210_, 25);
v_nsmulFn_x3f_237_ = lean_ctor_get(v_v_210_, 26);
v_homomulFn_x3f_238_ = lean_ctor_get(v_v_210_, 27);
v_subFn_239_ = lean_ctor_get(v_v_210_, 28);
v_negFn_240_ = lean_ctor_get(v_v_210_, 29);
v_vars_241_ = lean_ctor_get(v_v_210_, 30);
v_varMap_242_ = lean_ctor_get(v_v_210_, 31);
v_lowers_243_ = lean_ctor_get(v_v_210_, 32);
v_uppers_244_ = lean_ctor_get(v_v_210_, 33);
v_diseqs_245_ = lean_ctor_get(v_v_210_, 34);
v_assignment_246_ = lean_ctor_get(v_v_210_, 35);
v_caseSplits_247_ = lean_ctor_get_uint8(v_v_210_, sizeof(void*)*42);
v_conflict_x3f_248_ = lean_ctor_get(v_v_210_, 36);
v_diseqSplits_249_ = lean_ctor_get(v_v_210_, 37);
v_elimEqs_250_ = lean_ctor_get(v_v_210_, 38);
v_elimStack_251_ = lean_ctor_get(v_v_210_, 39);
v_occurs_252_ = lean_ctor_get(v_v_210_, 40);
v_ignored_253_ = lean_ctor_get(v_v_210_, 41);
v_isSharedCheck_267_ = !lean_is_exclusive(v_v_210_);
if (v_isSharedCheck_267_ == 0)
{
v___x_255_ = v_v_210_;
v_isShared_256_ = v_isSharedCheck_267_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_ignored_253_);
lean_inc(v_occurs_252_);
lean_inc(v_elimStack_251_);
lean_inc(v_elimEqs_250_);
lean_inc(v_diseqSplits_249_);
lean_inc(v_conflict_x3f_248_);
lean_inc(v_assignment_246_);
lean_inc(v_diseqs_245_);
lean_inc(v_uppers_244_);
lean_inc(v_lowers_243_);
lean_inc(v_varMap_242_);
lean_inc(v_vars_241_);
lean_inc(v_negFn_240_);
lean_inc(v_subFn_239_);
lean_inc(v_homomulFn_x3f_238_);
lean_inc(v_nsmulFn_x3f_237_);
lean_inc(v_zsmulFn_x3f_236_);
lean_inc(v_nsmulFn_235_);
lean_inc(v_zsmulFn_234_);
lean_inc(v_addFn_233_);
lean_inc(v_ltFn_x3f_232_);
lean_inc(v_leFn_x3f_231_);
lean_inc(v_one_x3f_230_);
lean_inc(v_ofNatZero_229_);
lean_inc(v_zero_228_);
lean_inc(v_charInst_x3f_227_);
lean_inc(v_fieldInst_x3f_226_);
lean_inc(v_orderedRingInst_x3f_225_);
lean_inc(v_commRingInst_x3f_224_);
lean_inc(v_ringInst_x3f_223_);
lean_inc(v_noNatDivInst_x3f_222_);
lean_inc(v_isLinearInst_x3f_221_);
lean_inc(v_orderedAddInst_x3f_220_);
lean_inc(v_isPreorderInst_x3f_219_);
lean_inc(v_lawfulOrderLTInst_x3f_218_);
lean_inc(v_ltInst_x3f_217_);
lean_inc(v_leInst_x3f_216_);
lean_inc(v_intModuleInst_215_);
lean_inc(v_u_214_);
lean_inc(v_type_213_);
lean_inc(v_ringId_x3f_212_);
lean_inc(v_id_211_);
lean_dec(v_v_210_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_267_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v___x_257_; lean_object* v_xs_x27_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
v___x_257_ = lean_box(0);
v_xs_x27_258_ = lean_array_fset(v_structs_197_, v___y_193_, v___x_257_);
v___x_259_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__2(v_c_194_, v_uppers_244_, v_v_195_);
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 33, v___x_259_);
v___x_261_ = v___x_255_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_id_211_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v_ringId_x3f_212_);
lean_ctor_set(v_reuseFailAlloc_266_, 2, v_type_213_);
lean_ctor_set(v_reuseFailAlloc_266_, 3, v_u_214_);
lean_ctor_set(v_reuseFailAlloc_266_, 4, v_intModuleInst_215_);
lean_ctor_set(v_reuseFailAlloc_266_, 5, v_leInst_x3f_216_);
lean_ctor_set(v_reuseFailAlloc_266_, 6, v_ltInst_x3f_217_);
lean_ctor_set(v_reuseFailAlloc_266_, 7, v_lawfulOrderLTInst_x3f_218_);
lean_ctor_set(v_reuseFailAlloc_266_, 8, v_isPreorderInst_x3f_219_);
lean_ctor_set(v_reuseFailAlloc_266_, 9, v_orderedAddInst_x3f_220_);
lean_ctor_set(v_reuseFailAlloc_266_, 10, v_isLinearInst_x3f_221_);
lean_ctor_set(v_reuseFailAlloc_266_, 11, v_noNatDivInst_x3f_222_);
lean_ctor_set(v_reuseFailAlloc_266_, 12, v_ringInst_x3f_223_);
lean_ctor_set(v_reuseFailAlloc_266_, 13, v_commRingInst_x3f_224_);
lean_ctor_set(v_reuseFailAlloc_266_, 14, v_orderedRingInst_x3f_225_);
lean_ctor_set(v_reuseFailAlloc_266_, 15, v_fieldInst_x3f_226_);
lean_ctor_set(v_reuseFailAlloc_266_, 16, v_charInst_x3f_227_);
lean_ctor_set(v_reuseFailAlloc_266_, 17, v_zero_228_);
lean_ctor_set(v_reuseFailAlloc_266_, 18, v_ofNatZero_229_);
lean_ctor_set(v_reuseFailAlloc_266_, 19, v_one_x3f_230_);
lean_ctor_set(v_reuseFailAlloc_266_, 20, v_leFn_x3f_231_);
lean_ctor_set(v_reuseFailAlloc_266_, 21, v_ltFn_x3f_232_);
lean_ctor_set(v_reuseFailAlloc_266_, 22, v_addFn_233_);
lean_ctor_set(v_reuseFailAlloc_266_, 23, v_zsmulFn_234_);
lean_ctor_set(v_reuseFailAlloc_266_, 24, v_nsmulFn_235_);
lean_ctor_set(v_reuseFailAlloc_266_, 25, v_zsmulFn_x3f_236_);
lean_ctor_set(v_reuseFailAlloc_266_, 26, v_nsmulFn_x3f_237_);
lean_ctor_set(v_reuseFailAlloc_266_, 27, v_homomulFn_x3f_238_);
lean_ctor_set(v_reuseFailAlloc_266_, 28, v_subFn_239_);
lean_ctor_set(v_reuseFailAlloc_266_, 29, v_negFn_240_);
lean_ctor_set(v_reuseFailAlloc_266_, 30, v_vars_241_);
lean_ctor_set(v_reuseFailAlloc_266_, 31, v_varMap_242_);
lean_ctor_set(v_reuseFailAlloc_266_, 32, v_lowers_243_);
lean_ctor_set(v_reuseFailAlloc_266_, 33, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_266_, 34, v_diseqs_245_);
lean_ctor_set(v_reuseFailAlloc_266_, 35, v_assignment_246_);
lean_ctor_set(v_reuseFailAlloc_266_, 36, v_conflict_x3f_248_);
lean_ctor_set(v_reuseFailAlloc_266_, 37, v_diseqSplits_249_);
lean_ctor_set(v_reuseFailAlloc_266_, 38, v_elimEqs_250_);
lean_ctor_set(v_reuseFailAlloc_266_, 39, v_elimStack_251_);
lean_ctor_set(v_reuseFailAlloc_266_, 40, v_occurs_252_);
lean_ctor_set(v_reuseFailAlloc_266_, 41, v_ignored_253_);
lean_ctor_set_uint8(v_reuseFailAlloc_266_, sizeof(void*)*42, v_caseSplits_247_);
v___x_261_ = v_reuseFailAlloc_266_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_262_; lean_object* v___x_264_; 
v___x_262_ = lean_array_fset(v_xs_x27_258_, v___y_193_, v___x_261_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 0, v___x_262_);
v___x_264_ = v___x_208_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_262_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_typeIdOf_198_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_exprToStructId_199_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_exprToStructIdEntries_200_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v_forbiddenNatModules_201_);
lean_ctor_set(v_reuseFailAlloc_265_, 5, v_natStructs_202_);
lean_ctor_set(v_reuseFailAlloc_265_, 6, v_natTypeIdOf_203_);
lean_ctor_set(v_reuseFailAlloc_265_, 7, v_exprToNatStructId_204_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__1___boxed(lean_object* v___y_277_, lean_object* v_c_278_, lean_object* v_v_279_, lean_object* v_s_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__1(v___y_277_, v_c_278_, v_v_279_, v_s_280_);
lean_dec(v_v_279_);
lean_dec(v___y_277_);
return v_res_281_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_unsigned_to_nat(1u);
v___x_283_ = lean_nat_to_int(v___x_282_);
return v___x_283_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(lean_object* v_k_284_, lean_object* v_x_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_298_ = l_Lean_instInhabitedExpr;
v___x_299_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0);
v___x_300_ = lean_int_dec_eq(v_k_284_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___y_301_; uint8_t v___y_302_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
v___y_301_ = _res.v0;
v___y_302_ = _res.v1;
}
if (v___y_302_ == 0)
{
lean_object* v___y_303_; uint8_t v___y_304_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
lean_object* v_vars_305_; lean_object* v_zsmulFn_306_; lean_object* v_size_307_; lean_object* v___x_308_; lean_object* v___y_310_; uint8_t v___x_313_; 
v_vars_305_ = lean_ctor_get(v___y_303_, 30);
lean_inc_ref(v_vars_305_);
lean_dec(v___y_303_);
v_zsmulFn_306_ = lean_ctor_get(v___y_301_, 23);
lean_inc_ref(v_zsmulFn_306_);
lean_dec(v___y_301_);
v_size_307_ = lean_ctor_get(v_vars_305_, 2);
v___x_308_ = l_Lean_mkIntLit(v_k_284_);
v___x_313_ = lean_nat_dec_lt(v_x_285_, v_size_307_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; 
lean_dec_ref(v_vars_305_);
v___x_314_ = l_outOfBounds___redArg(v___x_298_);
v___y_310_ = v___x_314_;
goto v___jp_309_;
}
else
{
lean_object* v___x_315_; 
v___x_315_ = l_Lean_PersistentArray_get_x21___redArg(v___x_298_, v_vars_305_, v_x_285_);
lean_dec_ref(v_vars_305_);
v___y_310_ = v___x_315_;
goto v___jp_309_;
}
v___jp_309_:
{
lean_object* v___x_311_; uint8_t v_tag_312_; 
v___x_311_ = l_Lean_mkAppB(v_zsmulFn_306_, v___x_308_, v___y_310_);
v_tag_312_ = 0;
struct lean_results_1 _res = {v___x_311_, v_tag_312_};
return _res;
}
}
else
{
uint8_t v_tag_316_; 
lean_dec(v___y_301_);
v_tag_316_ = 1;
struct lean_results_1 _res = {v___y_303_, v_tag_316_};
return _res;
}
}
else
{
uint8_t v_tag_317_; 
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_301_, v_tag_317_};
return _res;
}
}
else
{
lean_object* v___y_318_; uint8_t v___y_319_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
lean_object* v_vars_320_; lean_object* v_size_321_; uint8_t v___x_322_; 
v_vars_320_ = lean_ctor_get(v___y_318_, 30);
lean_inc_ref(v_vars_320_);
lean_dec(v___y_318_);
v_size_321_ = lean_ctor_get(v_vars_320_, 2);
v___x_322_ = lean_nat_dec_lt(v_x_285_, v_size_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; uint8_t v_tag_324_; 
lean_dec_ref(v_vars_320_);
v___x_323_ = l_outOfBounds___redArg(v___x_298_);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
else
{
lean_object* v___x_325_; uint8_t v_tag_326_; 
v___x_325_ = l_Lean_PersistentArray_get_x21___redArg(v___x_298_, v_vars_320_, v_x_285_);
lean_dec_ref(v_vars_320_);
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
}
else
{
uint8_t v_tag_327_; 
v_tag_327_ = 1;
struct lean_results_1 _res = {v___y_318_, v_tag_327_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___boxed(lean_object* v_k_328_, lean_object* v_x_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(v_k_328_, v_x_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec(v___y_340_);
lean_dec_ref(v___y_339_);
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec(v___y_331_);
lean_dec(v___y_330_);
lean_dec(v_x_329_);
lean_dec(v_k_328_);
return v_res_342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(lean_object* v_p_343_, lean_object* v_acc_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
if (!lean_is_scalar(v_p_343_))
{
lean_object* v_k_358_; lean_object* v_v_359_; lean_object* v_p_360_; lean_object* v___y_361_; uint8_t v___y_362_; 
v_k_358_ = lean_ctor_get(v_p_343_, 0);
v_v_359_ = lean_ctor_get(v_p_343_, 1);
v_p_360_ = lean_ctor_get(v_p_343_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
if (v___y_362_ == 0)
{
lean_object* v___y_363_; uint8_t v___y_364_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(v_k_358_, v_v_359_, v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v___y_363_ = _res.v0;
v___y_364_ = _res.v1;
}
if (v___y_364_ == 0)
{
lean_object* v_addFn_365_; lean_object* v___x_366_; 
v_addFn_365_ = lean_ctor_get(v___y_361_, 22);
lean_inc_ref(v_addFn_365_);
lean_dec(v___y_361_);
v___x_366_ = l_Lean_mkAppB(v_addFn_365_, v_acc_344_, v___y_363_);
v_p_343_ = v_p_360_;
v_acc_344_ = v___x_366_;
goto _start;
}
else
{
lean_dec(v___y_361_);
lean_dec_ref(v_acc_344_);
struct lean_results_1 _res = {v___y_363_, v___y_364_};
return _res;
}
}
else
{
uint8_t v_tag_369_; 
lean_dec_ref(v_acc_344_);
v_tag_369_ = 1;
struct lean_results_1 _res = {v___y_361_, v_tag_369_};
return _res;
}
}
else
{
uint8_t v_tag_357_; 
v_tag_357_ = 0;
struct lean_results_1 _res = {v_acc_344_, v_tag_357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8___boxed(lean_object* v_p_370_, lean_object* v_acc_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(v_p_370_, v_acc_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec(v___y_374_);
lean_dec(v___y_373_);
lean_dec(v___y_372_);
lean_dec(v_p_370_);
return v_res_384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(lean_object* v_p_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
if (!lean_is_scalar(v_p_385_))
{
lean_object* v_k_403_; lean_object* v_v_404_; lean_object* v_p_405_; lean_object* v___y_406_; uint8_t v___y_407_; 
v_k_403_ = lean_ctor_get(v_p_385_, 0);
v_v_404_ = lean_ctor_get(v_p_385_, 1);
v_p_405_ = lean_ctor_get(v_p_385_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(v_k_403_, v_v_404_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
v___y_406_ = _res.v0;
v___y_407_ = _res.v1;
}
if (v___y_407_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(v_p_405_, v___y_406_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
}
else
{
struct lean_results_1 _res = {v___y_406_, v___y_407_};
return _res;
}
}
else
{
lean_object* v___y_398_; uint8_t v___y_399_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
v___y_398_ = _res.v0;
v___y_399_ = _res.v1;
}
if (v___y_399_ == 0)
{
lean_object* v_zero_400_; uint8_t v_tag_401_; 
v_zero_400_ = lean_ctor_get(v___y_398_, 17);
lean_inc_ref(v_zero_400_);
lean_dec(v___y_398_);
v_tag_401_ = 0;
struct lean_results_1 _res = {v_zero_400_, v_tag_401_};
return _res;
}
else
{
uint8_t v_tag_402_; 
v_tag_402_ = 1;
struct lean_results_1 _res = {v___y_398_, v_tag_402_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2___boxed(lean_object* v_p_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(v_p_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
lean_dec(v___y_412_);
lean_dec(v___y_411_);
lean_dec(v_p_410_);
return v_res_423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(lean_object* v_msgData_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_){
_start:
{
lean_object* v___x_430_; lean_object* v_env_431_; uint8_t v___x_432_; lean_object* v_env_433_; lean_object* v___x_434_; lean_object* v_toCold_435_; lean_object* v_mctx_436_; lean_object* v_lctx_437_; lean_object* v_options_438_; lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v_tag_441_; 
v___x_430_ = lean_st_ref_get(v___y_428_);
v_env_431_ = lean_ctor_get(v___x_430_, 0);
lean_inc_ref(v_env_431_);
lean_dec(v___x_430_);
v___x_432_ = 0;
v_env_433_ = l_Lean_Environment_setRecordingDeps(v_env_431_, v___x_432_);
v___x_434_ = lean_st_ref_get(v___y_426_);
v_toCold_435_ = lean_ctor_get(v___y_427_, 0);
v_mctx_436_ = lean_ctor_get(v___x_434_, 0);
lean_inc_ref(v_mctx_436_);
lean_dec(v___x_434_);
v_lctx_437_ = lean_ctor_get(v___y_425_, 2);
v_options_438_ = lean_ctor_get(v_toCold_435_, 2);
lean_inc_ref(v_options_438_);
lean_inc_ref(v_lctx_437_);
v___x_439_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_439_, 0, v_env_433_);
lean_ctor_set(v___x_439_, 1, v_mctx_436_);
lean_ctor_set(v___x_439_, 2, v_lctx_437_);
lean_ctor_set(v___x_439_, 3, v_options_438_);
v___x_440_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set(v___x_440_, 1, v_msgData_424_);
v_tag_441_ = 0;
struct lean_results_1 _res = {v___x_440_, v_tag_441_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2___boxed(lean_object* v_msgData_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
lean_object* v_res_448_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(v_msgData_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
v_res_448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_448_, 0, _res.v0);
}
lean_dec(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v___y_444_);
lean_dec_ref(v___y_443_);
return v_res_448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_msg_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_ref_455_; lean_object* v___y_456_; uint8_t v___y_457_; lean_object* v___x_458_; uint8_t v_tag_459_; 
v_ref_455_ = lean_ctor_get(v___y_452_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(v_msg_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
lean_inc(v_ref_455_);
v___x_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_458_, 0, v_ref_455_);
lean_ctor_set(v___x_458_, 1, v___y_456_);
v_tag_459_ = 1;
struct lean_results_1 _res = {v___x_458_, v_tag_459_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_msg_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
lean_object* v_res_466_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v_msg_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
v_res_466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_466_, 0, _res.v0);
}
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
return v_res_466_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1(void){
_start:
{
lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_468_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0));
v___x_469_ = l_Lean_stringToMessageData(v___x_468_);
return v___x_469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v___y_482_; uint8_t v___y_483_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
lean_object* v_ltFn_x3f_484_; 
v_ltFn_x3f_484_ = lean_ctor_get(v___y_482_, 21);
lean_inc(v_ltFn_x3f_484_);
lean_dec(v___y_482_);
if (lean_obj_tag(v_ltFn_x3f_484_) == 1)
{
lean_object* v_val_485_; uint8_t v_tag_486_; 
v_val_485_ = lean_ctor_get(v_ltFn_x3f_484_, 0);
lean_inc(v_val_485_);
lean_dec_ref_known(v_ltFn_x3f_484_, 1);
v_tag_486_ = 0;
struct lean_results_1 _res = {v_val_485_, v_tag_486_};
return _res;
}
else
{
lean_object* v___x_487_; 
lean_dec(v_ltFn_x3f_484_);
v___x_487_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v___x_487_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
}
}
else
{
uint8_t v_tag_490_; 
v_tag_490_ = 1;
struct lean_results_1 _res = {v___y_482_, v_tag_490_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___boxed(lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v_res_503_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
v_res_503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_503_, 0, _res.v0);
}
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec(v___y_492_);
lean_dec(v___y_491_);
return v_res_503_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0));
v___x_506_ = l_Lean_stringToMessageData(v___x_505_);
return v___x_506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_){
_start:
{
lean_object* v___y_519_; uint8_t v___y_520_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
lean_object* v_leFn_x3f_521_; 
v_leFn_x3f_521_ = lean_ctor_get(v___y_519_, 20);
lean_inc(v_leFn_x3f_521_);
lean_dec(v___y_519_);
if (lean_obj_tag(v_leFn_x3f_521_) == 1)
{
lean_object* v_val_522_; uint8_t v_tag_523_; 
v_val_522_ = lean_ctor_get(v_leFn_x3f_521_, 0);
lean_inc(v_val_522_);
lean_dec_ref_known(v_leFn_x3f_521_, 1);
v_tag_523_ = 0;
struct lean_results_1 _res = {v_val_522_, v_tag_523_};
return _res;
}
else
{
lean_object* v___x_524_; 
lean_dec(v_leFn_x3f_521_);
v___x_524_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v___x_524_, v___y_514_, v___y_515_, v___y_516_, v___y_517_);
}
}
else
{
uint8_t v_tag_527_; 
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___boxed(lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
lean_object* v_res_540_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec(v___y_530_);
lean_dec(v___y_529_);
lean_dec(v___y_528_);
return v_res_540_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(lean_object* v_p_541_, uint8_t v_strict_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
if (v_strict_542_ == 0)
{
lean_object* v___y_555_; uint8_t v___y_556_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
if (v___y_556_ == 0)
{
lean_object* v___y_557_; uint8_t v___y_558_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(v_p_541_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_557_ = _res.v0;
v___y_558_ = _res.v1;
}
if (v___y_558_ == 0)
{
lean_object* v___y_559_; uint8_t v___y_560_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_559_ = _res.v0;
v___y_560_ = _res.v1;
}
if (v___y_560_ == 0)
{
lean_object* v_ofNatZero_561_; lean_object* v___x_562_; uint8_t v_tag_563_; 
v_ofNatZero_561_ = lean_ctor_get(v___y_559_, 18);
lean_inc_ref(v_ofNatZero_561_);
lean_dec(v___y_559_);
v___x_562_ = l_Lean_mkAppB(v___y_555_, v___y_557_, v_ofNatZero_561_);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
else
{
uint8_t v_tag_564_; 
lean_dec(v___y_557_);
lean_dec(v___y_555_);
v_tag_564_ = 1;
struct lean_results_1 _res = {v___y_559_, v_tag_564_};
return _res;
}
}
else
{
lean_dec(v___y_555_);
struct lean_results_1 _res = {v___y_557_, v___y_558_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_555_, v___y_556_};
return _res;
}
}
else
{
lean_object* v___y_565_; uint8_t v___y_566_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v___y_567_; uint8_t v___y_568_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(v_p_541_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
lean_object* v___y_569_; uint8_t v___y_570_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
lean_object* v_ofNatZero_571_; lean_object* v___x_572_; uint8_t v_tag_573_; 
v_ofNatZero_571_ = lean_ctor_get(v___y_569_, 18);
lean_inc_ref(v_ofNatZero_571_);
lean_dec(v___y_569_);
v___x_572_ = l_Lean_mkAppB(v___y_565_, v___y_567_, v_ofNatZero_571_);
v_tag_573_ = 0;
struct lean_results_1 _res = {v___x_572_, v_tag_573_};
return _res;
}
else
{
uint8_t v_tag_574_; 
lean_dec(v___y_567_);
lean_dec(v___y_565_);
v_tag_574_ = 1;
struct lean_results_1 _res = {v___y_569_, v_tag_574_};
return _res;
}
}
else
{
lean_dec(v___y_565_);
struct lean_results_1 _res = {v___y_567_, v___y_568_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_565_, v___y_566_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0___boxed(lean_object* v_p_575_, lean_object* v_strict_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
uint8_t v_strict_boxed_589_; lean_object* v_res_590_; 
v_strict_boxed_589_ = lean_unbox(v_strict_576_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(v_p_575_, v_strict_boxed_589_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec(v___y_578_);
lean_dec(v___y_577_);
lean_dec(v_p_575_);
return v_res_590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(lean_object* v_c_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_p_604_; uint8_t v_strict_605_; 
v_p_604_ = lean_ctor_get(v_c_591_, 0);
v_strict_605_ = lean_ctor_get_uint8(v_c_591_, sizeof(void*)*2);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(v_p_604_, v_strict_605_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0___boxed(lean_object* v_c_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v_res_621_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
v_res_621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_621_, 0, _res.v0);
}
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v_c_608_);
return v_res_621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(lean_object* v_cls_625_, lean_object* v_msg_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_){
_start:
{
lean_object* v_ref_632_; lean_object* v___y_633_; uint8_t v___y_634_; lean_object* v___x_635_; lean_object* v_traceState_636_; lean_object* v_env_637_; lean_object* v_nextMacroScope_638_; lean_object* v_ngen_639_; lean_object* v_auxDeclNGen_640_; lean_object* v_cache_641_; lean_object* v_recordedDeps_642_; lean_object* v_messages_643_; lean_object* v_infoState_644_; lean_object* v_snapshotTasks_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_673_; 
v_ref_632_ = lean_ctor_get(v___y_629_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(v_msg_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
v___y_633_ = _res.v0;
v___y_634_ = _res.v1;
}
v___x_635_ = lean_st_ref_take(v___y_630_);
v_traceState_636_ = lean_ctor_get(v___x_635_, 4);
v_env_637_ = lean_ctor_get(v___x_635_, 0);
v_nextMacroScope_638_ = lean_ctor_get(v___x_635_, 1);
v_ngen_639_ = lean_ctor_get(v___x_635_, 2);
v_auxDeclNGen_640_ = lean_ctor_get(v___x_635_, 3);
v_cache_641_ = lean_ctor_get(v___x_635_, 5);
v_recordedDeps_642_ = lean_ctor_get(v___x_635_, 6);
v_messages_643_ = lean_ctor_get(v___x_635_, 7);
v_infoState_644_ = lean_ctor_get(v___x_635_, 8);
v_snapshotTasks_645_ = lean_ctor_get(v___x_635_, 9);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_635_);
if (v_isSharedCheck_673_ == 0)
{
v___x_647_ = v___x_635_;
v_isShared_648_ = v_isSharedCheck_673_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_snapshotTasks_645_);
lean_inc(v_infoState_644_);
lean_inc(v_messages_643_);
lean_inc(v_recordedDeps_642_);
lean_inc(v_cache_641_);
lean_inc(v_traceState_636_);
lean_inc(v_auxDeclNGen_640_);
lean_inc(v_ngen_639_);
lean_inc(v_nextMacroScope_638_);
lean_inc(v_env_637_);
lean_dec(v___x_635_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_673_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
uint64_t v_tid_649_; lean_object* v_traces_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_672_; 
v_tid_649_ = lean_ctor_get_uint64(v_traceState_636_, sizeof(void*)*1);
v_traces_650_ = lean_ctor_get(v_traceState_636_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v_traceState_636_);
if (v_isSharedCheck_672_ == 0)
{
v___x_652_ = v_traceState_636_;
v_isShared_653_ = v_isSharedCheck_672_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_traces_650_);
lean_dec(v_traceState_636_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_672_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_654_; lean_object* v___x_655_; double v___x_656_; uint8_t v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_665_; 
v___x_654_ = lean_box(0);
v___x_655_ = lean_box(0);
v___x_656_ = lean_float_of_bits(0ULL);
v___x_657_ = 0;
v___x_658_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0));
v___x_659_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_659_, 0, v_cls_625_);
lean_ctor_set(v___x_659_, 1, v___x_655_);
lean_ctor_set(v___x_659_, 2, v___x_658_);
lean_ctor_set_float(v___x_659_, sizeof(void*)*3, v___x_656_);
lean_ctor_set_float(v___x_659_, sizeof(void*)*3 + 8, v___x_656_);
lean_ctor_set_uint8(v___x_659_, sizeof(void*)*3 + 16, v___x_657_);
v___x_660_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1));
v___x_661_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_661_, 0, v___x_659_);
lean_ctor_set(v___x_661_, 1, v___y_633_);
lean_ctor_set(v___x_661_, 2, v___x_660_);
lean_inc(v_ref_632_);
v___x_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_662_, 0, v_ref_632_);
lean_ctor_set(v___x_662_, 1, v___x_661_);
v___x_663_ = l_Lean_PersistentArray_push___redArg(v_traces_650_, v___x_662_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 0, v___x_663_);
v___x_665_ = v___x_652_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v___x_663_);
lean_ctor_set_uint64(v_reuseFailAlloc_671_, sizeof(void*)*1, v_tid_649_);
v___x_665_ = v_reuseFailAlloc_671_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
lean_object* v___x_667_; 
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 4, v___x_665_);
v___x_667_ = v___x_647_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_env_637_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_nextMacroScope_638_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v_ngen_639_);
lean_ctor_set(v_reuseFailAlloc_670_, 3, v_auxDeclNGen_640_);
lean_ctor_set(v_reuseFailAlloc_670_, 4, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_670_, 5, v_cache_641_);
lean_ctor_set(v_reuseFailAlloc_670_, 6, v_recordedDeps_642_);
lean_ctor_set(v_reuseFailAlloc_670_, 7, v_messages_643_);
lean_ctor_set(v_reuseFailAlloc_670_, 8, v_infoState_644_);
lean_ctor_set(v_reuseFailAlloc_670_, 9, v_snapshotTasks_645_);
v___x_667_ = v_reuseFailAlloc_670_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
lean_object* v___x_668_; uint8_t v_tag_669_; 
v___x_668_ = lean_st_ref_put(v___y_630_, v___x_667_);
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_654_, v_tag_669_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___boxed(lean_object* v_cls_674_, lean_object* v_msg_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v_cls_674_, v_msg_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
return v_res_681_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0(void){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_682_ = lean_unsigned_to_nat(0u);
v___x_683_ = lean_nat_to_int(v___x_682_);
return v___x_683_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_695_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5));
v___x_696_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_697_ = l_Lean_Name_append(v___x_696_, v___x_695_);
return v___x_697_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11(void){
_start:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_703_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10));
v___x_704_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_705_ = l_Lean_Name_append(v___x_704_, v___x_703_);
return v___x_705_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14(void){
_start:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_712_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13));
v___x_713_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_714_ = l_Lean_Name_append(v___x_713_, v___x_712_);
return v___x_714_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16(void){
_start:
{
lean_object* v_cls_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v_cls_719_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15));
v___x_720_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_721_ = l_Lean_Name_append(v___x_720_, v_cls_719_);
return v___x_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(lean_object* v_c_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_){
_start:
{
lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v_toCold_804_; lean_object* v_options_805_; lean_object* v_inheritedTraceOptions_806_; uint8_t v_hasTrace_807_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; 
v_toCold_804_ = lean_ctor_get(v_a_732_, 0);
v_options_805_ = lean_ctor_get(v_toCold_804_, 2);
v_inheritedTraceOptions_806_ = lean_ctor_get(v_toCold_804_, 11);
v_hasTrace_807_ = lean_ctor_get_uint8(v_options_805_, sizeof(void*)*1);
if (v_hasTrace_807_ == 0)
{
v___y_809_ = v_a_723_;
v___y_810_ = v_a_724_;
v___y_811_ = v_a_725_;
v___y_812_ = v_a_726_;
v___y_813_ = v_a_727_;
v___y_814_ = v_a_728_;
v___y_815_ = v_a_729_;
v___y_816_ = v_a_730_;
v___y_817_ = v_a_731_;
v___y_818_ = v_a_732_;
v___y_819_ = v_a_733_;
goto v___jp_808_;
}
else
{
lean_object* v_cls_865_; lean_object* v___x_866_; uint8_t v___x_867_; 
v_cls_865_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15));
v___x_866_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16);
v___x_867_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_806_, v_options_805_, v___x_866_);
if (v___x_867_ == 0)
{
v___y_809_ = v_a_723_;
v___y_810_ = v_a_724_;
v___y_811_ = v_a_725_;
v___y_812_ = v_a_726_;
v___y_813_ = v_a_727_;
v___y_814_ = v_a_728_;
v___y_815_ = v_a_729_;
v___y_816_ = v_a_730_;
v___y_817_ = v_a_731_;
v___y_818_ = v_a_732_;
v___y_819_ = v_a_733_;
goto v___jp_808_;
}
else
{
lean_object* v___y_868_; uint8_t v___y_869_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
lean_object* v___x_870_; lean_object* v___y_871_; uint8_t v___y_872_; 
v___x_870_ = l_Lean_MessageData_ofExpr(v___y_868_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v_cls_865_, v___x_870_, v_a_730_, v_a_731_, v_a_732_, v_a_733_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
if (v___y_872_ == 0)
{
lean_dec(v___y_871_);
v___y_809_ = v_a_723_;
v___y_810_ = v_a_724_;
v___y_811_ = v_a_725_;
v___y_812_ = v_a_726_;
v___y_813_ = v_a_727_;
v___y_814_ = v_a_728_;
v___y_815_ = v_a_729_;
v___y_816_ = v_a_730_;
v___y_817_ = v_a_731_;
v___y_818_ = v_a_732_;
v___y_819_ = v_a_733_;
goto v___jp_808_;
}
else
{
lean_dec_ref(v_c_722_);
struct lean_results_1 _res = {v___y_871_, v___y_872_};
return _res;
}
}
else
{
uint8_t v_tag_873_; 
lean_dec_ref(v_c_722_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_868_, v_tag_873_};
return _res;
}
}
}
v___jp_735_:
{
lean_object* v___x_736_; uint8_t v_tag_737_; 
v___x_736_ = lean_box(0);
v_tag_737_ = 0;
struct lean_results_1 _res = {v___x_736_, v_tag_737_};
return _res;
}
v___jp_738_:
{
lean_object* v___x_750_; 
v___x_750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_750_, 0, v_c_722_);
return l_Lean_Meta_Grind_Arith_Linear_setInconsistent(v___x_750_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_);
}
v___jp_753_:
{
lean_object* v___y_766_; uint8_t v___y_767_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(v_c_722_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
v___y_766_ = _res.v0;
v___y_767_ = _res.v1;
}
if (v___y_767_ == 0)
{
uint8_t v___x_768_; uint8_t v___x_769_; uint8_t v___x_770_; 
v___x_768_ = 0;
v___x_769_ = lean_unbox(v___y_766_);
lean_dec(v___y_766_);
v___x_770_ = l_Lean_instBEqLBool_beq(v___x_769_, v___x_768_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; uint8_t v_tag_772_; 
lean_dec(v___y_754_);
v___x_771_ = lean_box(0);
v_tag_772_ = 0;
struct lean_results_1 _res = {v___x_771_, v_tag_772_};
return _res;
}
else
{
return l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v___y_754_, v___y_755_, v___y_756_);
}
}
else
{
uint8_t v_tag_775_; 
lean_dec(v___y_754_);
v_tag_775_ = 1;
struct lean_results_1 _res = {v___y_766_, v_tag_775_};
return _res;
}
}
v___jp_776_:
{
lean_object* v___f_792_; lean_object* v___f_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
lean_inc(v___y_777_);
lean_inc_ref_n(v_c_722_, 2);
lean_inc_n(v___y_781_, 2);
v___f_792_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_792_, 0, v___y_781_);
lean_closure_set(v___f_792_, 1, v_c_722_);
lean_closure_set(v___f_792_, 2, v___y_777_);
v___f_793_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__1___boxed), 4, 3);
lean_closure_set(v___f_793_, 0, v___y_781_);
lean_closure_set(v___f_793_, 1, v_c_722_);
lean_closure_set(v___f_793_, 2, v___y_777_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_updateOccs(v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
lean_object* v___x_796_; uint8_t v___x_797_; 
lean_dec(v___y_794_);
v___x_796_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0);
v___x_797_ = lean_int_dec_lt(v___y_778_, v___x_796_);
lean_dec(v___y_778_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; lean_object* v___y_799_; uint8_t v___y_800_; 
lean_dec_ref(v___f_792_);
v___x_798_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_798_, v___f_793_, v___y_782_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
if (v___y_800_ == 0)
{
lean_dec(v___y_799_);
v___y_754_ = v___y_779_;
v___y_755_ = v___y_781_;
v___y_756_ = v___y_782_;
v___y_757_ = v___y_783_;
v___y_758_ = v___y_784_;
v___y_759_ = v___y_785_;
v___y_760_ = v___y_786_;
v___y_761_ = v___y_787_;
v___y_762_ = v___y_788_;
v___y_763_ = v___y_789_;
v___y_764_ = v___y_790_;
v___y_765_ = v___y_791_;
goto v___jp_753_;
}
else
{
lean_dec(v___y_779_);
lean_dec_ref(v_c_722_);
struct lean_results_1 _res = {v___y_799_, v___y_800_};
return _res;
}
}
else
{
lean_object* v___x_801_; lean_object* v___y_802_; uint8_t v___y_803_; 
lean_dec_ref(v___f_793_);
v___x_801_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_801_, v___f_792_, v___y_782_);
v___y_802_ = _res.v0;
v___y_803_ = _res.v1;
}
if (v___y_803_ == 0)
{
lean_dec(v___y_802_);
v___y_754_ = v___y_779_;
v___y_755_ = v___y_781_;
v___y_756_ = v___y_782_;
v___y_757_ = v___y_783_;
v___y_758_ = v___y_784_;
v___y_759_ = v___y_785_;
v___y_760_ = v___y_786_;
v___y_761_ = v___y_787_;
v___y_762_ = v___y_788_;
v___y_763_ = v___y_789_;
v___y_764_ = v___y_790_;
v___y_765_ = v___y_791_;
goto v___jp_753_;
}
else
{
lean_dec(v___y_779_);
lean_dec_ref(v_c_722_);
struct lean_results_1 _res = {v___y_802_, v___y_803_};
return _res;
}
}
}
else
{
lean_dec_ref(v___f_793_);
lean_dec_ref(v___f_792_);
lean_dec(v___y_779_);
lean_dec(v___y_778_);
lean_dec_ref(v_c_722_);
struct lean_results_1 _res = {v___y_794_, v___y_795_};
return _res;
}
}
v___jp_808_:
{
lean_object* v_p_820_; 
v_p_820_ = lean_ctor_get(v_c_722_, 0);
if (!lean_is_scalar(v_p_820_))
{
lean_object* v_toCold_848_; lean_object* v_options_849_; uint8_t v_hasTrace_850_; 
v_toCold_848_ = lean_ctor_get(v___y_818_, 0);
v_options_849_ = lean_ctor_get(v_toCold_848_, 2);
v_hasTrace_850_ = lean_ctor_get_uint8(v_options_849_, sizeof(void*)*1);
if (v_hasTrace_850_ == 0)
{
lean_object* v_k_851_; lean_object* v_v_852_; 
v_k_851_ = lean_ctor_get(v_p_820_, 0);
v_v_852_ = lean_ctor_get(v_p_820_, 1);
lean_inc_ref(v_p_820_);
lean_inc(v_k_851_);
lean_inc_n(v_v_852_, 2);
v___y_777_ = v_v_852_;
v___y_778_ = v_k_851_;
v___y_779_ = v_v_852_;
v___y_780_ = v_p_820_;
v___y_781_ = v___y_809_;
v___y_782_ = v___y_810_;
v___y_783_ = v___y_811_;
v___y_784_ = v___y_812_;
v___y_785_ = v___y_813_;
v___y_786_ = v___y_814_;
v___y_787_ = v___y_815_;
v___y_788_ = v___y_816_;
v___y_789_ = v___y_817_;
v___y_790_ = v___y_818_;
v___y_791_ = v___y_819_;
goto v___jp_776_;
}
else
{
lean_object* v_k_853_; lean_object* v_v_854_; lean_object* v_inheritedTraceOptions_855_; lean_object* v___x_856_; lean_object* v___x_857_; uint8_t v___x_858_; 
v_k_853_ = lean_ctor_get(v_p_820_, 0);
v_v_854_ = lean_ctor_get(v_p_820_, 1);
v_inheritedTraceOptions_855_ = lean_ctor_get(v_toCold_848_, 11);
v___x_856_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13));
v___x_857_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14);
v___x_858_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_855_, v_options_849_, v___x_857_);
if (v___x_858_ == 0)
{
lean_inc_ref(v_p_820_);
lean_inc(v_k_853_);
lean_inc_n(v_v_854_, 2);
v___y_777_ = v_v_854_;
v___y_778_ = v_k_853_;
v___y_779_ = v_v_854_;
v___y_780_ = v_p_820_;
v___y_781_ = v___y_809_;
v___y_782_ = v___y_810_;
v___y_783_ = v___y_811_;
v___y_784_ = v___y_812_;
v___y_785_ = v___y_813_;
v___y_786_ = v___y_814_;
v___y_787_ = v___y_815_;
v___y_788_ = v___y_816_;
v___y_789_ = v___y_817_;
v___y_790_ = v___y_818_;
v___y_791_ = v___y_819_;
goto v___jp_776_;
}
else
{
lean_object* v___y_859_; uint8_t v___y_860_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_722_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
lean_object* v___x_861_; lean_object* v___y_862_; uint8_t v___y_863_; 
v___x_861_ = l_Lean_MessageData_ofExpr(v___y_859_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v___x_856_, v___x_861_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_862_ = _res.v0;
v___y_863_ = _res.v1;
}
if (v___y_863_ == 0)
{
lean_dec(v___y_862_);
lean_inc_ref(v_p_820_);
lean_inc(v_k_853_);
lean_inc_n(v_v_854_, 2);
v___y_777_ = v_v_854_;
v___y_778_ = v_k_853_;
v___y_779_ = v_v_854_;
v___y_780_ = v_p_820_;
v___y_781_ = v___y_809_;
v___y_782_ = v___y_810_;
v___y_783_ = v___y_811_;
v___y_784_ = v___y_812_;
v___y_785_ = v___y_813_;
v___y_786_ = v___y_814_;
v___y_787_ = v___y_815_;
v___y_788_ = v___y_816_;
v___y_789_ = v___y_817_;
v___y_790_ = v___y_818_;
v___y_791_ = v___y_819_;
goto v___jp_776_;
}
else
{
lean_dec_ref(v_c_722_);
struct lean_results_1 _res = {v___y_862_, v___y_863_};
return _res;
}
}
else
{
uint8_t v_tag_864_; 
lean_dec_ref(v_c_722_);
v_tag_864_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_864_};
return _res;
}
}
}
}
else
{
uint8_t v_strict_821_; 
v_strict_821_ = lean_ctor_get_uint8(v_c_722_, sizeof(void*)*2);
if (v_strict_821_ == 0)
{
lean_object* v_toCold_822_; lean_object* v_options_823_; uint8_t v_hasTrace_824_; 
v_toCold_822_ = lean_ctor_get(v___y_818_, 0);
v_options_823_ = lean_ctor_get(v_toCold_822_, 2);
v_hasTrace_824_ = lean_ctor_get_uint8(v_options_823_, sizeof(void*)*1);
if (v_hasTrace_824_ == 0)
{
lean_dec_ref(v_c_722_);
goto v___jp_735_;
}
else
{
lean_object* v_inheritedTraceOptions_825_; lean_object* v___x_826_; lean_object* v___x_827_; uint8_t v___x_828_; 
v_inheritedTraceOptions_825_ = lean_ctor_get(v_toCold_822_, 11);
v___x_826_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5));
v___x_827_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8);
v___x_828_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_825_, v_options_823_, v___x_827_);
if (v___x_828_ == 0)
{
lean_dec_ref(v_c_722_);
goto v___jp_735_;
}
else
{
lean_object* v___y_829_; uint8_t v___y_830_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_722_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_829_ = _res.v0;
v___y_830_ = _res.v1;
}
lean_dec_ref(v_c_722_);
if (v___y_830_ == 0)
{
lean_object* v___x_831_; 
v___x_831_ = l_Lean_MessageData_ofExpr(v___y_829_);
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v___x_826_, v___x_831_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
}
else
{
uint8_t v_tag_834_; 
v_tag_834_ = 1;
struct lean_results_1 _res = {v___y_829_, v_tag_834_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_835_; lean_object* v_options_836_; uint8_t v_hasTrace_837_; 
v_toCold_835_ = lean_ctor_get(v___y_818_, 0);
v_options_836_ = lean_ctor_get(v_toCold_835_, 2);
v_hasTrace_837_ = lean_ctor_get_uint8(v_options_836_, sizeof(void*)*1);
if (v_hasTrace_837_ == 0)
{
v___y_739_ = v___y_809_;
v___y_740_ = v___y_810_;
v___y_741_ = v___y_811_;
v___y_742_ = v___y_812_;
v___y_743_ = v___y_813_;
v___y_744_ = v___y_814_;
v___y_745_ = v___y_815_;
v___y_746_ = v___y_816_;
v___y_747_ = v___y_817_;
v___y_748_ = v___y_818_;
v___y_749_ = v___y_819_;
goto v___jp_738_;
}
else
{
lean_object* v_inheritedTraceOptions_838_; lean_object* v___x_839_; lean_object* v___x_840_; uint8_t v___x_841_; 
v_inheritedTraceOptions_838_ = lean_ctor_get(v_toCold_835_, 11);
v___x_839_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10));
v___x_840_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11);
v___x_841_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_838_, v_options_836_, v___x_840_);
if (v___x_841_ == 0)
{
v___y_739_ = v___y_809_;
v___y_740_ = v___y_810_;
v___y_741_ = v___y_811_;
v___y_742_ = v___y_812_;
v___y_743_ = v___y_813_;
v___y_744_ = v___y_814_;
v___y_745_ = v___y_815_;
v___y_746_ = v___y_816_;
v___y_747_ = v___y_817_;
v___y_748_ = v___y_818_;
v___y_749_ = v___y_819_;
goto v___jp_738_;
}
else
{
lean_object* v___y_842_; uint8_t v___y_843_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_722_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_842_ = _res.v0;
v___y_843_ = _res.v1;
}
if (v___y_843_ == 0)
{
lean_object* v___x_844_; lean_object* v___y_845_; uint8_t v___y_846_; 
v___x_844_ = l_Lean_MessageData_ofExpr(v___y_842_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v___x_839_, v___x_844_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
lean_dec(v___y_845_);
v___y_739_ = v___y_809_;
v___y_740_ = v___y_810_;
v___y_741_ = v___y_811_;
v___y_742_ = v___y_812_;
v___y_743_ = v___y_813_;
v___y_744_ = v___y_814_;
v___y_745_ = v___y_815_;
v___y_746_ = v___y_816_;
v___y_747_ = v___y_817_;
v___y_748_ = v___y_818_;
v___y_749_ = v___y_819_;
goto v___jp_738_;
}
else
{
lean_dec_ref(v_c_722_);
struct lean_results_1 _res = {v___y_845_, v___y_846_};
return _res;
}
}
else
{
uint8_t v_tag_847_; 
lean_dec_ref(v_c_722_);
v_tag_847_ = 1;
struct lean_results_1 _res = {v___y_842_, v_tag_847_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___boxed(lean_object* v_c_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v_c_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
lean_dec(v_a_883_);
lean_dec_ref(v_a_882_);
lean_dec(v_a_881_);
lean_dec_ref(v_a_880_);
lean_dec(v_a_879_);
lean_dec_ref(v_a_878_);
lean_dec(v_a_877_);
lean_dec(v_a_876_);
lean_dec(v_a_875_);
return v_res_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1(lean_object* v_cls_888_, lean_object* v_msg_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v_cls_888_, v_msg_889_, v___y_897_, v___y_898_, v___y_899_, v___y_900_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___boxed(lean_object* v_cls_904_, lean_object* v_msg_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
lean_object* v_res_918_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1(v_cls_904_, v_msg_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
v_res_918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_918_, 0, _res.v0);
}
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec(v___y_907_);
lean_dec(v___y_906_);
return v_res_918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b1_919_, lean_object* v_msg_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v_msg_920_, v___y_928_, v___y_929_, v___y_930_, v___y_931_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b1_935_, lean_object* v_msg_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5(v_00_u03b1_935_, v_msg_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
v_res_949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_949_, 0, _res.v0);
}
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec(v___y_938_);
lean_dec(v___y_937_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0(lean_object* v_a_950_, lean_object* v_e_951_, lean_object* v_s_952_){
_start:
{
lean_object* v_structs_953_; lean_object* v_typeIdOf_954_; lean_object* v_exprToStructId_955_; lean_object* v_exprToStructIdEntries_956_; lean_object* v_forbiddenNatModules_957_; lean_object* v_natStructs_958_; lean_object* v_natTypeIdOf_959_; lean_object* v_exprToNatStructId_960_; lean_object* v___x_961_; uint8_t v___x_962_; 
v_structs_953_ = lean_ctor_get(v_s_952_, 0);
v_typeIdOf_954_ = lean_ctor_get(v_s_952_, 1);
v_exprToStructId_955_ = lean_ctor_get(v_s_952_, 2);
v_exprToStructIdEntries_956_ = lean_ctor_get(v_s_952_, 3);
v_forbiddenNatModules_957_ = lean_ctor_get(v_s_952_, 4);
v_natStructs_958_ = lean_ctor_get(v_s_952_, 5);
v_natTypeIdOf_959_ = lean_ctor_get(v_s_952_, 6);
v_exprToNatStructId_960_ = lean_ctor_get(v_s_952_, 7);
v___x_961_ = lean_array_get_size(v_structs_953_);
v___x_962_ = lean_nat_dec_lt(v_a_950_, v___x_961_);
if (v___x_962_ == 0)
{
lean_dec_ref(v_e_951_);
return v_s_952_;
}
else
{
lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_1024_; 
lean_inc_ref(v_exprToNatStructId_960_);
lean_inc_ref(v_natTypeIdOf_959_);
lean_inc_ref(v_natStructs_958_);
lean_inc_ref(v_forbiddenNatModules_957_);
lean_inc_ref(v_exprToStructIdEntries_956_);
lean_inc_ref(v_exprToStructId_955_);
lean_inc_ref(v_typeIdOf_954_);
lean_inc_ref(v_structs_953_);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_s_952_);
if (v_isSharedCheck_1024_ == 0)
{
lean_object* v_unused_1025_; lean_object* v_unused_1026_; lean_object* v_unused_1027_; lean_object* v_unused_1028_; lean_object* v_unused_1029_; lean_object* v_unused_1030_; lean_object* v_unused_1031_; lean_object* v_unused_1032_; 
v_unused_1025_ = lean_ctor_get(v_s_952_, 7);
lean_dec(v_unused_1025_);
v_unused_1026_ = lean_ctor_get(v_s_952_, 6);
lean_dec(v_unused_1026_);
v_unused_1027_ = lean_ctor_get(v_s_952_, 5);
lean_dec(v_unused_1027_);
v_unused_1028_ = lean_ctor_get(v_s_952_, 4);
lean_dec(v_unused_1028_);
v_unused_1029_ = lean_ctor_get(v_s_952_, 3);
lean_dec(v_unused_1029_);
v_unused_1030_ = lean_ctor_get(v_s_952_, 2);
lean_dec(v_unused_1030_);
v_unused_1031_ = lean_ctor_get(v_s_952_, 1);
lean_dec(v_unused_1031_);
v_unused_1032_ = lean_ctor_get(v_s_952_, 0);
lean_dec(v_unused_1032_);
v___x_964_ = v_s_952_;
v_isShared_965_ = v_isSharedCheck_1024_;
goto v_resetjp_963_;
}
else
{
lean_dec(v_s_952_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_1024_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v_v_966_; lean_object* v_id_967_; lean_object* v_ringId_x3f_968_; lean_object* v_type_969_; lean_object* v_u_970_; lean_object* v_intModuleInst_971_; lean_object* v_leInst_x3f_972_; lean_object* v_ltInst_x3f_973_; lean_object* v_lawfulOrderLTInst_x3f_974_; lean_object* v_isPreorderInst_x3f_975_; lean_object* v_orderedAddInst_x3f_976_; lean_object* v_isLinearInst_x3f_977_; lean_object* v_noNatDivInst_x3f_978_; lean_object* v_ringInst_x3f_979_; lean_object* v_commRingInst_x3f_980_; lean_object* v_orderedRingInst_x3f_981_; lean_object* v_fieldInst_x3f_982_; lean_object* v_charInst_x3f_983_; lean_object* v_zero_984_; lean_object* v_ofNatZero_985_; lean_object* v_one_x3f_986_; lean_object* v_leFn_x3f_987_; lean_object* v_ltFn_x3f_988_; lean_object* v_addFn_989_; lean_object* v_zsmulFn_990_; lean_object* v_nsmulFn_991_; lean_object* v_zsmulFn_x3f_992_; lean_object* v_nsmulFn_x3f_993_; lean_object* v_homomulFn_x3f_994_; lean_object* v_subFn_995_; lean_object* v_negFn_996_; lean_object* v_vars_997_; lean_object* v_varMap_998_; lean_object* v_lowers_999_; lean_object* v_uppers_1000_; lean_object* v_diseqs_1001_; lean_object* v_assignment_1002_; uint8_t v_caseSplits_1003_; lean_object* v_conflict_x3f_1004_; lean_object* v_diseqSplits_1005_; lean_object* v_elimEqs_1006_; lean_object* v_elimStack_1007_; lean_object* v_occurs_1008_; lean_object* v_ignored_1009_; lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1023_; 
v_v_966_ = lean_array_fget(v_structs_953_, v_a_950_);
v_id_967_ = lean_ctor_get(v_v_966_, 0);
v_ringId_x3f_968_ = lean_ctor_get(v_v_966_, 1);
v_type_969_ = lean_ctor_get(v_v_966_, 2);
v_u_970_ = lean_ctor_get(v_v_966_, 3);
v_intModuleInst_971_ = lean_ctor_get(v_v_966_, 4);
v_leInst_x3f_972_ = lean_ctor_get(v_v_966_, 5);
v_ltInst_x3f_973_ = lean_ctor_get(v_v_966_, 6);
v_lawfulOrderLTInst_x3f_974_ = lean_ctor_get(v_v_966_, 7);
v_isPreorderInst_x3f_975_ = lean_ctor_get(v_v_966_, 8);
v_orderedAddInst_x3f_976_ = lean_ctor_get(v_v_966_, 9);
v_isLinearInst_x3f_977_ = lean_ctor_get(v_v_966_, 10);
v_noNatDivInst_x3f_978_ = lean_ctor_get(v_v_966_, 11);
v_ringInst_x3f_979_ = lean_ctor_get(v_v_966_, 12);
v_commRingInst_x3f_980_ = lean_ctor_get(v_v_966_, 13);
v_orderedRingInst_x3f_981_ = lean_ctor_get(v_v_966_, 14);
v_fieldInst_x3f_982_ = lean_ctor_get(v_v_966_, 15);
v_charInst_x3f_983_ = lean_ctor_get(v_v_966_, 16);
v_zero_984_ = lean_ctor_get(v_v_966_, 17);
v_ofNatZero_985_ = lean_ctor_get(v_v_966_, 18);
v_one_x3f_986_ = lean_ctor_get(v_v_966_, 19);
v_leFn_x3f_987_ = lean_ctor_get(v_v_966_, 20);
v_ltFn_x3f_988_ = lean_ctor_get(v_v_966_, 21);
v_addFn_989_ = lean_ctor_get(v_v_966_, 22);
v_zsmulFn_990_ = lean_ctor_get(v_v_966_, 23);
v_nsmulFn_991_ = lean_ctor_get(v_v_966_, 24);
v_zsmulFn_x3f_992_ = lean_ctor_get(v_v_966_, 25);
v_nsmulFn_x3f_993_ = lean_ctor_get(v_v_966_, 26);
v_homomulFn_x3f_994_ = lean_ctor_get(v_v_966_, 27);
v_subFn_995_ = lean_ctor_get(v_v_966_, 28);
v_negFn_996_ = lean_ctor_get(v_v_966_, 29);
v_vars_997_ = lean_ctor_get(v_v_966_, 30);
v_varMap_998_ = lean_ctor_get(v_v_966_, 31);
v_lowers_999_ = lean_ctor_get(v_v_966_, 32);
v_uppers_1000_ = lean_ctor_get(v_v_966_, 33);
v_diseqs_1001_ = lean_ctor_get(v_v_966_, 34);
v_assignment_1002_ = lean_ctor_get(v_v_966_, 35);
v_caseSplits_1003_ = lean_ctor_get_uint8(v_v_966_, sizeof(void*)*42);
v_conflict_x3f_1004_ = lean_ctor_get(v_v_966_, 36);
v_diseqSplits_1005_ = lean_ctor_get(v_v_966_, 37);
v_elimEqs_1006_ = lean_ctor_get(v_v_966_, 38);
v_elimStack_1007_ = lean_ctor_get(v_v_966_, 39);
v_occurs_1008_ = lean_ctor_get(v_v_966_, 40);
v_ignored_1009_ = lean_ctor_get(v_v_966_, 41);
v_isSharedCheck_1023_ = !lean_is_exclusive(v_v_966_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_1011_ = v_v_966_;
v_isShared_1012_ = v_isSharedCheck_1023_;
goto v_resetjp_1010_;
}
else
{
lean_inc(v_ignored_1009_);
lean_inc(v_occurs_1008_);
lean_inc(v_elimStack_1007_);
lean_inc(v_elimEqs_1006_);
lean_inc(v_diseqSplits_1005_);
lean_inc(v_conflict_x3f_1004_);
lean_inc(v_assignment_1002_);
lean_inc(v_diseqs_1001_);
lean_inc(v_uppers_1000_);
lean_inc(v_lowers_999_);
lean_inc(v_varMap_998_);
lean_inc(v_vars_997_);
lean_inc(v_negFn_996_);
lean_inc(v_subFn_995_);
lean_inc(v_homomulFn_x3f_994_);
lean_inc(v_nsmulFn_x3f_993_);
lean_inc(v_zsmulFn_x3f_992_);
lean_inc(v_nsmulFn_991_);
lean_inc(v_zsmulFn_990_);
lean_inc(v_addFn_989_);
lean_inc(v_ltFn_x3f_988_);
lean_inc(v_leFn_x3f_987_);
lean_inc(v_one_x3f_986_);
lean_inc(v_ofNatZero_985_);
lean_inc(v_zero_984_);
lean_inc(v_charInst_x3f_983_);
lean_inc(v_fieldInst_x3f_982_);
lean_inc(v_orderedRingInst_x3f_981_);
lean_inc(v_commRingInst_x3f_980_);
lean_inc(v_ringInst_x3f_979_);
lean_inc(v_noNatDivInst_x3f_978_);
lean_inc(v_isLinearInst_x3f_977_);
lean_inc(v_orderedAddInst_x3f_976_);
lean_inc(v_isPreorderInst_x3f_975_);
lean_inc(v_lawfulOrderLTInst_x3f_974_);
lean_inc(v_ltInst_x3f_973_);
lean_inc(v_leInst_x3f_972_);
lean_inc(v_intModuleInst_971_);
lean_inc(v_u_970_);
lean_inc(v_type_969_);
lean_inc(v_ringId_x3f_968_);
lean_inc(v_id_967_);
lean_dec(v_v_966_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1023_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v___x_1013_; lean_object* v_xs_x27_1014_; lean_object* v___x_1015_; lean_object* v___x_1017_; 
v___x_1013_ = lean_box(0);
v_xs_x27_1014_ = lean_array_fset(v_structs_953_, v_a_950_, v___x_1013_);
v___x_1015_ = l_Lean_PersistentArray_push___redArg(v_ignored_1009_, v_e_951_);
if (v_isShared_1012_ == 0)
{
lean_ctor_set(v___x_1011_, 41, v___x_1015_);
v___x_1017_ = v___x_1011_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v_id_967_);
lean_ctor_set(v_reuseFailAlloc_1022_, 1, v_ringId_x3f_968_);
lean_ctor_set(v_reuseFailAlloc_1022_, 2, v_type_969_);
lean_ctor_set(v_reuseFailAlloc_1022_, 3, v_u_970_);
lean_ctor_set(v_reuseFailAlloc_1022_, 4, v_intModuleInst_971_);
lean_ctor_set(v_reuseFailAlloc_1022_, 5, v_leInst_x3f_972_);
lean_ctor_set(v_reuseFailAlloc_1022_, 6, v_ltInst_x3f_973_);
lean_ctor_set(v_reuseFailAlloc_1022_, 7, v_lawfulOrderLTInst_x3f_974_);
lean_ctor_set(v_reuseFailAlloc_1022_, 8, v_isPreorderInst_x3f_975_);
lean_ctor_set(v_reuseFailAlloc_1022_, 9, v_orderedAddInst_x3f_976_);
lean_ctor_set(v_reuseFailAlloc_1022_, 10, v_isLinearInst_x3f_977_);
lean_ctor_set(v_reuseFailAlloc_1022_, 11, v_noNatDivInst_x3f_978_);
lean_ctor_set(v_reuseFailAlloc_1022_, 12, v_ringInst_x3f_979_);
lean_ctor_set(v_reuseFailAlloc_1022_, 13, v_commRingInst_x3f_980_);
lean_ctor_set(v_reuseFailAlloc_1022_, 14, v_orderedRingInst_x3f_981_);
lean_ctor_set(v_reuseFailAlloc_1022_, 15, v_fieldInst_x3f_982_);
lean_ctor_set(v_reuseFailAlloc_1022_, 16, v_charInst_x3f_983_);
lean_ctor_set(v_reuseFailAlloc_1022_, 17, v_zero_984_);
lean_ctor_set(v_reuseFailAlloc_1022_, 18, v_ofNatZero_985_);
lean_ctor_set(v_reuseFailAlloc_1022_, 19, v_one_x3f_986_);
lean_ctor_set(v_reuseFailAlloc_1022_, 20, v_leFn_x3f_987_);
lean_ctor_set(v_reuseFailAlloc_1022_, 21, v_ltFn_x3f_988_);
lean_ctor_set(v_reuseFailAlloc_1022_, 22, v_addFn_989_);
lean_ctor_set(v_reuseFailAlloc_1022_, 23, v_zsmulFn_990_);
lean_ctor_set(v_reuseFailAlloc_1022_, 24, v_nsmulFn_991_);
lean_ctor_set(v_reuseFailAlloc_1022_, 25, v_zsmulFn_x3f_992_);
lean_ctor_set(v_reuseFailAlloc_1022_, 26, v_nsmulFn_x3f_993_);
lean_ctor_set(v_reuseFailAlloc_1022_, 27, v_homomulFn_x3f_994_);
lean_ctor_set(v_reuseFailAlloc_1022_, 28, v_subFn_995_);
lean_ctor_set(v_reuseFailAlloc_1022_, 29, v_negFn_996_);
lean_ctor_set(v_reuseFailAlloc_1022_, 30, v_vars_997_);
lean_ctor_set(v_reuseFailAlloc_1022_, 31, v_varMap_998_);
lean_ctor_set(v_reuseFailAlloc_1022_, 32, v_lowers_999_);
lean_ctor_set(v_reuseFailAlloc_1022_, 33, v_uppers_1000_);
lean_ctor_set(v_reuseFailAlloc_1022_, 34, v_diseqs_1001_);
lean_ctor_set(v_reuseFailAlloc_1022_, 35, v_assignment_1002_);
lean_ctor_set(v_reuseFailAlloc_1022_, 36, v_conflict_x3f_1004_);
lean_ctor_set(v_reuseFailAlloc_1022_, 37, v_diseqSplits_1005_);
lean_ctor_set(v_reuseFailAlloc_1022_, 38, v_elimEqs_1006_);
lean_ctor_set(v_reuseFailAlloc_1022_, 39, v_elimStack_1007_);
lean_ctor_set(v_reuseFailAlloc_1022_, 40, v_occurs_1008_);
lean_ctor_set(v_reuseFailAlloc_1022_, 41, v___x_1015_);
lean_ctor_set_uint8(v_reuseFailAlloc_1022_, sizeof(void*)*42, v_caseSplits_1003_);
v___x_1017_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
lean_object* v___x_1018_; lean_object* v___x_1020_; 
v___x_1018_ = lean_array_fset(v_xs_x27_1014_, v_a_950_, v___x_1017_);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 0, v___x_1018_);
v___x_1020_ = v___x_964_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___x_1018_);
lean_ctor_set(v_reuseFailAlloc_1021_, 1, v_typeIdOf_954_);
lean_ctor_set(v_reuseFailAlloc_1021_, 2, v_exprToStructId_955_);
lean_ctor_set(v_reuseFailAlloc_1021_, 3, v_exprToStructIdEntries_956_);
lean_ctor_set(v_reuseFailAlloc_1021_, 4, v_forbiddenNatModules_957_);
lean_ctor_set(v_reuseFailAlloc_1021_, 5, v_natStructs_958_);
lean_ctor_set(v_reuseFailAlloc_1021_, 6, v_natTypeIdOf_959_);
lean_ctor_set(v_reuseFailAlloc_1021_, 7, v_exprToNatStructId_960_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed(lean_object* v_a_1033_, lean_object* v_e_1034_, lean_object* v_s_1035_){
_start:
{
lean_object* v_res_1036_; 
v_res_1036_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0(v_a_1033_, v_e_1034_, v_s_1035_);
lean_dec(v_a_1033_);
return v_res_1036_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(lean_object* v_e_1037_, lean_object* v_lhs_1038_, lean_object* v_rhs_1039_, uint8_t v_strict_1040_, uint8_t v_eqTrue_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_){
_start:
{
lean_object* v___f_1054_; uint8_t v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___y_1062_; uint8_t v___y_1063_; 
lean_inc_ref(v_e_1037_);
lean_inc(v_a_1042_);
v___f_1054_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1054_, 0, v_a_1042_);
lean_closure_set(v___f_1054_, 1, v_e_1037_);
v___x_1059_ = 0;
v___x_1060_ = lean_box(v___x_1059_);
v___x_1061_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_1061_, 0, v_lhs_1038_);
lean_closure_set(v___x_1061_, 1, v___x_1060_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_1061_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
if (lean_obj_tag(v___y_1062_) == 1)
{
lean_object* v_val_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___y_1067_; uint8_t v___y_1068_; 
v_val_1064_ = lean_ctor_get(v___y_1062_, 0);
lean_inc(v_val_1064_);
lean_dec_ref_known(v___y_1062_, 1);
v___x_1065_ = lean_box(v___x_1059_);
v___x_1066_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_1066_, 0, v_rhs_1039_);
lean_closure_set(v___x_1066_, 1, v___x_1065_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_1066_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1067_ = _res.v0;
v___y_1068_ = _res.v1;
}
if (v___y_1068_ == 0)
{
if (lean_obj_tag(v___y_1067_) == 1)
{
lean_object* v_val_1069_; lean_object* v___y_1070_; uint8_t v___y_1071_; 
v_val_1069_ = lean_ctor_get(v___y_1067_, 0);
lean_inc(v_val_1069_);
lean_dec_ref_known(v___y_1067_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_1037_, v_a_1043_);
v___y_1070_ = _res.v0;
v___y_1071_ = _res.v1;
}
if (v___y_1071_ == 0)
{
if (v_eqTrue_1041_ == 0)
{
lean_object* v___y_1072_; uint8_t v___y_1073_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1072_ = _res.v0;
v___y_1073_ = _res.v1;
}
if (v___y_1073_ == 0)
{
uint8_t v___x_1074_; 
v___x_1074_ = lean_unbox(v___y_1072_);
lean_dec(v___y_1072_);
if (v___x_1074_ == 0)
{
lean_dec(v___y_1070_);
lean_dec(v_val_1069_);
lean_dec(v_val_1064_);
lean_dec_ref(v_e_1037_);
goto v___jp_1055_;
}
else
{
lean_object* v___y_1075_; uint8_t v___y_1076_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1075_ = _res.v0;
v___y_1076_ = _res.v1;
}
if (v___y_1076_ == 0)
{
uint8_t v___x_1077_; 
v___x_1077_ = lean_unbox(v___y_1075_);
if (v___x_1077_ == 0)
{
lean_dec(v___y_1075_);
lean_dec(v___y_1070_);
lean_dec(v_val_1069_);
lean_dec(v_val_1064_);
lean_dec_ref(v_e_1037_);
goto v___jp_1055_;
}
else
{
lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v___y_1081_; 
lean_dec_ref(v___f_1054_);
lean_inc(v_val_1064_);
lean_inc(v_val_1069_);
v___x_1078_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1078_, 0, v_val_1069_);
lean_ctor_set(v___x_1078_, 1, v_val_1064_);
v___x_1079_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_1078_);
if (v_strict_1040_ == 0)
{
uint8_t v___x_1102_; 
v___x_1102_ = lean_unbox(v___y_1075_);
lean_dec(v___y_1075_);
v___y_1081_ = v___x_1102_;
goto v___jp_1080_;
}
else
{
lean_dec(v___y_1075_);
v___y_1081_ = v_eqTrue_1041_;
goto v___jp_1080_;
}
v___jp_1080_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___y_1084_; uint8_t v___y_1085_; 
v___x_1082_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1082_, 0, v_e_1037_);
lean_ctor_set(v___x_1082_, 1, v_val_1064_);
lean_ctor_set(v___x_1082_, 2, v_val_1069_);
v___x_1083_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1083_, 0, v___x_1079_);
lean_ctor_set(v___x_1083_, 1, v___x_1082_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*2, v___y_1081_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_RingIneqCnstr_cleanupDenominators(v___x_1083_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1084_ = _res.v0;
v___y_1085_ = _res.v1;
}
if (v___y_1085_ == 0)
{
lean_object* v_p_1086_; lean_object* v___y_1087_; uint8_t v___y_1088_; 
v_p_1086_ = lean_ctor_get(v___y_1084_, 0);
lean_inc_ref(v_p_1086_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_1086_, v___y_1070_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
if (v___y_1088_ == 0)
{
lean_object* v___y_1089_; uint8_t v___y_1090_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v___y_1087_, v___x_1059_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
if (lean_obj_tag(v___y_1089_) == 1)
{
lean_object* v_val_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v_val_1091_ = lean_ctor_get(v___y_1089_, 0);
lean_inc_n(v_val_1091_, 2);
lean_dec_ref_known(v___y_1089_, 1);
v___x_1092_ = l_Lean_Grind_Linarith_Expr_norm(v_val_1091_);
v___x_1093_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1093_, 0, v___y_1084_);
lean_ctor_set(v___x_1093_, 1, v_val_1091_);
v___x_1094_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*2, v___y_1081_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1094_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
}
else
{
lean_object* v___x_1097_; uint8_t v_tag_1098_; 
lean_dec(v___y_1089_);
lean_dec(v___y_1084_);
v___x_1097_ = lean_box(0);
v_tag_1098_ = 0;
struct lean_results_1 _res = {v___x_1097_, v_tag_1098_};
return _res;
}
}
else
{
uint8_t v_tag_1099_; 
lean_dec(v___y_1084_);
v_tag_1099_ = 1;
struct lean_results_1 _res = {v___y_1089_, v_tag_1099_};
return _res;
}
}
else
{
uint8_t v_tag_1100_; 
lean_dec(v___y_1084_);
v_tag_1100_ = 1;
struct lean_results_1 _res = {v___y_1087_, v_tag_1100_};
return _res;
}
}
else
{
uint8_t v_tag_1101_; 
lean_dec(v___y_1070_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1084_, v_tag_1101_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1103_; 
lean_dec(v___y_1070_);
lean_dec(v_val_1069_);
lean_dec(v_val_1064_);
lean_dec_ref(v___f_1054_);
lean_dec_ref(v_e_1037_);
v_tag_1103_ = 1;
struct lean_results_1 _res = {v___y_1075_, v_tag_1103_};
return _res;
}
}
}
else
{
uint8_t v_tag_1104_; 
lean_dec(v___y_1070_);
lean_dec(v_val_1069_);
lean_dec(v_val_1064_);
lean_dec_ref(v___f_1054_);
lean_dec_ref(v_e_1037_);
v_tag_1104_ = 1;
struct lean_results_1 _res = {v___y_1072_, v_tag_1104_};
return _res;
}
}
else
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___y_1109_; uint8_t v___y_1110_; 
lean_dec_ref(v___f_1054_);
lean_inc(v_val_1069_);
lean_inc(v_val_1064_);
v___x_1105_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1105_, 0, v_val_1064_);
lean_ctor_set(v___x_1105_, 1, v_val_1069_);
v___x_1106_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_1105_);
v___x_1107_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1107_, 0, v_e_1037_);
lean_ctor_set(v___x_1107_, 1, v_val_1064_);
lean_ctor_set(v___x_1107_, 2, v_val_1069_);
v___x_1108_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1108_, 0, v___x_1106_);
lean_ctor_set(v___x_1108_, 1, v___x_1107_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*2, v_strict_1040_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_RingIneqCnstr_cleanupDenominators(v___x_1108_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
if (v___y_1110_ == 0)
{
lean_object* v_p_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; 
v_p_1111_ = lean_ctor_get(v___y_1109_, 0);
lean_inc_ref(v_p_1111_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_1111_, v___y_1070_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
if (v___y_1113_ == 0)
{
lean_object* v___y_1114_; uint8_t v___y_1115_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v___y_1112_, v___x_1059_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1114_ = _res.v0;
v___y_1115_ = _res.v1;
}
if (v___y_1115_ == 0)
{
if (lean_obj_tag(v___y_1114_) == 1)
{
lean_object* v_val_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v_val_1116_ = lean_ctor_get(v___y_1114_, 0);
lean_inc_n(v_val_1116_, 2);
lean_dec_ref_known(v___y_1114_, 1);
v___x_1117_ = l_Lean_Grind_Linarith_Expr_norm(v_val_1116_);
v___x_1118_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1118_, 0, v___y_1109_);
lean_ctor_set(v___x_1118_, 1, v_val_1116_);
v___x_1119_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1119_, 0, v___x_1117_);
lean_ctor_set(v___x_1119_, 1, v___x_1118_);
lean_ctor_set_uint8(v___x_1119_, sizeof(void*)*2, v_strict_1040_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1119_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
}
else
{
lean_object* v___x_1122_; uint8_t v_tag_1123_; 
lean_dec(v___y_1114_);
lean_dec(v___y_1109_);
v___x_1122_ = lean_box(0);
v_tag_1123_ = 0;
struct lean_results_1 _res = {v___x_1122_, v_tag_1123_};
return _res;
}
}
else
{
uint8_t v_tag_1124_; 
lean_dec(v___y_1109_);
v_tag_1124_ = 1;
struct lean_results_1 _res = {v___y_1114_, v_tag_1124_};
return _res;
}
}
else
{
uint8_t v_tag_1125_; 
lean_dec(v___y_1109_);
v_tag_1125_ = 1;
struct lean_results_1 _res = {v___y_1112_, v_tag_1125_};
return _res;
}
}
else
{
uint8_t v_tag_1126_; 
lean_dec(v___y_1070_);
v_tag_1126_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1126_};
return _res;
}
}
}
else
{
uint8_t v_tag_1127_; 
lean_dec(v_val_1069_);
lean_dec(v_val_1064_);
lean_dec_ref(v___f_1054_);
lean_dec_ref(v_e_1037_);
v_tag_1127_ = 1;
struct lean_results_1 _res = {v___y_1070_, v_tag_1127_};
return _res;
}
}
else
{
lean_object* v___x_1128_; uint8_t v_tag_1129_; 
lean_dec(v___y_1067_);
lean_dec(v_val_1064_);
lean_dec_ref(v___f_1054_);
lean_dec_ref(v_e_1037_);
v___x_1128_ = lean_box(0);
v_tag_1129_ = 0;
struct lean_results_1 _res = {v___x_1128_, v_tag_1129_};
return _res;
}
}
else
{
uint8_t v_tag_1130_; 
lean_dec(v_val_1064_);
lean_dec_ref(v___f_1054_);
lean_dec_ref(v_e_1037_);
v_tag_1130_ = 1;
struct lean_results_1 _res = {v___y_1067_, v_tag_1130_};
return _res;
}
}
else
{
lean_object* v___x_1131_; uint8_t v_tag_1132_; 
lean_dec(v___y_1062_);
lean_dec_ref(v___f_1054_);
lean_dec_ref(v_rhs_1039_);
lean_dec_ref(v_e_1037_);
v___x_1131_ = lean_box(0);
v_tag_1132_ = 0;
struct lean_results_1 _res = {v___x_1131_, v_tag_1132_};
return _res;
}
}
else
{
uint8_t v_tag_1133_; 
lean_dec_ref(v___f_1054_);
lean_dec_ref(v_rhs_1039_);
lean_dec_ref(v_e_1037_);
v_tag_1133_ = 1;
struct lean_results_1 _res = {v___y_1062_, v_tag_1133_};
return _res;
}
v___jp_1055_:
{
lean_object* v___x_1056_; 
v___x_1056_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1056_, v___f_1054_, v_a_1043_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___boxed(lean_object** _args){
lean_object* v_e_1134_ = _args[0];
lean_object* v_lhs_1135_ = _args[1];
lean_object* v_rhs_1136_ = _args[2];
lean_object* v_strict_1137_ = _args[3];
lean_object* v_eqTrue_1138_ = _args[4];
lean_object* v_a_1139_ = _args[5];
lean_object* v_a_1140_ = _args[6];
lean_object* v_a_1141_ = _args[7];
lean_object* v_a_1142_ = _args[8];
lean_object* v_a_1143_ = _args[9];
lean_object* v_a_1144_ = _args[10];
lean_object* v_a_1145_ = _args[11];
lean_object* v_a_1146_ = _args[12];
lean_object* v_a_1147_ = _args[13];
lean_object* v_a_1148_ = _args[14];
lean_object* v_a_1149_ = _args[15];
lean_object* v_a_1150_ = _args[16];
_start:
{
uint8_t v_strict_boxed_1151_; uint8_t v_eqTrue_boxed_1152_; lean_object* v_res_1153_; 
v_strict_boxed_1151_ = lean_unbox(v_strict_1137_);
v_eqTrue_boxed_1152_ = lean_unbox(v_eqTrue_1138_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(v_e_1134_, v_lhs_1135_, v_rhs_1136_, v_strict_boxed_1151_, v_eqTrue_boxed_1152_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v_a_1149_);
lean_dec_ref(v_a_1148_);
lean_dec(v_a_1147_);
lean_dec_ref(v_a_1146_);
lean_dec(v_a_1145_);
lean_dec_ref(v_a_1144_);
lean_dec(v_a_1143_);
lean_dec_ref(v_a_1142_);
lean_dec(v_a_1141_);
lean_dec(v_a_1140_);
lean_dec(v_a_1139_);
return v_res_1153_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(lean_object* v_e_1154_, lean_object* v_lhs_1155_, lean_object* v_rhs_1156_, uint8_t v_strict_1157_, uint8_t v_eqTrue_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_){
_start:
{
lean_object* v___f_1171_; uint8_t v___x_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; 
lean_inc_ref(v_e_1154_);
lean_inc(v_a_1159_);
v___f_1171_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1171_, 0, v_a_1159_);
lean_closure_set(v___f_1171_, 1, v_e_1154_);
v___x_1176_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_lhs_1155_, v___x_1176_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
if (lean_obj_tag(v___y_1177_) == 1)
{
lean_object* v_val_1179_; lean_object* v___y_1180_; uint8_t v___y_1181_; 
v_val_1179_ = lean_ctor_get(v___y_1177_, 0);
lean_inc(v_val_1179_);
lean_dec_ref_known(v___y_1177_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_rhs_1156_, v___x_1176_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
v___y_1180_ = _res.v0;
v___y_1181_ = _res.v1;
}
if (v___y_1181_ == 0)
{
if (lean_obj_tag(v___y_1180_) == 1)
{
if (v_eqTrue_1158_ == 0)
{
lean_object* v_val_1182_; lean_object* v___y_1183_; uint8_t v___y_1184_; 
v_val_1182_ = lean_ctor_get(v___y_1180_, 0);
lean_inc(v_val_1182_);
lean_dec_ref_known(v___y_1180_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
v___y_1183_ = _res.v0;
v___y_1184_ = _res.v1;
}
if (v___y_1184_ == 0)
{
uint8_t v___x_1185_; 
v___x_1185_ = lean_unbox(v___y_1183_);
lean_dec(v___y_1183_);
if (v___x_1185_ == 0)
{
lean_dec(v_val_1182_);
lean_dec(v_val_1179_);
lean_dec_ref(v_e_1154_);
goto v___jp_1172_;
}
else
{
lean_object* v___y_1186_; uint8_t v___y_1187_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
v___y_1186_ = _res.v0;
v___y_1187_ = _res.v1;
}
if (v___y_1187_ == 0)
{
uint8_t v___x_1188_; 
v___x_1188_ = lean_unbox(v___y_1186_);
if (v___x_1188_ == 0)
{
lean_dec(v___y_1186_);
lean_dec(v_val_1182_);
lean_dec(v_val_1179_);
lean_dec_ref(v_e_1154_);
goto v___jp_1172_;
}
else
{
lean_object* v___x_1189_; lean_object* v___x_1190_; uint8_t v___y_1192_; 
lean_dec_ref(v___f_1171_);
lean_inc(v_val_1179_);
lean_inc(v_val_1182_);
v___x_1189_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1189_, 0, v_val_1182_);
lean_ctor_set(v___x_1189_, 1, v_val_1179_);
v___x_1190_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1189_);
if (v_strict_1157_ == 0)
{
uint8_t v___x_1197_; 
v___x_1197_ = lean_unbox(v___y_1186_);
lean_dec(v___y_1186_);
v___y_1192_ = v___x_1197_;
goto v___jp_1191_;
}
else
{
lean_dec(v___y_1186_);
v___y_1192_ = v_eqTrue_1158_;
goto v___jp_1191_;
}
v___jp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1193_, 0, v_e_1154_);
lean_ctor_set(v___x_1193_, 1, v_val_1179_);
lean_ctor_set(v___x_1193_, 2, v_val_1182_);
v___x_1194_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1194_, 0, v___x_1190_);
lean_ctor_set(v___x_1194_, 1, v___x_1193_);
lean_ctor_set_uint8(v___x_1194_, sizeof(void*)*2, v___y_1192_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1194_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
}
}
}
else
{
uint8_t v_tag_1198_; 
lean_dec(v_val_1182_);
lean_dec(v_val_1179_);
lean_dec_ref(v___f_1171_);
lean_dec_ref(v_e_1154_);
v_tag_1198_ = 1;
struct lean_results_1 _res = {v___y_1186_, v_tag_1198_};
return _res;
}
}
}
else
{
uint8_t v_tag_1199_; 
lean_dec(v_val_1182_);
lean_dec(v_val_1179_);
lean_dec_ref(v___f_1171_);
lean_dec_ref(v_e_1154_);
v_tag_1199_ = 1;
struct lean_results_1 _res = {v___y_1183_, v_tag_1199_};
return _res;
}
}
else
{
lean_object* v_val_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
lean_dec_ref(v___f_1171_);
v_val_1200_ = lean_ctor_get(v___y_1180_, 0);
lean_inc_n(v_val_1200_, 2);
lean_dec_ref_known(v___y_1180_, 1);
lean_inc(v_val_1179_);
v___x_1201_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1201_, 0, v_val_1179_);
lean_ctor_set(v___x_1201_, 1, v_val_1200_);
v___x_1202_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1201_);
v___x_1203_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1203_, 0, v_e_1154_);
lean_ctor_set(v___x_1203_, 1, v_val_1179_);
lean_ctor_set(v___x_1203_, 2, v_val_1200_);
v___x_1204_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*2, v_strict_1157_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1204_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
}
}
else
{
lean_object* v___x_1207_; uint8_t v_tag_1208_; 
lean_dec(v___y_1180_);
lean_dec(v_val_1179_);
lean_dec_ref(v___f_1171_);
lean_dec_ref(v_e_1154_);
v___x_1207_ = lean_box(0);
v_tag_1208_ = 0;
struct lean_results_1 _res = {v___x_1207_, v_tag_1208_};
return _res;
}
}
else
{
uint8_t v_tag_1209_; 
lean_dec(v_val_1179_);
lean_dec_ref(v___f_1171_);
lean_dec_ref(v_e_1154_);
v_tag_1209_ = 1;
struct lean_results_1 _res = {v___y_1180_, v_tag_1209_};
return _res;
}
}
else
{
lean_object* v___x_1210_; uint8_t v_tag_1211_; 
lean_dec(v___y_1177_);
lean_dec_ref(v___f_1171_);
lean_dec_ref(v_rhs_1156_);
lean_dec_ref(v_e_1154_);
v___x_1210_ = lean_box(0);
v_tag_1211_ = 0;
struct lean_results_1 _res = {v___x_1210_, v_tag_1211_};
return _res;
}
}
else
{
uint8_t v_tag_1212_; 
lean_dec_ref(v___f_1171_);
lean_dec_ref(v_rhs_1156_);
lean_dec_ref(v_e_1154_);
v_tag_1212_ = 1;
struct lean_results_1 _res = {v___y_1177_, v_tag_1212_};
return _res;
}
v___jp_1172_:
{
lean_object* v___x_1173_; 
v___x_1173_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1173_, v___f_1171_, v_a_1160_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq___boxed(lean_object** _args){
lean_object* v_e_1213_ = _args[0];
lean_object* v_lhs_1214_ = _args[1];
lean_object* v_rhs_1215_ = _args[2];
lean_object* v_strict_1216_ = _args[3];
lean_object* v_eqTrue_1217_ = _args[4];
lean_object* v_a_1218_ = _args[5];
lean_object* v_a_1219_ = _args[6];
lean_object* v_a_1220_ = _args[7];
lean_object* v_a_1221_ = _args[8];
lean_object* v_a_1222_ = _args[9];
lean_object* v_a_1223_ = _args[10];
lean_object* v_a_1224_ = _args[11];
lean_object* v_a_1225_ = _args[12];
lean_object* v_a_1226_ = _args[13];
lean_object* v_a_1227_ = _args[14];
lean_object* v_a_1228_ = _args[15];
lean_object* v_a_1229_ = _args[16];
_start:
{
uint8_t v_strict_boxed_1230_; uint8_t v_eqTrue_boxed_1231_; lean_object* v_res_1232_; 
v_strict_boxed_1230_ = lean_unbox(v_strict_1216_);
v_eqTrue_boxed_1231_ = lean_unbox(v_eqTrue_1217_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(v_e_1213_, v_lhs_1214_, v_rhs_1215_, v_strict_boxed_1230_, v_eqTrue_boxed_1231_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_);
v_res_1232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1232_, 0, _res.v0);
}
lean_dec(v_a_1228_);
lean_dec_ref(v_a_1227_);
lean_dec(v_a_1226_);
lean_dec_ref(v_a_1225_);
lean_dec(v_a_1224_);
lean_dec_ref(v_a_1223_);
lean_dec(v_a_1222_);
lean_dec_ref(v_a_1221_);
lean_dec(v_a_1220_);
lean_dec(v_a_1219_);
lean_dec(v_a_1218_);
return v_res_1232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(lean_object* v_e_1233_, lean_object* v_lhs_1234_, lean_object* v_rhs_1235_, uint8_t v_strict_1236_, uint8_t v_eqTrue_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_){
_start:
{
lean_object* v___y_1250_; uint8_t v___y_1251_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
lean_object* v___y_1252_; uint8_t v___y_1253_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_lhs_1234_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v___y_1252_ = _res.v0;
v___y_1253_ = _res.v1;
}
if (v___y_1253_ == 0)
{
lean_object* v_fst_1254_; lean_object* v___y_1255_; uint8_t v___y_1256_; 
v_fst_1254_ = lean_ctor_get(v___y_1252_, 0);
lean_inc(v_fst_1254_);
lean_dec(v___y_1252_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_rhs_1235_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v___y_1255_ = _res.v0;
v___y_1256_ = _res.v1;
}
if (v___y_1256_ == 0)
{
lean_object* v_fst_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1296_; 
v_fst_1257_ = lean_ctor_get(v___y_1255_, 0);
v_isSharedCheck_1296_ = !lean_is_exclusive(v___y_1255_);
if (v_isSharedCheck_1296_ == 0)
{
lean_object* v_unused_1297_; 
v_unused_1297_ = lean_ctor_get(v___y_1255_, 1);
lean_dec(v_unused_1297_);
v___x_1259_ = v___y_1255_;
v_isShared_1260_ = v_isSharedCheck_1296_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_fst_1257_);
lean_dec(v___y_1255_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1296_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v_id_1261_; lean_object* v_structId_1262_; uint8_t v___x_1263_; lean_object* v___y_1264_; uint8_t v___y_1265_; 
v_id_1261_ = lean_ctor_get(v___y_1250_, 0);
lean_inc(v_id_1261_);
v_structId_1262_ = lean_ctor_get(v___y_1250_, 1);
lean_inc(v_structId_1262_);
lean_dec(v___y_1250_);
v___x_1263_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_1254_, v___x_1263_, v_structId_1262_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
if (lean_obj_tag(v___y_1264_) == 1)
{
lean_object* v_val_1266_; lean_object* v___y_1267_; uint8_t v___y_1268_; 
v_val_1266_ = lean_ctor_get(v___y_1264_, 0);
lean_inc(v_val_1266_);
lean_dec_ref_known(v___y_1264_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_1257_, v___x_1263_, v_structId_1262_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
if (v___y_1268_ == 0)
{
if (lean_obj_tag(v___y_1267_) == 1)
{
if (v_eqTrue_1237_ == 0)
{
lean_object* v_val_1269_; lean_object* v___x_1271_; 
v_val_1269_ = lean_ctor_get(v___y_1267_, 0);
lean_inc_n(v_val_1269_, 2);
lean_dec_ref_known(v___y_1267_, 1);
lean_inc(v_val_1266_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set_tag(v___x_1259_, 3);
lean_ctor_set(v___x_1259_, 1, v_val_1266_);
lean_ctor_set(v___x_1259_, 0, v_val_1269_);
v___x_1271_ = v___x_1259_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v_val_1269_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v_val_1266_);
v___x_1271_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1272_; uint8_t v___y_1274_; 
v___x_1272_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1271_);
if (v_strict_1236_ == 0)
{
uint8_t v___x_1279_; 
v___x_1279_ = 1;
v___y_1274_ = v___x_1279_;
goto v___jp_1273_;
}
else
{
v___y_1274_ = v_eqTrue_1237_;
goto v___jp_1273_;
}
v___jp_1273_:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___y_1277_; uint8_t v___y_1278_; 
v___x_1275_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v___x_1275_, 0, v_e_1233_);
lean_ctor_set(v___x_1275_, 1, v_id_1261_);
lean_ctor_set(v___x_1275_, 2, v_val_1266_);
lean_ctor_set(v___x_1275_, 3, v_val_1269_);
v___x_1276_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1276_, 0, v___x_1272_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
lean_ctor_set_uint8(v___x_1276_, sizeof(void*)*2, v___y_1274_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1276_, v_structId_1262_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
lean_dec(v_structId_1262_);
struct lean_results_1 _res = {v___y_1277_, v___y_1278_};
return _res;
}
}
}
else
{
lean_object* v_val_1281_; lean_object* v___x_1283_; 
v_val_1281_ = lean_ctor_get(v___y_1267_, 0);
lean_inc_n(v_val_1281_, 2);
lean_dec_ref_known(v___y_1267_, 1);
lean_inc(v_val_1266_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set_tag(v___x_1259_, 3);
lean_ctor_set(v___x_1259_, 1, v_val_1281_);
lean_ctor_set(v___x_1259_, 0, v_val_1266_);
v___x_1283_ = v___x_1259_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_val_1266_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_val_1281_);
v___x_1283_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___y_1287_; uint8_t v___y_1288_; 
v___x_1284_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1283_);
v___x_1285_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1285_, 0, v_e_1233_);
lean_ctor_set(v___x_1285_, 1, v_id_1261_);
lean_ctor_set(v___x_1285_, 2, v_val_1266_);
lean_ctor_set(v___x_1285_, 3, v_val_1281_);
v___x_1286_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1286_, 0, v___x_1284_);
lean_ctor_set(v___x_1286_, 1, v___x_1285_);
lean_ctor_set_uint8(v___x_1286_, sizeof(void*)*2, v_strict_1236_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1286_, v_structId_1262_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
lean_dec(v_structId_1262_);
struct lean_results_1 _res = {v___y_1287_, v___y_1288_};
return _res;
}
}
}
else
{
lean_object* v___x_1290_; uint8_t v_tag_1291_; 
lean_dec(v___y_1267_);
lean_dec(v_val_1266_);
lean_dec(v_structId_1262_);
lean_dec(v_id_1261_);
lean_del_object(v___x_1259_);
lean_dec_ref(v_e_1233_);
v___x_1290_ = lean_box(0);
v_tag_1291_ = 0;
struct lean_results_1 _res = {v___x_1290_, v_tag_1291_};
return _res;
}
}
else
{
uint8_t v_tag_1292_; 
lean_dec(v_val_1266_);
lean_dec(v_structId_1262_);
lean_dec(v_id_1261_);
lean_del_object(v___x_1259_);
lean_dec_ref(v_e_1233_);
v_tag_1292_ = 1;
struct lean_results_1 _res = {v___y_1267_, v_tag_1292_};
return _res;
}
}
else
{
lean_object* v___x_1293_; uint8_t v_tag_1294_; 
lean_dec(v___y_1264_);
lean_dec(v_structId_1262_);
lean_dec(v_id_1261_);
lean_del_object(v___x_1259_);
lean_dec(v_fst_1257_);
lean_dec_ref(v_e_1233_);
v___x_1293_ = lean_box(0);
v_tag_1294_ = 0;
struct lean_results_1 _res = {v___x_1293_, v_tag_1294_};
return _res;
}
}
else
{
uint8_t v_tag_1295_; 
lean_dec(v_structId_1262_);
lean_dec(v_id_1261_);
lean_del_object(v___x_1259_);
lean_dec(v_fst_1257_);
lean_dec_ref(v_e_1233_);
v_tag_1295_ = 1;
struct lean_results_1 _res = {v___y_1264_, v_tag_1295_};
return _res;
}
}
}
else
{
uint8_t v_tag_1298_; 
lean_dec(v_fst_1254_);
lean_dec(v___y_1250_);
lean_dec_ref(v_e_1233_);
v_tag_1298_ = 1;
struct lean_results_1 _res = {v___y_1255_, v_tag_1298_};
return _res;
}
}
else
{
uint8_t v_tag_1299_; 
lean_dec(v___y_1250_);
lean_dec_ref(v_rhs_1235_);
lean_dec_ref(v_e_1233_);
v_tag_1299_ = 1;
struct lean_results_1 _res = {v___y_1252_, v_tag_1299_};
return _res;
}
}
else
{
uint8_t v_tag_1300_; 
lean_dec_ref(v_rhs_1235_);
lean_dec_ref(v_lhs_1234_);
lean_dec_ref(v_e_1233_);
v_tag_1300_ = 1;
struct lean_results_1 _res = {v___y_1250_, v_tag_1300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq___boxed(lean_object** _args){
lean_object* v_e_1301_ = _args[0];
lean_object* v_lhs_1302_ = _args[1];
lean_object* v_rhs_1303_ = _args[2];
lean_object* v_strict_1304_ = _args[3];
lean_object* v_eqTrue_1305_ = _args[4];
lean_object* v_a_1306_ = _args[5];
lean_object* v_a_1307_ = _args[6];
lean_object* v_a_1308_ = _args[7];
lean_object* v_a_1309_ = _args[8];
lean_object* v_a_1310_ = _args[9];
lean_object* v_a_1311_ = _args[10];
lean_object* v_a_1312_ = _args[11];
lean_object* v_a_1313_ = _args[12];
lean_object* v_a_1314_ = _args[13];
lean_object* v_a_1315_ = _args[14];
lean_object* v_a_1316_ = _args[15];
lean_object* v_a_1317_ = _args[16];
_start:
{
uint8_t v_strict_boxed_1318_; uint8_t v_eqTrue_boxed_1319_; lean_object* v_res_1320_; 
v_strict_boxed_1318_ = lean_unbox(v_strict_1304_);
v_eqTrue_boxed_1319_ = lean_unbox(v_eqTrue_1305_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(v_e_1301_, v_lhs_1302_, v_rhs_1303_, v_strict_boxed_1318_, v_eqTrue_boxed_1319_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
v_res_1320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1320_, 0, _res.v0);
}
lean_dec(v_a_1316_);
lean_dec_ref(v_a_1315_);
lean_dec(v_a_1314_);
lean_dec_ref(v_a_1313_);
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
lean_dec(v_a_1310_);
lean_dec_ref(v_a_1309_);
lean_dec(v_a_1308_);
lean_dec(v_a_1307_);
lean_dec(v_a_1306_);
return v_res_1320_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(lean_object* v_x_1321_, lean_object* v_x_1322_){
_start:
{
if (!lean_is_scalar(v_x_1321_))
{
if (!lean_is_scalar(v_x_1322_))
{
lean_object* v_val_1326_; lean_object* v_val_1327_; uint8_t v___x_1328_; 
v_val_1326_ = lean_ctor_get(v_x_1321_, 0);
v_val_1327_ = lean_ctor_get(v_x_1322_, 0);
v___x_1328_ = lean_expr_eqv(v_val_1326_, v_val_1327_);
return v___x_1328_;
}
else
{
uint8_t v___x_1325_; 
v___x_1325_ = 0;
return v___x_1325_;
}
}
else
{
if (!lean_is_scalar(v_x_1322_))
{
uint8_t v___x_1324_; 
v___x_1324_ = 0;
return v___x_1324_;
}
else
{
uint8_t v___x_1323_; 
v___x_1323_ = 1;
return v___x_1323_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0___boxed(lean_object* v_x_1329_, lean_object* v_x_1330_){
_start:
{
uint8_t v_res_1331_; lean_object* v_r_1332_; 
v_res_1331_ = l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(v_x_1329_, v_x_1330_);
lean_dec(v_x_1330_);
lean_dec(v_x_1329_);
v_r_1332_ = lean_box(v_res_1331_);
return v_r_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0(lean_object* v___y_1333_, lean_object* v_e_1334_, lean_object* v_s_1335_){
_start:
{
lean_object* v_structs_1336_; lean_object* v_typeIdOf_1337_; lean_object* v_exprToStructId_1338_; lean_object* v_exprToStructIdEntries_1339_; lean_object* v_forbiddenNatModules_1340_; lean_object* v_natStructs_1341_; lean_object* v_natTypeIdOf_1342_; lean_object* v_exprToNatStructId_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v_structs_1336_ = lean_ctor_get(v_s_1335_, 0);
v_typeIdOf_1337_ = lean_ctor_get(v_s_1335_, 1);
v_exprToStructId_1338_ = lean_ctor_get(v_s_1335_, 2);
v_exprToStructIdEntries_1339_ = lean_ctor_get(v_s_1335_, 3);
v_forbiddenNatModules_1340_ = lean_ctor_get(v_s_1335_, 4);
v_natStructs_1341_ = lean_ctor_get(v_s_1335_, 5);
v_natTypeIdOf_1342_ = lean_ctor_get(v_s_1335_, 6);
v_exprToNatStructId_1343_ = lean_ctor_get(v_s_1335_, 7);
v___x_1344_ = lean_array_get_size(v_structs_1336_);
v___x_1345_ = lean_nat_dec_lt(v___y_1333_, v___x_1344_);
if (v___x_1345_ == 0)
{
lean_dec_ref(v_e_1334_);
return v_s_1335_;
}
else
{
lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1407_; 
lean_inc_ref(v_exprToNatStructId_1343_);
lean_inc_ref(v_natTypeIdOf_1342_);
lean_inc_ref(v_natStructs_1341_);
lean_inc_ref(v_forbiddenNatModules_1340_);
lean_inc_ref(v_exprToStructIdEntries_1339_);
lean_inc_ref(v_exprToStructId_1338_);
lean_inc_ref(v_typeIdOf_1337_);
lean_inc_ref(v_structs_1336_);
v_isSharedCheck_1407_ = !lean_is_exclusive(v_s_1335_);
if (v_isSharedCheck_1407_ == 0)
{
lean_object* v_unused_1408_; lean_object* v_unused_1409_; lean_object* v_unused_1410_; lean_object* v_unused_1411_; lean_object* v_unused_1412_; lean_object* v_unused_1413_; lean_object* v_unused_1414_; lean_object* v_unused_1415_; 
v_unused_1408_ = lean_ctor_get(v_s_1335_, 7);
lean_dec(v_unused_1408_);
v_unused_1409_ = lean_ctor_get(v_s_1335_, 6);
lean_dec(v_unused_1409_);
v_unused_1410_ = lean_ctor_get(v_s_1335_, 5);
lean_dec(v_unused_1410_);
v_unused_1411_ = lean_ctor_get(v_s_1335_, 4);
lean_dec(v_unused_1411_);
v_unused_1412_ = lean_ctor_get(v_s_1335_, 3);
lean_dec(v_unused_1412_);
v_unused_1413_ = lean_ctor_get(v_s_1335_, 2);
lean_dec(v_unused_1413_);
v_unused_1414_ = lean_ctor_get(v_s_1335_, 1);
lean_dec(v_unused_1414_);
v_unused_1415_ = lean_ctor_get(v_s_1335_, 0);
lean_dec(v_unused_1415_);
v___x_1347_ = v_s_1335_;
v_isShared_1348_ = v_isSharedCheck_1407_;
goto v_resetjp_1346_;
}
else
{
lean_dec(v_s_1335_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1407_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
lean_object* v_v_1349_; lean_object* v_id_1350_; lean_object* v_ringId_x3f_1351_; lean_object* v_type_1352_; lean_object* v_u_1353_; lean_object* v_intModuleInst_1354_; lean_object* v_leInst_x3f_1355_; lean_object* v_ltInst_x3f_1356_; lean_object* v_lawfulOrderLTInst_x3f_1357_; lean_object* v_isPreorderInst_x3f_1358_; lean_object* v_orderedAddInst_x3f_1359_; lean_object* v_isLinearInst_x3f_1360_; lean_object* v_noNatDivInst_x3f_1361_; lean_object* v_ringInst_x3f_1362_; lean_object* v_commRingInst_x3f_1363_; lean_object* v_orderedRingInst_x3f_1364_; lean_object* v_fieldInst_x3f_1365_; lean_object* v_charInst_x3f_1366_; lean_object* v_zero_1367_; lean_object* v_ofNatZero_1368_; lean_object* v_one_x3f_1369_; lean_object* v_leFn_x3f_1370_; lean_object* v_ltFn_x3f_1371_; lean_object* v_addFn_1372_; lean_object* v_zsmulFn_1373_; lean_object* v_nsmulFn_1374_; lean_object* v_zsmulFn_x3f_1375_; lean_object* v_nsmulFn_x3f_1376_; lean_object* v_homomulFn_x3f_1377_; lean_object* v_subFn_1378_; lean_object* v_negFn_1379_; lean_object* v_vars_1380_; lean_object* v_varMap_1381_; lean_object* v_lowers_1382_; lean_object* v_uppers_1383_; lean_object* v_diseqs_1384_; lean_object* v_assignment_1385_; uint8_t v_caseSplits_1386_; lean_object* v_conflict_x3f_1387_; lean_object* v_diseqSplits_1388_; lean_object* v_elimEqs_1389_; lean_object* v_elimStack_1390_; lean_object* v_occurs_1391_; lean_object* v_ignored_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1406_; 
v_v_1349_ = lean_array_fget(v_structs_1336_, v___y_1333_);
v_id_1350_ = lean_ctor_get(v_v_1349_, 0);
v_ringId_x3f_1351_ = lean_ctor_get(v_v_1349_, 1);
v_type_1352_ = lean_ctor_get(v_v_1349_, 2);
v_u_1353_ = lean_ctor_get(v_v_1349_, 3);
v_intModuleInst_1354_ = lean_ctor_get(v_v_1349_, 4);
v_leInst_x3f_1355_ = lean_ctor_get(v_v_1349_, 5);
v_ltInst_x3f_1356_ = lean_ctor_get(v_v_1349_, 6);
v_lawfulOrderLTInst_x3f_1357_ = lean_ctor_get(v_v_1349_, 7);
v_isPreorderInst_x3f_1358_ = lean_ctor_get(v_v_1349_, 8);
v_orderedAddInst_x3f_1359_ = lean_ctor_get(v_v_1349_, 9);
v_isLinearInst_x3f_1360_ = lean_ctor_get(v_v_1349_, 10);
v_noNatDivInst_x3f_1361_ = lean_ctor_get(v_v_1349_, 11);
v_ringInst_x3f_1362_ = lean_ctor_get(v_v_1349_, 12);
v_commRingInst_x3f_1363_ = lean_ctor_get(v_v_1349_, 13);
v_orderedRingInst_x3f_1364_ = lean_ctor_get(v_v_1349_, 14);
v_fieldInst_x3f_1365_ = lean_ctor_get(v_v_1349_, 15);
v_charInst_x3f_1366_ = lean_ctor_get(v_v_1349_, 16);
v_zero_1367_ = lean_ctor_get(v_v_1349_, 17);
v_ofNatZero_1368_ = lean_ctor_get(v_v_1349_, 18);
v_one_x3f_1369_ = lean_ctor_get(v_v_1349_, 19);
v_leFn_x3f_1370_ = lean_ctor_get(v_v_1349_, 20);
v_ltFn_x3f_1371_ = lean_ctor_get(v_v_1349_, 21);
v_addFn_1372_ = lean_ctor_get(v_v_1349_, 22);
v_zsmulFn_1373_ = lean_ctor_get(v_v_1349_, 23);
v_nsmulFn_1374_ = lean_ctor_get(v_v_1349_, 24);
v_zsmulFn_x3f_1375_ = lean_ctor_get(v_v_1349_, 25);
v_nsmulFn_x3f_1376_ = lean_ctor_get(v_v_1349_, 26);
v_homomulFn_x3f_1377_ = lean_ctor_get(v_v_1349_, 27);
v_subFn_1378_ = lean_ctor_get(v_v_1349_, 28);
v_negFn_1379_ = lean_ctor_get(v_v_1349_, 29);
v_vars_1380_ = lean_ctor_get(v_v_1349_, 30);
v_varMap_1381_ = lean_ctor_get(v_v_1349_, 31);
v_lowers_1382_ = lean_ctor_get(v_v_1349_, 32);
v_uppers_1383_ = lean_ctor_get(v_v_1349_, 33);
v_diseqs_1384_ = lean_ctor_get(v_v_1349_, 34);
v_assignment_1385_ = lean_ctor_get(v_v_1349_, 35);
v_caseSplits_1386_ = lean_ctor_get_uint8(v_v_1349_, sizeof(void*)*42);
v_conflict_x3f_1387_ = lean_ctor_get(v_v_1349_, 36);
v_diseqSplits_1388_ = lean_ctor_get(v_v_1349_, 37);
v_elimEqs_1389_ = lean_ctor_get(v_v_1349_, 38);
v_elimStack_1390_ = lean_ctor_get(v_v_1349_, 39);
v_occurs_1391_ = lean_ctor_get(v_v_1349_, 40);
v_ignored_1392_ = lean_ctor_get(v_v_1349_, 41);
v_isSharedCheck_1406_ = !lean_is_exclusive(v_v_1349_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1394_ = v_v_1349_;
v_isShared_1395_ = v_isSharedCheck_1406_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_ignored_1392_);
lean_inc(v_occurs_1391_);
lean_inc(v_elimStack_1390_);
lean_inc(v_elimEqs_1389_);
lean_inc(v_diseqSplits_1388_);
lean_inc(v_conflict_x3f_1387_);
lean_inc(v_assignment_1385_);
lean_inc(v_diseqs_1384_);
lean_inc(v_uppers_1383_);
lean_inc(v_lowers_1382_);
lean_inc(v_varMap_1381_);
lean_inc(v_vars_1380_);
lean_inc(v_negFn_1379_);
lean_inc(v_subFn_1378_);
lean_inc(v_homomulFn_x3f_1377_);
lean_inc(v_nsmulFn_x3f_1376_);
lean_inc(v_zsmulFn_x3f_1375_);
lean_inc(v_nsmulFn_1374_);
lean_inc(v_zsmulFn_1373_);
lean_inc(v_addFn_1372_);
lean_inc(v_ltFn_x3f_1371_);
lean_inc(v_leFn_x3f_1370_);
lean_inc(v_one_x3f_1369_);
lean_inc(v_ofNatZero_1368_);
lean_inc(v_zero_1367_);
lean_inc(v_charInst_x3f_1366_);
lean_inc(v_fieldInst_x3f_1365_);
lean_inc(v_orderedRingInst_x3f_1364_);
lean_inc(v_commRingInst_x3f_1363_);
lean_inc(v_ringInst_x3f_1362_);
lean_inc(v_noNatDivInst_x3f_1361_);
lean_inc(v_isLinearInst_x3f_1360_);
lean_inc(v_orderedAddInst_x3f_1359_);
lean_inc(v_isPreorderInst_x3f_1358_);
lean_inc(v_lawfulOrderLTInst_x3f_1357_);
lean_inc(v_ltInst_x3f_1356_);
lean_inc(v_leInst_x3f_1355_);
lean_inc(v_intModuleInst_1354_);
lean_inc(v_u_1353_);
lean_inc(v_type_1352_);
lean_inc(v_ringId_x3f_1351_);
lean_inc(v_id_1350_);
lean_dec(v_v_1349_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1406_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v___x_1396_; lean_object* v_xs_x27_1397_; lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1396_ = lean_box(0);
v_xs_x27_1397_ = lean_array_fset(v_structs_1336_, v___y_1333_, v___x_1396_);
v___x_1398_ = l_Lean_PersistentArray_push___redArg(v_ignored_1392_, v_e_1334_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 41, v___x_1398_);
v___x_1400_ = v___x_1394_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_id_1350_);
lean_ctor_set(v_reuseFailAlloc_1405_, 1, v_ringId_x3f_1351_);
lean_ctor_set(v_reuseFailAlloc_1405_, 2, v_type_1352_);
lean_ctor_set(v_reuseFailAlloc_1405_, 3, v_u_1353_);
lean_ctor_set(v_reuseFailAlloc_1405_, 4, v_intModuleInst_1354_);
lean_ctor_set(v_reuseFailAlloc_1405_, 5, v_leInst_x3f_1355_);
lean_ctor_set(v_reuseFailAlloc_1405_, 6, v_ltInst_x3f_1356_);
lean_ctor_set(v_reuseFailAlloc_1405_, 7, v_lawfulOrderLTInst_x3f_1357_);
lean_ctor_set(v_reuseFailAlloc_1405_, 8, v_isPreorderInst_x3f_1358_);
lean_ctor_set(v_reuseFailAlloc_1405_, 9, v_orderedAddInst_x3f_1359_);
lean_ctor_set(v_reuseFailAlloc_1405_, 10, v_isLinearInst_x3f_1360_);
lean_ctor_set(v_reuseFailAlloc_1405_, 11, v_noNatDivInst_x3f_1361_);
lean_ctor_set(v_reuseFailAlloc_1405_, 12, v_ringInst_x3f_1362_);
lean_ctor_set(v_reuseFailAlloc_1405_, 13, v_commRingInst_x3f_1363_);
lean_ctor_set(v_reuseFailAlloc_1405_, 14, v_orderedRingInst_x3f_1364_);
lean_ctor_set(v_reuseFailAlloc_1405_, 15, v_fieldInst_x3f_1365_);
lean_ctor_set(v_reuseFailAlloc_1405_, 16, v_charInst_x3f_1366_);
lean_ctor_set(v_reuseFailAlloc_1405_, 17, v_zero_1367_);
lean_ctor_set(v_reuseFailAlloc_1405_, 18, v_ofNatZero_1368_);
lean_ctor_set(v_reuseFailAlloc_1405_, 19, v_one_x3f_1369_);
lean_ctor_set(v_reuseFailAlloc_1405_, 20, v_leFn_x3f_1370_);
lean_ctor_set(v_reuseFailAlloc_1405_, 21, v_ltFn_x3f_1371_);
lean_ctor_set(v_reuseFailAlloc_1405_, 22, v_addFn_1372_);
lean_ctor_set(v_reuseFailAlloc_1405_, 23, v_zsmulFn_1373_);
lean_ctor_set(v_reuseFailAlloc_1405_, 24, v_nsmulFn_1374_);
lean_ctor_set(v_reuseFailAlloc_1405_, 25, v_zsmulFn_x3f_1375_);
lean_ctor_set(v_reuseFailAlloc_1405_, 26, v_nsmulFn_x3f_1376_);
lean_ctor_set(v_reuseFailAlloc_1405_, 27, v_homomulFn_x3f_1377_);
lean_ctor_set(v_reuseFailAlloc_1405_, 28, v_subFn_1378_);
lean_ctor_set(v_reuseFailAlloc_1405_, 29, v_negFn_1379_);
lean_ctor_set(v_reuseFailAlloc_1405_, 30, v_vars_1380_);
lean_ctor_set(v_reuseFailAlloc_1405_, 31, v_varMap_1381_);
lean_ctor_set(v_reuseFailAlloc_1405_, 32, v_lowers_1382_);
lean_ctor_set(v_reuseFailAlloc_1405_, 33, v_uppers_1383_);
lean_ctor_set(v_reuseFailAlloc_1405_, 34, v_diseqs_1384_);
lean_ctor_set(v_reuseFailAlloc_1405_, 35, v_assignment_1385_);
lean_ctor_set(v_reuseFailAlloc_1405_, 36, v_conflict_x3f_1387_);
lean_ctor_set(v_reuseFailAlloc_1405_, 37, v_diseqSplits_1388_);
lean_ctor_set(v_reuseFailAlloc_1405_, 38, v_elimEqs_1389_);
lean_ctor_set(v_reuseFailAlloc_1405_, 39, v_elimStack_1390_);
lean_ctor_set(v_reuseFailAlloc_1405_, 40, v_occurs_1391_);
lean_ctor_set(v_reuseFailAlloc_1405_, 41, v___x_1398_);
lean_ctor_set_uint8(v_reuseFailAlloc_1405_, sizeof(void*)*42, v_caseSplits_1386_);
v___x_1400_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
lean_object* v___x_1401_; lean_object* v___x_1403_; 
v___x_1401_ = lean_array_fset(v_xs_x27_1397_, v___y_1333_, v___x_1400_);
if (v_isShared_1348_ == 0)
{
lean_ctor_set(v___x_1347_, 0, v___x_1401_);
v___x_1403_ = v___x_1347_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v___x_1401_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v_typeIdOf_1337_);
lean_ctor_set(v_reuseFailAlloc_1404_, 2, v_exprToStructId_1338_);
lean_ctor_set(v_reuseFailAlloc_1404_, 3, v_exprToStructIdEntries_1339_);
lean_ctor_set(v_reuseFailAlloc_1404_, 4, v_forbiddenNatModules_1340_);
lean_ctor_set(v_reuseFailAlloc_1404_, 5, v_natStructs_1341_);
lean_ctor_set(v_reuseFailAlloc_1404_, 6, v_natTypeIdOf_1342_);
lean_ctor_set(v_reuseFailAlloc_1404_, 7, v_exprToNatStructId_1343_);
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
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0___boxed(lean_object* v___y_1416_, lean_object* v_e_1417_, lean_object* v_s_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0(v___y_1416_, v_e_1417_, v_s_1418_);
lean_dec(v___y_1416_);
return v_res_1419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_propagateIneq(lean_object* v_e_1420_, uint8_t v_eqTrue_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_){
_start:
{
lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1424_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
uint8_t v_linarith_1443_; 
v_linarith_1443_ = lean_ctor_get_uint8(v___y_1441_, sizeof(void*)*19 + 24);
lean_dec(v___y_1441_);
if (v_linarith_1443_ == 0)
{
lean_object* v___x_1444_; uint8_t v_tag_1445_; 
lean_dec_ref(v_e_1420_);
v___x_1444_ = lean_box(0);
v_tag_1445_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1445_};
return _res;
}
else
{
lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1446_ = l_Lean_Expr_getAppNumArgs(v_e_1420_);
v___x_1447_ = lean_unsigned_to_nat(4u);
v___x_1448_ = lean_nat_dec_eq(v___x_1446_, v___x_1447_);
if (v___x_1448_ == 0)
{
lean_object* v___x_1449_; uint8_t v_tag_1450_; 
lean_dec(v___x_1446_);
lean_dec_ref(v_e_1420_);
v___x_1449_ = lean_box(0);
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___y_1465_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1485_; uint8_t v___y_1486_; 
v___x_1451_ = lean_unsigned_to_nat(1u);
v___x_1452_ = lean_nat_sub(v___x_1446_, v___x_1451_);
lean_inc(v___x_1452_);
v___x_1453_ = l_Lean_Expr_getRevArg_x21(v_e_1420_, v___x_1452_);
v___x_1454_ = lean_nat_sub(v___x_1452_, v___x_1451_);
lean_dec(v___x_1452_);
v___x_1455_ = l_Lean_Expr_getRevArg_x21(v_e_1420_, v___x_1454_);
v___x_1456_ = lean_unsigned_to_nat(2u);
v___x_1457_ = lean_nat_sub(v___x_1446_, v___x_1456_);
v___x_1458_ = lean_nat_sub(v___x_1457_, v___x_1451_);
lean_dec(v___x_1457_);
v___x_1459_ = l_Lean_Expr_getRevArg_x21(v_e_1420_, v___x_1458_);
v___x_1460_ = lean_unsigned_to_nat(3u);
v___x_1461_ = lean_nat_sub(v___x_1446_, v___x_1460_);
lean_dec(v___x_1446_);
v___x_1462_ = lean_nat_sub(v___x_1461_, v___x_1451_);
lean_dec(v___x_1461_);
v___x_1463_ = l_Lean_Expr_getRevArg_x21(v_e_1420_, v___x_1462_);
lean_inc_ref(v___x_1453_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(v___x_1453_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
if (lean_obj_tag(v___y_1485_) == 1)
{
lean_object* v_val_1487_; lean_object* v___y_1488_; uint8_t v___y_1489_; 
lean_dec_ref(v___x_1453_);
v_val_1487_ = lean_ctor_get(v___y_1485_, 0);
lean_inc(v_val_1487_);
lean_dec_ref_known(v___y_1485_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_val_1487_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
if (v___y_1489_ == 0)
{
lean_object* v_lawfulOrderLTInst_x3f_1490_; lean_object* v_orderedAddInst_x3f_1491_; lean_object* v_leFn_x3f_1492_; lean_object* v_ltFn_x3f_1493_; uint8_t v_strict_1495_; lean_object* v___y_1496_; lean_object* v___y_1497_; lean_object* v___y_1498_; lean_object* v___y_1499_; lean_object* v___y_1500_; lean_object* v___y_1501_; lean_object* v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; uint8_t v___x_1508_; 
v_lawfulOrderLTInst_x3f_1490_ = lean_ctor_get(v___y_1488_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_1490_);
v_orderedAddInst_x3f_1491_ = lean_ctor_get(v___y_1488_, 9);
lean_inc(v_orderedAddInst_x3f_1491_);
v_leFn_x3f_1492_ = lean_ctor_get(v___y_1488_, 20);
lean_inc(v_leFn_x3f_1492_);
v_ltFn_x3f_1493_ = lean_ctor_get(v___y_1488_, 21);
lean_inc(v_ltFn_x3f_1493_);
lean_dec(v___y_1488_);
v___x_1508_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf(v_leFn_x3f_1492_, v___x_1455_);
lean_dec(v_leFn_x3f_1492_);
if (v___x_1508_ == 0)
{
uint8_t v___x_1509_; 
v___x_1509_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf(v_ltFn_x3f_1493_, v___x_1455_);
lean_dec_ref(v___x_1455_);
lean_dec(v_ltFn_x3f_1493_);
if (v___x_1509_ == 0)
{
lean_object* v___x_1510_; uint8_t v_tag_1511_; 
lean_dec(v_orderedAddInst_x3f_1491_);
lean_dec(v_lawfulOrderLTInst_x3f_1490_);
lean_dec(v_val_1487_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v_e_1420_);
v___x_1510_ = lean_box(0);
v_tag_1511_ = 0;
struct lean_results_1 _res = {v___x_1510_, v_tag_1511_};
return _res;
}
else
{
v_strict_1495_ = v___x_1448_;
v___y_1496_ = v_val_1487_;
v___y_1497_ = v_a_1422_;
v___y_1498_ = v_a_1423_;
v___y_1499_ = v_a_1424_;
v___y_1500_ = v_a_1425_;
v___y_1501_ = v_a_1426_;
v___y_1502_ = v_a_1427_;
v___y_1503_ = v_a_1428_;
v___y_1504_ = v_a_1429_;
v___y_1505_ = v_a_1430_;
v___y_1506_ = v_a_1431_;
goto v___jp_1494_;
}
}
else
{
uint8_t v___x_1512_; 
lean_dec(v_ltFn_x3f_1493_);
lean_dec_ref(v___x_1455_);
v___x_1512_ = 0;
v_strict_1495_ = v___x_1512_;
v___y_1496_ = v_val_1487_;
v___y_1497_ = v_a_1422_;
v___y_1498_ = v_a_1423_;
v___y_1499_ = v_a_1424_;
v___y_1500_ = v_a_1425_;
v___y_1501_ = v_a_1426_;
v___y_1502_ = v_a_1427_;
v___y_1503_ = v_a_1428_;
v___y_1504_ = v_a_1429_;
v___y_1505_ = v_a_1430_;
v___y_1506_ = v_a_1431_;
goto v___jp_1494_;
}
v___jp_1494_:
{
lean_object* v___f_1507_; 
lean_inc_ref(v_e_1420_);
lean_inc(v___y_1496_);
v___f_1507_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1507_, 0, v___y_1496_);
lean_closure_set(v___f_1507_, 1, v_e_1420_);
if (!lean_is_scalar(v_orderedAddInst_x3f_1491_))
{
lean_dec_ref_known(v_orderedAddInst_x3f_1491_, 1);
if (v_strict_1495_ == 0)
{
lean_dec_ref(v___f_1507_);
lean_dec(v_lawfulOrderLTInst_x3f_1490_);
v___y_1465_ = v___y_1496_;
v___y_1466_ = v___y_1505_;
v___y_1467_ = v___y_1506_;
v___y_1468_ = v___y_1503_;
v___y_1469_ = v___y_1498_;
v___y_1470_ = v___y_1500_;
v___y_1471_ = v___y_1497_;
v___y_1472_ = v___y_1501_;
v___y_1473_ = v___y_1504_;
v___y_1474_ = v_strict_1495_;
v___y_1475_ = v___y_1499_;
v___y_1476_ = v___y_1502_;
goto v___jp_1464_;
}
else
{
if (!lean_is_scalar(v_lawfulOrderLTInst_x3f_1490_))
{
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_1490_, 1);
lean_dec_ref(v___f_1507_);
v___y_1465_ = v___y_1496_;
v___y_1466_ = v___y_1505_;
v___y_1467_ = v___y_1506_;
v___y_1468_ = v___y_1503_;
v___y_1469_ = v___y_1498_;
v___y_1470_ = v___y_1500_;
v___y_1471_ = v___y_1497_;
v___y_1472_ = v___y_1501_;
v___y_1473_ = v___y_1504_;
v___y_1474_ = v_strict_1495_;
v___y_1475_ = v___y_1499_;
v___y_1476_ = v___y_1502_;
goto v___jp_1464_;
}
else
{
lean_dec(v___y_1496_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v_e_1420_);
v___y_1434_ = v___f_1507_;
v___y_1435_ = v___y_1497_;
goto v___jp_1433_;
}
}
}
else
{
lean_dec(v___y_1496_);
lean_dec(v_lawfulOrderLTInst_x3f_1490_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v_e_1420_);
v___y_1434_ = v___f_1507_;
v___y_1435_ = v___y_1497_;
goto v___jp_1433_;
}
}
}
else
{
uint8_t v_tag_1513_; 
lean_dec(v_val_1487_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v_e_1420_);
v_tag_1513_ = 1;
struct lean_results_1 _res = {v___y_1488_, v_tag_1513_};
return _res;
}
}
else
{
lean_object* v___y_1514_; uint8_t v___y_1515_; 
lean_dec(v___y_1485_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f(v___x_1453_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
if (v___y_1515_ == 0)
{
if (lean_obj_tag(v___y_1514_) == 1)
{
lean_object* v_val_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
v_val_1516_ = lean_ctor_get(v___y_1514_, 0);
lean_inc(v_val_1516_);
lean_dec_ref_known(v___y_1514_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_val_1516_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
lean_object* v_leInst_x3f_1522_; lean_object* v_ltInst_x3f_1523_; lean_object* v_lawfulOrderLTInst_x3f_1524_; lean_object* v_isPreorderInst_x3f_1525_; lean_object* v_orderedAddInst_x3f_1526_; lean_object* v_isLinearInst_x3f_1527_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; uint8_t v___y_1540_; lean_object* v___y_1546_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; uint8_t v___y_1557_; uint8_t v___y_1558_; 
v_leInst_x3f_1522_ = lean_ctor_get(v___y_1517_, 5);
lean_inc(v_leInst_x3f_1522_);
v_ltInst_x3f_1523_ = lean_ctor_get(v___y_1517_, 6);
lean_inc(v_ltInst_x3f_1523_);
v_lawfulOrderLTInst_x3f_1524_ = lean_ctor_get(v___y_1517_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_1524_);
v_isPreorderInst_x3f_1525_ = lean_ctor_get(v___y_1517_, 8);
lean_inc(v_isPreorderInst_x3f_1525_);
v_orderedAddInst_x3f_1526_ = lean_ctor_get(v___y_1517_, 9);
lean_inc(v_orderedAddInst_x3f_1526_);
v_isLinearInst_x3f_1527_ = lean_ctor_get(v___y_1517_, 10);
lean_inc(v_isLinearInst_x3f_1527_);
lean_dec(v___y_1517_);
if (!lean_is_scalar(v_leInst_x3f_1522_))
{
if (!lean_is_scalar(v_isPreorderInst_x3f_1525_))
{
lean_dec_ref_known(v_isPreorderInst_x3f_1525_, 1);
if (!lean_is_scalar(v_orderedAddInst_x3f_1526_))
{
lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1574_; 
v_isSharedCheck_1574_ = !lean_is_exclusive(v_orderedAddInst_x3f_1526_);
if (v_isSharedCheck_1574_ == 0)
{
lean_object* v_unused_1575_; 
v_unused_1575_ = lean_ctor_get(v_orderedAddInst_x3f_1526_, 0);
lean_dec(v_unused_1575_);
v___x_1562_ = v_orderedAddInst_x3f_1526_;
v_isShared_1563_ = v_isSharedCheck_1574_;
goto v_resetjp_1561_;
}
else
{
lean_dec(v_orderedAddInst_x3f_1526_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1574_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
uint8_t v___x_1564_; lean_object* v___x_1566_; 
v___x_1564_ = 0;
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 0, v___x_1455_);
v___x_1566_ = v___x_1562_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v___x_1455_);
v___x_1566_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
uint8_t v___x_1567_; 
v___x_1567_ = l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(v___x_1566_, v_leInst_x3f_1522_);
lean_dec_ref_known(v_leInst_x3f_1522_, 1);
if (v___x_1567_ == 0)
{
uint8_t v___x_1568_; 
v___x_1568_ = l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(v___x_1566_, v_ltInst_x3f_1523_);
lean_dec(v_ltInst_x3f_1523_);
lean_dec_ref(v___x_1566_);
if (v___x_1568_ == 0)
{
lean_object* v___x_1569_; uint8_t v_tag_1570_; 
lean_dec(v_isLinearInst_x3f_1527_);
lean_dec(v_lawfulOrderLTInst_x3f_1524_);
lean_dec(v_val_1516_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v_e_1420_);
v___x_1569_ = lean_box(0);
v_tag_1570_ = 0;
struct lean_results_1 _res = {v___x_1569_, v_tag_1570_};
return _res;
}
else
{
if (!lean_is_scalar(v_lawfulOrderLTInst_x3f_1524_))
{
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_1524_, 1);
v___y_1546_ = v_val_1516_;
v___y_1547_ = v_a_1422_;
v___y_1548_ = v_a_1423_;
v___y_1549_ = v_a_1425_;
v___y_1550_ = v_a_1429_;
v___y_1551_ = v_a_1430_;
v___y_1552_ = v_a_1428_;
v___y_1553_ = v_a_1431_;
v___y_1554_ = v_a_1427_;
v___y_1555_ = v_a_1424_;
v___y_1556_ = v_a_1426_;
v___y_1557_ = v___x_1448_;
v___y_1558_ = v___x_1564_;
goto v___jp_1545_;
}
else
{
lean_object* v___x_1571_; uint8_t v_tag_1572_; 
lean_dec(v_isLinearInst_x3f_1527_);
lean_dec(v_val_1516_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v_e_1420_);
v___x_1571_ = lean_box(0);
v_tag_1572_ = 0;
struct lean_results_1 _res = {v___x_1571_, v_tag_1572_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_1566_);
lean_dec(v_lawfulOrderLTInst_x3f_1524_);
lean_dec(v_ltInst_x3f_1523_);
v___y_1546_ = v_val_1516_;
v___y_1547_ = v_a_1422_;
v___y_1548_ = v_a_1423_;
v___y_1549_ = v_a_1425_;
v___y_1550_ = v_a_1429_;
v___y_1551_ = v_a_1430_;
v___y_1552_ = v_a_1428_;
v___y_1553_ = v_a_1431_;
v___y_1554_ = v_a_1427_;
v___y_1555_ = v_a_1424_;
v___y_1556_ = v_a_1426_;
v___y_1557_ = v___x_1564_;
v___y_1558_ = v___x_1564_;
goto v___jp_1545_;
}
}
}
}
else
{
lean_dec_ref_known(v_leInst_x3f_1522_, 1);
lean_dec(v_isLinearInst_x3f_1527_);
lean_dec(v_lawfulOrderLTInst_x3f_1524_);
lean_dec(v_ltInst_x3f_1523_);
lean_dec(v_val_1516_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v_e_1420_);
goto v___jp_1519_;
}
}
else
{
lean_dec_ref_known(v_leInst_x3f_1522_, 1);
lean_dec(v_isLinearInst_x3f_1527_);
lean_dec(v_orderedAddInst_x3f_1526_);
lean_dec(v_lawfulOrderLTInst_x3f_1524_);
lean_dec(v_ltInst_x3f_1523_);
lean_dec(v_val_1516_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v_e_1420_);
goto v___jp_1519_;
}
}
else
{
lean_dec(v_isLinearInst_x3f_1527_);
lean_dec(v_orderedAddInst_x3f_1526_);
lean_dec(v_isPreorderInst_x3f_1525_);
lean_dec(v_lawfulOrderLTInst_x3f_1524_);
lean_dec(v_ltInst_x3f_1523_);
lean_dec(v_val_1516_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v_e_1420_);
goto v___jp_1519_;
}
v___jp_1519_:
{
lean_object* v___x_1520_; uint8_t v_tag_1521_; 
v___x_1520_ = lean_box(0);
v_tag_1521_ = 0;
struct lean_results_1 _res = {v___x_1520_, v_tag_1521_};
return _res;
}
v___jp_1528_:
{
if (!lean_is_scalar(v_isLinearInst_x3f_1527_))
{
lean_object* v___y_1543_; uint8_t v___y_1544_; 
lean_dec_ref_known(v_isLinearInst_x3f_1527_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(v_e_1420_, v___x_1459_, v___x_1463_, v___y_1540_, v_eqTrue_1421_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1538_, v___y_1532_, v___y_1539_, v___y_1537_, v___y_1535_, v___y_1533_, v___y_1534_, v___y_1536_);
v___y_1543_ = _res.v0;
v___y_1544_ = _res.v1;
}
lean_dec(v___y_1529_);
struct lean_results_1 _res = {v___y_1543_, v___y_1544_};
return _res;
}
else
{
lean_object* v___x_1541_; uint8_t v_tag_1542_; 
lean_dec(v___y_1529_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v_e_1420_);
v___x_1541_ = lean_box(0);
v_tag_1542_ = 0;
struct lean_results_1 _res = {v___x_1541_, v_tag_1542_};
return _res;
}
}
v___jp_1545_:
{
if (v_eqTrue_1421_ == 0)
{
v___y_1529_ = v___y_1546_;
v___y_1530_ = v___y_1547_;
v___y_1531_ = v___y_1548_;
v___y_1532_ = v___y_1549_;
v___y_1533_ = v___y_1550_;
v___y_1534_ = v___y_1551_;
v___y_1535_ = v___y_1552_;
v___y_1536_ = v___y_1553_;
v___y_1537_ = v___y_1554_;
v___y_1538_ = v___y_1555_;
v___y_1539_ = v___y_1556_;
v___y_1540_ = v___y_1557_;
goto v___jp_1528_;
}
else
{
lean_object* v___y_1559_; uint8_t v___y_1560_; 
lean_dec(v_isLinearInst_x3f_1527_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(v_e_1420_, v___x_1459_, v___x_1463_, v___y_1557_, v_eqTrue_1421_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1555_, v___y_1549_, v___y_1556_, v___y_1554_, v___y_1552_, v___y_1550_, v___y_1551_, v___y_1553_);
v___y_1559_ = _res.v0;
v___y_1560_ = _res.v1;
}
lean_dec(v___y_1546_);
struct lean_results_1 _res = {v___y_1559_, v___y_1560_};
return _res;
}
}
}
else
{
uint8_t v_tag_1576_; 
lean_dec(v_val_1516_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v_e_1420_);
v_tag_1576_ = 1;
struct lean_results_1 _res = {v___y_1517_, v_tag_1576_};
return _res;
}
}
else
{
lean_object* v___x_1577_; uint8_t v_tag_1578_; 
lean_dec(v___y_1514_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v_e_1420_);
v___x_1577_ = lean_box(0);
v_tag_1578_ = 0;
struct lean_results_1 _res = {v___x_1577_, v_tag_1578_};
return _res;
}
}
else
{
uint8_t v_tag_1579_; 
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v_e_1420_);
v_tag_1579_ = 1;
struct lean_results_1 _res = {v___y_1514_, v_tag_1579_};
return _res;
}
}
}
else
{
uint8_t v_tag_1580_; 
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v___x_1455_);
lean_dec_ref(v___x_1453_);
lean_dec_ref(v_e_1420_);
v_tag_1580_ = 1;
struct lean_results_1 _res = {v___y_1485_, v_tag_1580_};
return _res;
}
v___jp_1464_:
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(v___y_1465_, v___y_1471_, v___y_1469_, v___y_1475_, v___y_1470_, v___y_1472_, v___y_1476_, v___y_1468_, v___y_1473_, v___y_1466_, v___y_1467_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
uint8_t v___x_1479_; 
v___x_1479_ = lean_unbox(v___y_1477_);
lean_dec(v___y_1477_);
if (v___x_1479_ == 0)
{
lean_object* v___y_1480_; uint8_t v___y_1481_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(v_e_1420_, v___x_1459_, v___x_1463_, v___y_1474_, v_eqTrue_1421_, v___y_1465_, v___y_1471_, v___y_1469_, v___y_1475_, v___y_1470_, v___y_1472_, v___y_1476_, v___y_1468_, v___y_1473_, v___y_1466_, v___y_1467_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
lean_dec(v___y_1465_);
struct lean_results_1 _res = {v___y_1480_, v___y_1481_};
return _res;
}
else
{
lean_object* v___y_1482_; uint8_t v___y_1483_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(v_e_1420_, v___x_1459_, v___x_1463_, v___y_1474_, v_eqTrue_1421_, v___y_1465_, v___y_1471_, v___y_1469_, v___y_1475_, v___y_1470_, v___y_1472_, v___y_1476_, v___y_1468_, v___y_1473_, v___y_1466_, v___y_1467_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
lean_dec(v___y_1465_);
struct lean_results_1 _res = {v___y_1482_, v___y_1483_};
return _res;
}
}
else
{
uint8_t v_tag_1484_; 
lean_dec(v___y_1465_);
lean_dec_ref(v___x_1463_);
lean_dec_ref(v___x_1459_);
lean_dec_ref(v_e_1420_);
v_tag_1484_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1484_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1581_; 
lean_dec_ref(v_e_1420_);
v_tag_1581_ = 1;
struct lean_results_1 _res = {v___y_1441_, v_tag_1581_};
return _res;
}
v___jp_1433_:
{
lean_object* v___x_1436_; lean_object* v___y_1437_; uint8_t v___y_1438_; 
v___x_1436_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1436_, v___y_1434_, v___y_1435_);
v___y_1437_ = _res.v0;
v___y_1438_ = _res.v1;
}
if (v___y_1438_ == 0)
{
lean_object* v___x_1439_; uint8_t v_tag_1440_; 
lean_dec(v___y_1437_);
v___x_1439_ = lean_box(0);
v_tag_1440_ = 0;
struct lean_results_1 _res = {v___x_1439_, v_tag_1440_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1437_, v___y_1438_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___boxed(lean_object* v_e_1582_, lean_object* v_eqTrue_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_){
_start:
{
uint8_t v_eqTrue_boxed_1595_; lean_object* v_res_1596_; 
v_eqTrue_boxed_1595_ = lean_unbox(v_eqTrue_1583_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_propagateIneq(v_e_1582_, v_eqTrue_boxed_1595_, v_a_1584_, v_a_1585_, v_a_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_);
v_res_1596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1596_, 0, _res.v0);
}
lean_dec(v_a_1593_);
lean_dec_ref(v_a_1592_);
lean_dec(v_a_1591_);
lean_dec_ref(v_a_1590_);
lean_dec(v_a_1589_);
lean_dec_ref(v_a_1588_);
lean_dec(v_a_1587_);
lean_dec_ref(v_a_1586_);
lean_dec(v_a_1585_);
lean_dec(v_a_1584_);
return v_res_1596_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Den(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(uint8_t builtin) {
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
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Den(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(uint8_t builtin) {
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
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(builtin);
}
#ifdef __cplusplus
}
#endif
