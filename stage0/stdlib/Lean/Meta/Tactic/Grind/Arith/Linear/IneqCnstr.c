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
lean_object* l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_reify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Expr_norm(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_setInconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_RingIneqCnstr_cleanupDenominators(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_toIntModuleExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`grind linarith` internal error, structure is not an ordered module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind linarith` internal error, structure is not an ordered int module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq___boxed(lean_object**);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(lean_object* v_k_284_, lean_object* v_x_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_298_ = l_Lean_instInhabitedExpr;
v___x_299_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___closed__0);
v___x_300_ = lean_int_dec_eq(v_k_284_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; 
v___x_301_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
if (lean_ptr_tag(v___x_301_) == 0)
{
lean_object* v_a_302_; lean_object* v___x_303_; 
v_a_302_ = lean_ctor_get(v___x_301_, 0);
lean_inc(v_a_302_);
lean_dec_ref_known(v___x_301_, 1);
v___x_303_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
if (lean_ptr_tag(v___x_303_) == 0)
{
lean_object* v_a_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_321_; 
v_a_304_ = lean_ctor_get(v___x_303_, 0);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_321_ == 0)
{
v___x_306_ = v___x_303_;
v_isShared_307_ = v_isSharedCheck_321_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_a_304_);
lean_dec(v___x_303_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_321_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v_vars_308_; lean_object* v_zsmulFn_309_; lean_object* v_size_310_; lean_object* v___x_311_; lean_object* v___y_313_; uint8_t v___x_318_; 
v_vars_308_ = lean_ctor_get(v_a_304_, 30);
lean_inc_ref(v_vars_308_);
lean_dec(v_a_304_);
v_zsmulFn_309_ = lean_ctor_get(v_a_302_, 23);
lean_inc_ref(v_zsmulFn_309_);
lean_dec(v_a_302_);
v_size_310_ = lean_ctor_get(v_vars_308_, 2);
v___x_311_ = l_Lean_mkIntLit(v_k_284_);
v___x_318_ = lean_nat_dec_lt(v_x_285_, v_size_310_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; 
lean_dec_ref(v_vars_308_);
v___x_319_ = l_outOfBounds___redArg(v___x_298_);
v___y_313_ = v___x_319_;
goto v___jp_312_;
}
else
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_PersistentArray_get_x21___redArg(v___x_298_, v_vars_308_, v_x_285_);
lean_dec_ref(v_vars_308_);
v___y_313_ = v___x_320_;
goto v___jp_312_;
}
v___jp_312_:
{
lean_object* v___x_314_; lean_object* v___x_316_; 
v___x_314_ = l_Lean_mkAppB(v_zsmulFn_309_, v___x_311_, v___y_313_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 0, v___x_314_);
v___x_316_ = v___x_306_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_314_);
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
lean_object* v_a_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_329_; 
lean_dec(v_a_302_);
v_a_322_ = lean_ctor_get(v___x_303_, 0);
v_isSharedCheck_329_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_329_ == 0)
{
v___x_324_ = v___x_303_;
v_isShared_325_ = v_isSharedCheck_329_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_a_322_);
lean_dec(v___x_303_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_329_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v___x_327_; 
if (v_isShared_325_ == 0)
{
v___x_327_ = v___x_324_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v_a_322_);
v___x_327_ = v_reuseFailAlloc_328_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
return v___x_327_;
}
}
}
}
else
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_337_; 
v_a_330_ = lean_ctor_get(v___x_301_, 0);
v_isSharedCheck_337_ = !lean_is_exclusive(v___x_301_);
if (v_isSharedCheck_337_ == 0)
{
v___x_332_ = v___x_301_;
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v___x_301_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_335_; 
if (v_isShared_333_ == 0)
{
v___x_335_ = v___x_332_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_a_330_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
}
else
{
lean_object* v___x_338_; 
v___x_338_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
if (lean_ptr_tag(v___x_338_) == 0)
{
lean_object* v_a_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_354_; 
v_a_339_ = lean_ctor_get(v___x_338_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_354_ == 0)
{
v___x_341_ = v___x_338_;
v_isShared_342_ = v_isSharedCheck_354_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_a_339_);
lean_dec(v___x_338_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_354_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v_vars_343_; lean_object* v_size_344_; uint8_t v___x_345_; 
v_vars_343_ = lean_ctor_get(v_a_339_, 30);
lean_inc_ref(v_vars_343_);
lean_dec(v_a_339_);
v_size_344_ = lean_ctor_get(v_vars_343_, 2);
v___x_345_ = lean_nat_dec_lt(v_x_285_, v_size_344_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; lean_object* v___x_348_; 
lean_dec_ref(v_vars_343_);
v___x_346_ = l_outOfBounds___redArg(v___x_298_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 0, v___x_346_);
v___x_348_ = v___x_341_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v___x_346_);
v___x_348_ = v_reuseFailAlloc_349_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
return v___x_348_;
}
}
else
{
lean_object* v___x_350_; lean_object* v___x_352_; 
v___x_350_ = l_Lean_PersistentArray_get_x21___redArg(v___x_298_, v_vars_343_, v_x_285_);
lean_dec_ref(v_vars_343_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 0, v___x_350_);
v___x_352_ = v___x_341_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_350_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
}
else
{
lean_object* v_a_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_362_; 
v_a_355_ = lean_ctor_get(v___x_338_, 0);
v_isSharedCheck_362_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_362_ == 0)
{
v___x_357_ = v___x_338_;
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_a_355_);
lean_dec(v___x_338_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_360_; 
if (v_isShared_358_ == 0)
{
v___x_360_ = v___x_357_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v_a_355_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
return v___x_360_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7___boxed(lean_object* v_k_363_, lean_object* v_x_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(v_k_363_, v_x_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec(v___y_366_);
lean_dec(v___y_365_);
lean_dec(v_x_364_);
lean_dec(v_k_363_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(lean_object* v_p_378_, lean_object* v_acc_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
if (!lean_is_scalar(v_p_378_))
{
lean_object* v_k_393_; lean_object* v_v_394_; lean_object* v_p_395_; lean_object* v___x_396_; 
v_k_393_ = lean_ctor_get(v_p_378_, 0);
v_v_394_ = lean_ctor_get(v_p_378_, 1);
v_p_395_ = lean_ctor_get(v_p_378_, 2);
v___x_396_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
if (lean_ptr_tag(v___x_396_) == 0)
{
lean_object* v_a_397_; lean_object* v___x_398_; 
v_a_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_a_397_);
lean_dec_ref_known(v___x_396_, 1);
v___x_398_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(v_k_393_, v_v_394_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
if (lean_ptr_tag(v___x_398_) == 0)
{
lean_object* v_a_399_; lean_object* v_addFn_400_; lean_object* v___x_401_; 
v_a_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v___x_398_, 1);
v_addFn_400_ = lean_ctor_get(v_a_397_, 22);
lean_inc_ref(v_addFn_400_);
lean_dec(v_a_397_);
v___x_401_ = l_Lean_mkAppB(v_addFn_400_, v_acc_379_, v_a_399_);
v_p_378_ = v_p_395_;
v_acc_379_ = v___x_401_;
goto _start;
}
else
{
lean_dec(v_a_397_);
lean_dec_ref(v_acc_379_);
return v___x_398_;
}
}
else
{
lean_object* v_a_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_410_; 
lean_dec_ref(v_acc_379_);
v_a_403_ = lean_ctor_get(v___x_396_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v___x_396_);
if (v_isSharedCheck_410_ == 0)
{
v___x_405_ = v___x_396_;
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_a_403_);
lean_dec(v___x_396_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_408_; 
if (v_isShared_406_ == 0)
{
v___x_408_ = v___x_405_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_a_403_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
return v___x_408_;
}
}
}
}
else
{
lean_object* v___x_392_; 
v___x_392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_392_, 0, v_acc_379_);
return v___x_392_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8___boxed(lean_object* v_p_411_, lean_object* v_acc_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(v_p_411_, v_acc_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec(v___y_414_);
lean_dec(v___y_413_);
lean_dec(v_p_411_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(lean_object* v_p_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
if (!lean_is_scalar(v_p_426_))
{
lean_object* v_k_457_; lean_object* v_v_458_; lean_object* v_p_459_; lean_object* v___x_460_; 
v_k_457_ = lean_ctor_get(v_p_426_, 0);
v_v_458_ = lean_ctor_get(v_p_426_, 1);
v_p_459_ = lean_ctor_get(v_p_426_, 2);
v___x_460_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__7(v_k_457_, v_v_458_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
if (lean_ptr_tag(v___x_460_) == 0)
{
lean_object* v_a_461_; lean_object* v___x_462_; 
v_a_461_ = lean_ctor_get(v___x_460_, 0);
lean_inc(v_a_461_);
lean_dec_ref_known(v___x_460_, 1);
v___x_462_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2_spec__8(v_p_459_, v_a_461_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
return v___x_462_;
}
else
{
return v___x_460_;
}
}
else
{
lean_object* v___x_439_; 
v___x_439_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
if (lean_ptr_tag(v___x_439_) == 0)
{
lean_object* v_a_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_448_; 
v_a_440_ = lean_ctor_get(v___x_439_, 0);
v_isSharedCheck_448_ = !lean_is_exclusive(v___x_439_);
if (v_isSharedCheck_448_ == 0)
{
v___x_442_ = v___x_439_;
v_isShared_443_ = v_isSharedCheck_448_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_a_440_);
lean_dec(v___x_439_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_448_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v_zero_444_; lean_object* v___x_446_; 
v_zero_444_ = lean_ctor_get(v_a_440_, 17);
lean_inc_ref(v_zero_444_);
lean_dec(v_a_440_);
if (v_isShared_443_ == 0)
{
lean_ctor_set(v___x_442_, 0, v_zero_444_);
v___x_446_ = v___x_442_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_zero_444_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
else
{
lean_object* v_a_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_456_; 
v_a_449_ = lean_ctor_get(v___x_439_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_439_);
if (v_isSharedCheck_456_ == 0)
{
v___x_451_ = v___x_439_;
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_a_449_);
lean_dec(v___x_439_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_454_; 
if (v_isShared_452_ == 0)
{
v___x_454_ = v___x_451_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v_a_449_);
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
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2___boxed(lean_object* v_p_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(v_p_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec(v___y_465_);
lean_dec(v___y_464_);
lean_dec(v_p_463_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(lean_object* v_msgData_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
lean_object* v___x_483_; lean_object* v_env_484_; uint8_t v___x_485_; lean_object* v_env_486_; lean_object* v___x_487_; lean_object* v_toCold_488_; lean_object* v_mctx_489_; lean_object* v_lctx_490_; lean_object* v_options_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_483_ = lean_st_ref_get(v___y_481_);
v_env_484_ = lean_ctor_get(v___x_483_, 0);
lean_inc_ref(v_env_484_);
lean_dec(v___x_483_);
v___x_485_ = 0;
v_env_486_ = l_Lean_Environment_setRecordingDeps(v_env_484_, v___x_485_);
v___x_487_ = lean_st_ref_get(v___y_479_);
v_toCold_488_ = lean_ctor_get(v___y_480_, 0);
v_mctx_489_ = lean_ctor_get(v___x_487_, 0);
lean_inc_ref(v_mctx_489_);
lean_dec(v___x_487_);
v_lctx_490_ = lean_ctor_get(v___y_478_, 2);
v_options_491_ = lean_ctor_get(v_toCold_488_, 2);
lean_inc_ref(v_options_491_);
lean_inc_ref(v_lctx_490_);
v___x_492_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_492_, 0, v_env_486_);
lean_ctor_set(v___x_492_, 1, v_mctx_489_);
lean_ctor_set(v___x_492_, 2, v_lctx_490_);
lean_ctor_set(v___x_492_, 3, v_options_491_);
v___x_493_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_492_);
lean_ctor_set(v___x_493_, 1, v_msgData_477_);
v___x_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2___boxed(lean_object* v_msgData_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(v_msgData_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_msg_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_){
_start:
{
lean_object* v_ref_508_; lean_object* v___x_509_; lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_518_; 
v_ref_508_ = lean_ctor_get(v___y_505_, 2);
v___x_509_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(v_msg_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
v_a_510_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_518_ == 0)
{
v___x_512_ = v___x_509_;
v_isShared_513_ = v_isSharedCheck_518_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_dec(v___x_509_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_518_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_514_; lean_object* v___x_516_; 
lean_inc(v_ref_508_);
v___x_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_514_, 0, v_ref_508_);
lean_ctor_set(v___x_514_, 1, v_a_510_);
if (v_isShared_513_ == 0)
{
lean_ctor_set_tag(v___x_512_, 1);
lean_ctor_set(v___x_512_, 0, v___x_514_);
v___x_516_ = v___x_512_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_msg_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v_msg_519_, v___y_520_, v___y_521_, v___y_522_, v___y_523_);
lean_dec(v___y_523_);
lean_dec_ref(v___y_522_);
lean_dec(v___y_521_);
lean_dec_ref(v___y_520_);
return v_res_525_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1(void){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__0));
v___x_528_ = l_Lean_stringToMessageData(v___x_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_);
if (lean_ptr_tag(v___x_541_) == 0)
{
lean_object* v_a_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_553_; 
v_a_542_ = lean_ctor_get(v___x_541_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_541_);
if (v_isSharedCheck_553_ == 0)
{
v___x_544_ = v___x_541_;
v_isShared_545_ = v_isSharedCheck_553_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_a_542_);
lean_dec(v___x_541_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_553_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v_ltFn_x3f_546_; 
v_ltFn_x3f_546_ = lean_ctor_get(v_a_542_, 21);
lean_inc(v_ltFn_x3f_546_);
lean_dec(v_a_542_);
if (lean_obj_tag(v_ltFn_x3f_546_) == 1)
{
lean_object* v_val_547_; lean_object* v___x_549_; 
v_val_547_ = lean_ctor_get(v_ltFn_x3f_546_, 0);
lean_inc(v_val_547_);
lean_dec_ref_known(v_ltFn_x3f_546_, 1);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 0, v_val_547_);
v___x_549_ = v___x_544_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_val_547_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; 
lean_dec(v_ltFn_x3f_546_);
lean_del_object(v___x_544_);
v___x_551_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___closed__1);
v___x_552_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v___x_551_, v___y_536_, v___y_537_, v___y_538_, v___y_539_);
return v___x_552_;
}
}
}
else
{
lean_object* v_a_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_561_; 
v_a_554_ = lean_ctor_get(v___x_541_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_541_);
if (v_isSharedCheck_561_ == 0)
{
v___x_556_ = v___x_541_;
v_isShared_557_ = v_isSharedCheck_561_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_a_554_);
lean_dec(v___x_541_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_561_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_559_; 
if (v_isShared_557_ == 0)
{
v___x_559_ = v___x_556_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v_a_554_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3___boxed(lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(v___y_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_);
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec_ref(v___y_565_);
lean_dec(v___y_564_);
lean_dec(v___y_563_);
lean_dec(v___y_562_);
return v_res_574_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__0));
v___x_577_ = l_Lean_stringToMessageData(v___x_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_);
if (lean_ptr_tag(v___x_590_) == 0)
{
lean_object* v_a_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_602_; 
v_a_591_ = lean_ctor_get(v___x_590_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_590_);
if (v_isSharedCheck_602_ == 0)
{
v___x_593_ = v___x_590_;
v_isShared_594_ = v_isSharedCheck_602_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_a_591_);
lean_dec(v___x_590_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_602_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v_leFn_x3f_595_; 
v_leFn_x3f_595_ = lean_ctor_get(v_a_591_, 20);
lean_inc(v_leFn_x3f_595_);
lean_dec(v_a_591_);
if (lean_obj_tag(v_leFn_x3f_595_) == 1)
{
lean_object* v_val_596_; lean_object* v___x_598_; 
v_val_596_ = lean_ctor_get(v_leFn_x3f_595_, 0);
lean_inc(v_val_596_);
lean_dec_ref_known(v_leFn_x3f_595_, 1);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 0, v_val_596_);
v___x_598_ = v___x_593_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v_val_596_);
v___x_598_ = v_reuseFailAlloc_599_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
return v___x_598_;
}
}
else
{
lean_object* v___x_600_; lean_object* v___x_601_; 
lean_dec(v_leFn_x3f_595_);
lean_del_object(v___x_593_);
v___x_600_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___closed__1);
v___x_601_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v___x_600_, v___y_585_, v___y_586_, v___y_587_, v___y_588_);
return v___x_601_;
}
}
}
else
{
lean_object* v_a_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_610_; 
v_a_603_ = lean_ctor_get(v___x_590_, 0);
v_isSharedCheck_610_ = !lean_is_exclusive(v___x_590_);
if (v_isSharedCheck_610_ == 0)
{
v___x_605_ = v___x_590_;
v_isShared_606_ = v_isSharedCheck_610_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_a_603_);
lean_dec(v___x_590_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_610_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v___x_608_; 
if (v_isShared_606_ == 0)
{
v___x_608_ = v___x_605_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_a_603_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
return v___x_608_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1___boxed(lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec(v___y_612_);
lean_dec(v___y_611_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(lean_object* v_p_624_, uint8_t v_strict_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
if (v_strict_625_ == 0)
{
lean_object* v___x_638_; 
v___x_638_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1(v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
if (lean_ptr_tag(v___x_638_) == 0)
{
lean_object* v_a_639_; lean_object* v___x_640_; 
v_a_639_ = lean_ctor_get(v___x_638_, 0);
lean_inc(v_a_639_);
lean_dec_ref_known(v___x_638_, 1);
v___x_640_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(v_p_624_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
if (lean_ptr_tag(v___x_640_) == 0)
{
lean_object* v_a_641_; lean_object* v___x_642_; 
v_a_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_a_641_);
lean_dec_ref_known(v___x_640_, 1);
v___x_642_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
if (lean_ptr_tag(v___x_642_) == 0)
{
lean_object* v_a_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_652_; 
v_a_643_ = lean_ctor_get(v___x_642_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v___x_642_);
if (v_isSharedCheck_652_ == 0)
{
v___x_645_ = v___x_642_;
v_isShared_646_ = v_isSharedCheck_652_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_a_643_);
lean_dec(v___x_642_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_652_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v_ofNatZero_647_; lean_object* v___x_648_; lean_object* v___x_650_; 
v_ofNatZero_647_ = lean_ctor_get(v_a_643_, 18);
lean_inc_ref(v_ofNatZero_647_);
lean_dec(v_a_643_);
v___x_648_ = l_Lean_mkAppB(v_a_639_, v_a_641_, v_ofNatZero_647_);
if (v_isShared_646_ == 0)
{
lean_ctor_set(v___x_645_, 0, v___x_648_);
v___x_650_ = v___x_645_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
else
{
lean_object* v_a_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_660_; 
lean_dec(v_a_641_);
lean_dec(v_a_639_);
v_a_653_ = lean_ctor_get(v___x_642_, 0);
v_isSharedCheck_660_ = !lean_is_exclusive(v___x_642_);
if (v_isSharedCheck_660_ == 0)
{
v___x_655_ = v___x_642_;
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_a_653_);
lean_dec(v___x_642_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_658_; 
if (v_isShared_656_ == 0)
{
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_a_653_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
}
}
else
{
lean_dec(v_a_639_);
return v___x_640_;
}
}
else
{
return v___x_638_;
}
}
else
{
lean_object* v___x_661_; 
v___x_661_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__3(v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
if (lean_ptr_tag(v___x_661_) == 0)
{
lean_object* v_a_662_; lean_object* v___x_663_; 
v_a_662_ = lean_ctor_get(v___x_661_, 0);
lean_inc(v_a_662_);
lean_dec_ref_known(v___x_661_, 1);
v___x_663_ = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__2(v_p_624_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
if (lean_ptr_tag(v___x_663_) == 0)
{
lean_object* v_a_664_; lean_object* v___x_665_; 
v_a_664_ = lean_ctor_get(v___x_663_, 0);
lean_inc(v_a_664_);
lean_dec_ref_known(v___x_663_, 1);
v___x_665_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
if (lean_ptr_tag(v___x_665_) == 0)
{
lean_object* v_a_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_675_; 
v_a_666_ = lean_ctor_get(v___x_665_, 0);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_665_);
if (v_isSharedCheck_675_ == 0)
{
v___x_668_ = v___x_665_;
v_isShared_669_ = v_isSharedCheck_675_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_a_666_);
lean_dec(v___x_665_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_675_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v_ofNatZero_670_; lean_object* v___x_671_; lean_object* v___x_673_; 
v_ofNatZero_670_ = lean_ctor_get(v_a_666_, 18);
lean_inc_ref(v_ofNatZero_670_);
lean_dec(v_a_666_);
v___x_671_ = l_Lean_mkAppB(v_a_662_, v_a_664_, v_ofNatZero_670_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 0, v___x_671_);
v___x_673_ = v___x_668_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_671_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
}
else
{
lean_object* v_a_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_683_; 
lean_dec(v_a_664_);
lean_dec(v_a_662_);
v_a_676_ = lean_ctor_get(v___x_665_, 0);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_665_);
if (v_isSharedCheck_683_ == 0)
{
v___x_678_ = v___x_665_;
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_a_676_);
lean_dec(v___x_665_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_a_676_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
}
else
{
lean_dec(v_a_662_);
return v___x_663_;
}
}
else
{
return v___x_661_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0___boxed(lean_object* v_p_684_, lean_object* v_strict_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
uint8_t v_strict_boxed_698_; lean_object* v_res_699_; 
v_strict_boxed_698_ = lean_unbox(v_strict_685_);
v_res_699_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(v_p_684_, v_strict_boxed_698_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec(v___y_687_);
lean_dec(v___y_686_);
lean_dec(v_p_684_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(lean_object* v_c_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_p_713_; uint8_t v_strict_714_; lean_object* v___x_715_; 
v_p_713_ = lean_ctor_get(v_c_700_, 0);
v_strict_714_ = lean_ctor_get_uint8(v_c_700_, sizeof(void*)*2);
v___x_715_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0(v_p_713_, v_strict_714_, v___y_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0___boxed(lean_object* v_c_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
lean_dec(v___y_723_);
lean_dec_ref(v___y_722_);
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
lean_dec(v___y_719_);
lean_dec(v___y_718_);
lean_dec(v___y_717_);
lean_dec_ref(v_c_716_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(lean_object* v_cls_733_, lean_object* v_msg_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v_ref_740_; lean_object* v___x_741_; lean_object* v_a_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_787_; 
v_ref_740_ = lean_ctor_get(v___y_737_, 2);
v___x_741_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1_spec__2(v_msg_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v_a_742_ = lean_ctor_get(v___x_741_, 0);
v_isSharedCheck_787_ = !lean_is_exclusive(v___x_741_);
if (v_isSharedCheck_787_ == 0)
{
v___x_744_ = v___x_741_;
v_isShared_745_ = v_isSharedCheck_787_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_a_742_);
lean_dec(v___x_741_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_787_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_746_; lean_object* v_traceState_747_; lean_object* v_env_748_; lean_object* v_nextMacroScope_749_; lean_object* v_ngen_750_; lean_object* v_auxDeclNGen_751_; lean_object* v_cache_752_; lean_object* v_recordedDeps_753_; lean_object* v_messages_754_; lean_object* v_infoState_755_; lean_object* v_snapshotTasks_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_786_; 
v___x_746_ = lean_st_ref_take(v___y_738_);
v_traceState_747_ = lean_ctor_get(v___x_746_, 4);
v_env_748_ = lean_ctor_get(v___x_746_, 0);
v_nextMacroScope_749_ = lean_ctor_get(v___x_746_, 1);
v_ngen_750_ = lean_ctor_get(v___x_746_, 2);
v_auxDeclNGen_751_ = lean_ctor_get(v___x_746_, 3);
v_cache_752_ = lean_ctor_get(v___x_746_, 5);
v_recordedDeps_753_ = lean_ctor_get(v___x_746_, 6);
v_messages_754_ = lean_ctor_get(v___x_746_, 7);
v_infoState_755_ = lean_ctor_get(v___x_746_, 8);
v_snapshotTasks_756_ = lean_ctor_get(v___x_746_, 9);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_746_);
if (v_isSharedCheck_786_ == 0)
{
v___x_758_ = v___x_746_;
v_isShared_759_ = v_isSharedCheck_786_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_snapshotTasks_756_);
lean_inc(v_infoState_755_);
lean_inc(v_messages_754_);
lean_inc(v_recordedDeps_753_);
lean_inc(v_cache_752_);
lean_inc(v_traceState_747_);
lean_inc(v_auxDeclNGen_751_);
lean_inc(v_ngen_750_);
lean_inc(v_nextMacroScope_749_);
lean_inc(v_env_748_);
lean_dec(v___x_746_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_786_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
uint64_t v_tid_760_; lean_object* v_traces_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_785_; 
v_tid_760_ = lean_ctor_get_uint64(v_traceState_747_, sizeof(void*)*1);
v_traces_761_ = lean_ctor_get(v_traceState_747_, 0);
v_isSharedCheck_785_ = !lean_is_exclusive(v_traceState_747_);
if (v_isSharedCheck_785_ == 0)
{
v___x_763_ = v_traceState_747_;
v_isShared_764_ = v_isSharedCheck_785_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_traces_761_);
lean_dec(v_traceState_747_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_785_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___x_765_; lean_object* v___x_766_; double v___x_767_; uint8_t v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_776_; 
v___x_765_ = lean_box(0);
v___x_766_ = lean_box(0);
v___x_767_ = lean_float_of_bits(0ULL);
v___x_768_ = 0;
v___x_769_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__0));
v___x_770_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_770_, 0, v_cls_733_);
lean_ctor_set(v___x_770_, 1, v___x_766_);
lean_ctor_set(v___x_770_, 2, v___x_769_);
lean_ctor_set_float(v___x_770_, sizeof(void*)*3, v___x_767_);
lean_ctor_set_float(v___x_770_, sizeof(void*)*3 + 8, v___x_767_);
lean_ctor_set_uint8(v___x_770_, sizeof(void*)*3 + 16, v___x_768_);
v___x_771_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___closed__1));
v___x_772_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_772_, 0, v___x_770_);
lean_ctor_set(v___x_772_, 1, v_a_742_);
lean_ctor_set(v___x_772_, 2, v___x_771_);
lean_inc(v_ref_740_);
v___x_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_773_, 0, v_ref_740_);
lean_ctor_set(v___x_773_, 1, v___x_772_);
v___x_774_ = l_Lean_PersistentArray_push___redArg(v_traces_761_, v___x_773_);
if (v_isShared_764_ == 0)
{
lean_ctor_set(v___x_763_, 0, v___x_774_);
v___x_776_ = v___x_763_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_774_);
lean_ctor_set_uint64(v_reuseFailAlloc_784_, sizeof(void*)*1, v_tid_760_);
v___x_776_ = v_reuseFailAlloc_784_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_778_; 
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 4, v___x_776_);
v___x_778_ = v___x_758_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_env_748_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_nextMacroScope_749_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_ngen_750_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v_auxDeclNGen_751_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_783_, 5, v_cache_752_);
lean_ctor_set(v_reuseFailAlloc_783_, 6, v_recordedDeps_753_);
lean_ctor_set(v_reuseFailAlloc_783_, 7, v_messages_754_);
lean_ctor_set(v_reuseFailAlloc_783_, 8, v_infoState_755_);
lean_ctor_set(v_reuseFailAlloc_783_, 9, v_snapshotTasks_756_);
v___x_778_ = v_reuseFailAlloc_783_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
lean_object* v___x_779_; lean_object* v___x_781_; 
v___x_779_ = lean_st_ref_put(v___y_738_, v___x_778_);
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v___x_765_);
v___x_781_ = v___x_744_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v___x_765_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg___boxed(lean_object* v_cls_788_, lean_object* v_msg_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v_cls_788_, v_msg_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
return v_res_795_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0(void){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_796_ = lean_unsigned_to_nat(0u);
v___x_797_ = lean_nat_to_int(v___x_796_);
return v___x_797_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8(void){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_809_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5));
v___x_810_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_811_ = l_Lean_Name_append(v___x_810_, v___x_809_);
return v___x_811_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11(void){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_817_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10));
v___x_818_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_819_ = l_Lean_Name_append(v___x_818_, v___x_817_);
return v___x_819_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14(void){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_826_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13));
v___x_827_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_828_ = l_Lean_Name_append(v___x_827_, v___x_826_);
return v___x_828_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16(void){
_start:
{
lean_object* v_cls_833_; lean_object* v___x_834_; lean_object* v___x_835_; 
v_cls_833_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15));
v___x_834_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__7));
v___x_835_ = l_Lean_Name_append(v___x_834_, v_cls_833_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(lean_object* v_c_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_){
_start:
{
lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; lean_object* v___y_867_; lean_object* v___y_868_; lean_object* v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v_toCold_926_; lean_object* v_options_927_; lean_object* v_inheritedTraceOptions_928_; uint8_t v_hasTrace_929_; lean_object* v___y_931_; lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; 
v_toCold_926_ = lean_ctor_get(v_a_846_, 0);
v_options_927_ = lean_ctor_get(v_toCold_926_, 2);
v_inheritedTraceOptions_928_ = lean_ctor_get(v_toCold_926_, 11);
v_hasTrace_929_ = lean_ctor_get_uint8(v_options_927_, sizeof(void*)*1);
if (v_hasTrace_929_ == 0)
{
v___y_931_ = v_a_837_;
v___y_932_ = v_a_838_;
v___y_933_ = v_a_839_;
v___y_934_ = v_a_840_;
v___y_935_ = v_a_841_;
v___y_936_ = v_a_842_;
v___y_937_ = v_a_843_;
v___y_938_ = v_a_844_;
v___y_939_ = v_a_845_;
v___y_940_ = v_a_846_;
v___y_941_ = v_a_847_;
goto v___jp_930_;
}
else
{
lean_object* v_cls_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v_cls_1005_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__15));
v___x_1006_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__16);
v___x_1007_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_928_, v_options_927_, v___x_1006_);
if (v___x_1007_ == 0)
{
v___y_931_ = v_a_837_;
v___y_932_ = v_a_838_;
v___y_933_ = v_a_839_;
v___y_934_ = v_a_840_;
v___y_935_ = v_a_841_;
v___y_936_ = v_a_842_;
v___y_937_ = v_a_843_;
v___y_938_ = v_a_844_;
v___y_939_ = v_a_845_;
v___y_940_ = v_a_846_;
v___y_941_ = v_a_847_;
goto v___jp_930_;
}
else
{
lean_object* v___x_1008_; 
v___x_1008_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_);
if (lean_ptr_tag(v___x_1008_) == 0)
{
lean_object* v_a_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v_a_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_a_1009_);
lean_dec_ref_known(v___x_1008_, 1);
v___x_1010_ = l_Lean_MessageData_ofExpr(v_a_1009_);
v___x_1011_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v_cls_1005_, v___x_1010_, v_a_844_, v_a_845_, v_a_846_, v_a_847_);
if (lean_ptr_tag(v___x_1011_) == 0)
{
lean_dec_ref_known(v___x_1011_, 1);
v___y_931_ = v_a_837_;
v___y_932_ = v_a_838_;
v___y_933_ = v_a_839_;
v___y_934_ = v_a_840_;
v___y_935_ = v_a_841_;
v___y_936_ = v_a_842_;
v___y_937_ = v_a_843_;
v___y_938_ = v_a_844_;
v___y_939_ = v_a_845_;
v___y_940_ = v_a_846_;
v___y_941_ = v_a_847_;
goto v___jp_930_;
}
else
{
lean_dec_ref(v_c_836_);
return v___x_1011_;
}
}
else
{
lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1019_; 
lean_dec_ref(v_c_836_);
v_a_1012_ = lean_ctor_get(v___x_1008_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_1008_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1014_ = v___x_1008_;
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v___x_1008_);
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
}
v___jp_849_:
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = lean_box(0);
v___x_851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
return v___x_851_;
}
v___jp_852_:
{
lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_864_, 0, v_c_836_);
v___x_865_ = l_Lean_Meta_Grind_Arith_Linear_setInconsistent(v___x_864_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_);
return v___x_865_;
}
v___jp_866_:
{
lean_object* v___x_879_; 
v___x_879_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(v_c_836_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
if (lean_ptr_tag(v___x_879_) == 0)
{
lean_object* v_a_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_892_; 
v_a_880_ = lean_ctor_get(v___x_879_, 0);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_892_ == 0)
{
v___x_882_ = v___x_879_;
v_isShared_883_ = v_isSharedCheck_892_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_a_880_);
lean_dec(v___x_879_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_892_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
uint8_t v___x_884_; uint8_t v___x_885_; uint8_t v___x_886_; 
v___x_884_ = 0;
v___x_885_ = lean_unbox(v_a_880_);
lean_dec(v_a_880_);
v___x_886_ = l_Lean_instBEqLBool_beq(v___x_885_, v___x_884_);
if (v___x_886_ == 0)
{
lean_object* v___x_887_; lean_object* v___x_889_; 
lean_dec(v___y_867_);
v___x_887_ = lean_box(0);
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 0, v___x_887_);
v___x_889_ = v___x_882_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_887_);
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
lean_object* v___x_891_; 
lean_del_object(v___x_882_);
v___x_891_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v___y_867_, v___y_868_, v___y_869_);
return v___x_891_;
}
}
}
else
{
lean_object* v_a_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_900_; 
lean_dec(v___y_867_);
v_a_893_ = lean_ctor_get(v___x_879_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_900_ == 0)
{
v___x_895_ = v___x_879_;
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_a_893_);
lean_dec(v___x_879_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_898_; 
if (v_isShared_896_ == 0)
{
v___x_898_ = v___x_895_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_a_893_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
}
}
v___jp_901_:
{
lean_object* v___f_917_; lean_object* v___f_918_; lean_object* v___x_919_; 
lean_inc(v___y_902_);
lean_inc_ref_n(v_c_836_, 2);
lean_inc_n(v___y_906_, 2);
v___f_917_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__0___boxed), 4, 3);
lean_closure_set(v___f_917_, 0, v___y_906_);
lean_closure_set(v___f_917_, 1, v_c_836_);
lean_closure_set(v___f_917_, 2, v___y_902_);
v___f_918_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___lam__1___boxed), 4, 3);
lean_closure_set(v___f_918_, 0, v___y_906_);
lean_closure_set(v___f_918_, 1, v_c_836_);
lean_closure_set(v___f_918_, 2, v___y_902_);
v___x_919_ = l_Lean_Grind_Linarith_Poly_updateOccs(v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
if (lean_ptr_tag(v___x_919_) == 0)
{
lean_object* v___x_920_; uint8_t v___x_921_; 
lean_dec_ref_known(v___x_919_, 1);
v___x_920_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__0);
v___x_921_ = lean_int_dec_lt(v___y_903_, v___x_920_);
lean_dec(v___y_903_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; lean_object* v___x_923_; 
lean_dec_ref(v___f_917_);
v___x_922_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_923_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_922_, v___f_918_, v___y_907_);
if (lean_ptr_tag(v___x_923_) == 0)
{
lean_dec_ref_known(v___x_923_, 1);
v___y_867_ = v___y_904_;
v___y_868_ = v___y_906_;
v___y_869_ = v___y_907_;
v___y_870_ = v___y_908_;
v___y_871_ = v___y_909_;
v___y_872_ = v___y_910_;
v___y_873_ = v___y_911_;
v___y_874_ = v___y_912_;
v___y_875_ = v___y_913_;
v___y_876_ = v___y_914_;
v___y_877_ = v___y_915_;
v___y_878_ = v___y_916_;
goto v___jp_866_;
}
else
{
lean_dec(v___y_904_);
lean_dec_ref(v_c_836_);
return v___x_923_;
}
}
else
{
lean_object* v___x_924_; lean_object* v___x_925_; 
lean_dec_ref(v___f_918_);
v___x_924_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_925_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_924_, v___f_917_, v___y_907_);
if (lean_ptr_tag(v___x_925_) == 0)
{
lean_dec_ref_known(v___x_925_, 1);
v___y_867_ = v___y_904_;
v___y_868_ = v___y_906_;
v___y_869_ = v___y_907_;
v___y_870_ = v___y_908_;
v___y_871_ = v___y_909_;
v___y_872_ = v___y_910_;
v___y_873_ = v___y_911_;
v___y_874_ = v___y_912_;
v___y_875_ = v___y_913_;
v___y_876_ = v___y_914_;
v___y_877_ = v___y_915_;
v___y_878_ = v___y_916_;
goto v___jp_866_;
}
else
{
lean_dec(v___y_904_);
lean_dec_ref(v_c_836_);
return v___x_925_;
}
}
}
else
{
lean_dec_ref(v___f_918_);
lean_dec_ref(v___f_917_);
lean_dec(v___y_904_);
lean_dec(v___y_903_);
lean_dec_ref(v_c_836_);
return v___x_919_;
}
}
v___jp_930_:
{
lean_object* v_p_942_; 
v_p_942_ = lean_ctor_get(v_c_836_, 0);
if (!lean_is_scalar(v_p_942_))
{
lean_object* v_toCold_982_; lean_object* v_options_983_; uint8_t v_hasTrace_984_; 
v_toCold_982_ = lean_ctor_get(v___y_940_, 0);
v_options_983_ = lean_ctor_get(v_toCold_982_, 2);
v_hasTrace_984_ = lean_ctor_get_uint8(v_options_983_, sizeof(void*)*1);
if (v_hasTrace_984_ == 0)
{
lean_object* v_k_985_; lean_object* v_v_986_; 
v_k_985_ = lean_ctor_get(v_p_942_, 0);
v_v_986_ = lean_ctor_get(v_p_942_, 1);
lean_inc_ref(v_p_942_);
lean_inc(v_k_985_);
lean_inc_n(v_v_986_, 2);
v___y_902_ = v_v_986_;
v___y_903_ = v_k_985_;
v___y_904_ = v_v_986_;
v___y_905_ = v_p_942_;
v___y_906_ = v___y_931_;
v___y_907_ = v___y_932_;
v___y_908_ = v___y_933_;
v___y_909_ = v___y_934_;
v___y_910_ = v___y_935_;
v___y_911_ = v___y_936_;
v___y_912_ = v___y_937_;
v___y_913_ = v___y_938_;
v___y_914_ = v___y_939_;
v___y_915_ = v___y_940_;
v___y_916_ = v___y_941_;
goto v___jp_901_;
}
else
{
lean_object* v_k_987_; lean_object* v_v_988_; lean_object* v_inheritedTraceOptions_989_; lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v___x_992_; 
v_k_987_ = lean_ctor_get(v_p_942_, 0);
v_v_988_ = lean_ctor_get(v_p_942_, 1);
v_inheritedTraceOptions_989_ = lean_ctor_get(v_toCold_982_, 11);
v___x_990_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__13));
v___x_991_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__14);
v___x_992_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_989_, v_options_983_, v___x_991_);
if (v___x_992_ == 0)
{
lean_inc_ref(v_p_942_);
lean_inc(v_k_987_);
lean_inc_n(v_v_988_, 2);
v___y_902_ = v_v_988_;
v___y_903_ = v_k_987_;
v___y_904_ = v_v_988_;
v___y_905_ = v_p_942_;
v___y_906_ = v___y_931_;
v___y_907_ = v___y_932_;
v___y_908_ = v___y_933_;
v___y_909_ = v___y_934_;
v___y_910_ = v___y_935_;
v___y_911_ = v___y_936_;
v___y_912_ = v___y_937_;
v___y_913_ = v___y_938_;
v___y_914_ = v___y_939_;
v___y_915_ = v___y_940_;
v___y_916_ = v___y_941_;
goto v___jp_901_;
}
else
{
lean_object* v___x_993_; 
v___x_993_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_836_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
if (lean_ptr_tag(v___x_993_) == 0)
{
lean_object* v_a_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v_a_994_ = lean_ctor_get(v___x_993_, 0);
lean_inc(v_a_994_);
lean_dec_ref_known(v___x_993_, 1);
v___x_995_ = l_Lean_MessageData_ofExpr(v_a_994_);
v___x_996_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v___x_990_, v___x_995_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
if (lean_ptr_tag(v___x_996_) == 0)
{
lean_dec_ref_known(v___x_996_, 1);
lean_inc_ref(v_p_942_);
lean_inc(v_k_987_);
lean_inc_n(v_v_988_, 2);
v___y_902_ = v_v_988_;
v___y_903_ = v_k_987_;
v___y_904_ = v_v_988_;
v___y_905_ = v_p_942_;
v___y_906_ = v___y_931_;
v___y_907_ = v___y_932_;
v___y_908_ = v___y_933_;
v___y_909_ = v___y_934_;
v___y_910_ = v___y_935_;
v___y_911_ = v___y_936_;
v___y_912_ = v___y_937_;
v___y_913_ = v___y_938_;
v___y_914_ = v___y_939_;
v___y_915_ = v___y_940_;
v___y_916_ = v___y_941_;
goto v___jp_901_;
}
else
{
lean_dec_ref(v_c_836_);
return v___x_996_;
}
}
else
{
lean_object* v_a_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1004_; 
lean_dec_ref(v_c_836_);
v_a_997_ = lean_ctor_get(v___x_993_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_993_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_999_ = v___x_993_;
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_a_997_);
lean_dec(v___x_993_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1002_; 
if (v_isShared_1000_ == 0)
{
v___x_1002_ = v___x_999_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_a_997_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
}
}
}
else
{
uint8_t v_strict_943_; 
v_strict_943_ = lean_ctor_get_uint8(v_c_836_, sizeof(void*)*2);
if (v_strict_943_ == 0)
{
lean_object* v_toCold_944_; lean_object* v_options_945_; uint8_t v_hasTrace_946_; 
v_toCold_944_ = lean_ctor_get(v___y_940_, 0);
v_options_945_ = lean_ctor_get(v_toCold_944_, 2);
v_hasTrace_946_ = lean_ctor_get_uint8(v_options_945_, sizeof(void*)*1);
if (v_hasTrace_946_ == 0)
{
lean_dec_ref(v_c_836_);
goto v___jp_849_;
}
else
{
lean_object* v_inheritedTraceOptions_947_; lean_object* v___x_948_; lean_object* v___x_949_; uint8_t v___x_950_; 
v_inheritedTraceOptions_947_ = lean_ctor_get(v_toCold_944_, 11);
v___x_948_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__5));
v___x_949_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__8);
v___x_950_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_947_, v_options_945_, v___x_949_);
if (v___x_950_ == 0)
{
lean_dec_ref(v_c_836_);
goto v___jp_849_;
}
else
{
lean_object* v___x_951_; 
v___x_951_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_836_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
lean_dec_ref(v_c_836_);
if (lean_ptr_tag(v___x_951_) == 0)
{
lean_object* v_a_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v_a_952_ = lean_ctor_get(v___x_951_, 0);
lean_inc(v_a_952_);
lean_dec_ref_known(v___x_951_, 1);
v___x_953_ = l_Lean_MessageData_ofExpr(v_a_952_);
v___x_954_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v___x_948_, v___x_953_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
return v___x_954_;
}
else
{
lean_object* v_a_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_962_; 
v_a_955_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_962_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_962_ == 0)
{
v___x_957_ = v___x_951_;
v_isShared_958_ = v_isSharedCheck_962_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_a_955_);
lean_dec(v___x_951_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_962_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_960_; 
if (v_isShared_958_ == 0)
{
v___x_960_ = v___x_957_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_a_955_);
v___x_960_ = v_reuseFailAlloc_961_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
return v___x_960_;
}
}
}
}
}
}
else
{
lean_object* v_toCold_963_; lean_object* v_options_964_; uint8_t v_hasTrace_965_; 
v_toCold_963_ = lean_ctor_get(v___y_940_, 0);
v_options_964_ = lean_ctor_get(v_toCold_963_, 2);
v_hasTrace_965_ = lean_ctor_get_uint8(v_options_964_, sizeof(void*)*1);
if (v_hasTrace_965_ == 0)
{
v___y_853_ = v___y_931_;
v___y_854_ = v___y_932_;
v___y_855_ = v___y_933_;
v___y_856_ = v___y_934_;
v___y_857_ = v___y_935_;
v___y_858_ = v___y_936_;
v___y_859_ = v___y_937_;
v___y_860_ = v___y_938_;
v___y_861_ = v___y_939_;
v___y_862_ = v___y_940_;
v___y_863_ = v___y_941_;
goto v___jp_852_;
}
else
{
lean_object* v_inheritedTraceOptions_966_; lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v_inheritedTraceOptions_966_ = lean_ctor_get(v_toCold_963_, 11);
v___x_967_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__10));
v___x_968_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___closed__11);
v___x_969_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_966_, v_options_964_, v___x_968_);
if (v___x_969_ == 0)
{
v___y_853_ = v___y_931_;
v___y_854_ = v___y_932_;
v___y_855_ = v___y_933_;
v___y_856_ = v___y_934_;
v___y_857_ = v___y_935_;
v___y_858_ = v___y_936_;
v___y_859_ = v___y_937_;
v___y_860_ = v___y_938_;
v___y_861_ = v___y_939_;
v___y_862_ = v___y_940_;
v___y_863_ = v___y_941_;
goto v___jp_852_;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0(v_c_836_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
if (lean_ptr_tag(v___x_970_) == 0)
{
lean_object* v_a_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_a_971_ = lean_ctor_get(v___x_970_, 0);
lean_inc(v_a_971_);
lean_dec_ref_known(v___x_970_, 1);
v___x_972_ = l_Lean_MessageData_ofExpr(v_a_971_);
v___x_973_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v___x_967_, v___x_972_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
if (lean_ptr_tag(v___x_973_) == 0)
{
lean_dec_ref_known(v___x_973_, 1);
v___y_853_ = v___y_931_;
v___y_854_ = v___y_932_;
v___y_855_ = v___y_933_;
v___y_856_ = v___y_934_;
v___y_857_ = v___y_935_;
v___y_858_ = v___y_936_;
v___y_859_ = v___y_937_;
v___y_860_ = v___y_938_;
v___y_861_ = v___y_939_;
v___y_862_ = v___y_940_;
v___y_863_ = v___y_941_;
goto v___jp_852_;
}
else
{
lean_dec_ref(v_c_836_);
return v___x_973_;
}
}
else
{
lean_object* v_a_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_981_; 
lean_dec_ref(v_c_836_);
v_a_974_ = lean_ctor_get(v___x_970_, 0);
v_isSharedCheck_981_ = !lean_is_exclusive(v___x_970_);
if (v_isSharedCheck_981_ == 0)
{
v___x_976_ = v___x_970_;
v_isShared_977_ = v_isSharedCheck_981_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_a_974_);
lean_dec(v___x_970_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_981_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v___x_979_; 
if (v_isShared_977_ == 0)
{
v___x_979_ = v___x_976_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v_a_974_);
v___x_979_ = v_reuseFailAlloc_980_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
return v___x_979_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert___boxed(lean_object* v_c_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v_c_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_);
lean_dec(v_a_1031_);
lean_dec_ref(v_a_1030_);
lean_dec(v_a_1029_);
lean_dec_ref(v_a_1028_);
lean_dec(v_a_1027_);
lean_dec_ref(v_a_1026_);
lean_dec(v_a_1025_);
lean_dec_ref(v_a_1024_);
lean_dec(v_a_1023_);
lean_dec(v_a_1022_);
lean_dec(v_a_1021_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1(lean_object* v_cls_1034_, lean_object* v_msg_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___redArg(v_cls_1034_, v_msg_1035_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1___boxed(lean_object* v_cls_1049_, lean_object* v_msg_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v_res_1063_; 
v_res_1063_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__1(v_cls_1049_, v_msg_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_);
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec(v___y_1051_);
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b1_1064_, lean_object* v_msg_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___x_1078_; 
v___x_1078_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___redArg(v_msg_1065_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b1_1079_, lean_object* v_msg_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_res_1093_; 
v_res_1093_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert_spec__0_spec__0_spec__1_spec__5(v_00_u03b1_1079_, v_msg_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec(v___y_1081_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0(lean_object* v_a_1094_, lean_object* v_e_1095_, lean_object* v_s_1096_){
_start:
{
lean_object* v_structs_1097_; lean_object* v_typeIdOf_1098_; lean_object* v_exprToStructId_1099_; lean_object* v_exprToStructIdEntries_1100_; lean_object* v_forbiddenNatModules_1101_; lean_object* v_natStructs_1102_; lean_object* v_natTypeIdOf_1103_; lean_object* v_exprToNatStructId_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v_structs_1097_ = lean_ctor_get(v_s_1096_, 0);
v_typeIdOf_1098_ = lean_ctor_get(v_s_1096_, 1);
v_exprToStructId_1099_ = lean_ctor_get(v_s_1096_, 2);
v_exprToStructIdEntries_1100_ = lean_ctor_get(v_s_1096_, 3);
v_forbiddenNatModules_1101_ = lean_ctor_get(v_s_1096_, 4);
v_natStructs_1102_ = lean_ctor_get(v_s_1096_, 5);
v_natTypeIdOf_1103_ = lean_ctor_get(v_s_1096_, 6);
v_exprToNatStructId_1104_ = lean_ctor_get(v_s_1096_, 7);
v___x_1105_ = lean_array_get_size(v_structs_1097_);
v___x_1106_ = lean_nat_dec_lt(v_a_1094_, v___x_1105_);
if (v___x_1106_ == 0)
{
lean_dec_ref(v_e_1095_);
return v_s_1096_;
}
else
{
lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1168_; 
lean_inc_ref(v_exprToNatStructId_1104_);
lean_inc_ref(v_natTypeIdOf_1103_);
lean_inc_ref(v_natStructs_1102_);
lean_inc_ref(v_forbiddenNatModules_1101_);
lean_inc_ref(v_exprToStructIdEntries_1100_);
lean_inc_ref(v_exprToStructId_1099_);
lean_inc_ref(v_typeIdOf_1098_);
lean_inc_ref(v_structs_1097_);
v_isSharedCheck_1168_ = !lean_is_exclusive(v_s_1096_);
if (v_isSharedCheck_1168_ == 0)
{
lean_object* v_unused_1169_; lean_object* v_unused_1170_; lean_object* v_unused_1171_; lean_object* v_unused_1172_; lean_object* v_unused_1173_; lean_object* v_unused_1174_; lean_object* v_unused_1175_; lean_object* v_unused_1176_; 
v_unused_1169_ = lean_ctor_get(v_s_1096_, 7);
lean_dec(v_unused_1169_);
v_unused_1170_ = lean_ctor_get(v_s_1096_, 6);
lean_dec(v_unused_1170_);
v_unused_1171_ = lean_ctor_get(v_s_1096_, 5);
lean_dec(v_unused_1171_);
v_unused_1172_ = lean_ctor_get(v_s_1096_, 4);
lean_dec(v_unused_1172_);
v_unused_1173_ = lean_ctor_get(v_s_1096_, 3);
lean_dec(v_unused_1173_);
v_unused_1174_ = lean_ctor_get(v_s_1096_, 2);
lean_dec(v_unused_1174_);
v_unused_1175_ = lean_ctor_get(v_s_1096_, 1);
lean_dec(v_unused_1175_);
v_unused_1176_ = lean_ctor_get(v_s_1096_, 0);
lean_dec(v_unused_1176_);
v___x_1108_ = v_s_1096_;
v_isShared_1109_ = v_isSharedCheck_1168_;
goto v_resetjp_1107_;
}
else
{
lean_dec(v_s_1096_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1168_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v_v_1110_; lean_object* v_id_1111_; lean_object* v_ringId_x3f_1112_; lean_object* v_type_1113_; lean_object* v_u_1114_; lean_object* v_intModuleInst_1115_; lean_object* v_leInst_x3f_1116_; lean_object* v_ltInst_x3f_1117_; lean_object* v_lawfulOrderLTInst_x3f_1118_; lean_object* v_isPreorderInst_x3f_1119_; lean_object* v_orderedAddInst_x3f_1120_; lean_object* v_isLinearInst_x3f_1121_; lean_object* v_noNatDivInst_x3f_1122_; lean_object* v_ringInst_x3f_1123_; lean_object* v_commRingInst_x3f_1124_; lean_object* v_orderedRingInst_x3f_1125_; lean_object* v_fieldInst_x3f_1126_; lean_object* v_charInst_x3f_1127_; lean_object* v_zero_1128_; lean_object* v_ofNatZero_1129_; lean_object* v_one_x3f_1130_; lean_object* v_leFn_x3f_1131_; lean_object* v_ltFn_x3f_1132_; lean_object* v_addFn_1133_; lean_object* v_zsmulFn_1134_; lean_object* v_nsmulFn_1135_; lean_object* v_zsmulFn_x3f_1136_; lean_object* v_nsmulFn_x3f_1137_; lean_object* v_homomulFn_x3f_1138_; lean_object* v_subFn_1139_; lean_object* v_negFn_1140_; lean_object* v_vars_1141_; lean_object* v_varMap_1142_; lean_object* v_lowers_1143_; lean_object* v_uppers_1144_; lean_object* v_diseqs_1145_; lean_object* v_assignment_1146_; uint8_t v_caseSplits_1147_; lean_object* v_conflict_x3f_1148_; lean_object* v_diseqSplits_1149_; lean_object* v_elimEqs_1150_; lean_object* v_elimStack_1151_; lean_object* v_occurs_1152_; lean_object* v_ignored_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1167_; 
v_v_1110_ = lean_array_fget(v_structs_1097_, v_a_1094_);
v_id_1111_ = lean_ctor_get(v_v_1110_, 0);
v_ringId_x3f_1112_ = lean_ctor_get(v_v_1110_, 1);
v_type_1113_ = lean_ctor_get(v_v_1110_, 2);
v_u_1114_ = lean_ctor_get(v_v_1110_, 3);
v_intModuleInst_1115_ = lean_ctor_get(v_v_1110_, 4);
v_leInst_x3f_1116_ = lean_ctor_get(v_v_1110_, 5);
v_ltInst_x3f_1117_ = lean_ctor_get(v_v_1110_, 6);
v_lawfulOrderLTInst_x3f_1118_ = lean_ctor_get(v_v_1110_, 7);
v_isPreorderInst_x3f_1119_ = lean_ctor_get(v_v_1110_, 8);
v_orderedAddInst_x3f_1120_ = lean_ctor_get(v_v_1110_, 9);
v_isLinearInst_x3f_1121_ = lean_ctor_get(v_v_1110_, 10);
v_noNatDivInst_x3f_1122_ = lean_ctor_get(v_v_1110_, 11);
v_ringInst_x3f_1123_ = lean_ctor_get(v_v_1110_, 12);
v_commRingInst_x3f_1124_ = lean_ctor_get(v_v_1110_, 13);
v_orderedRingInst_x3f_1125_ = lean_ctor_get(v_v_1110_, 14);
v_fieldInst_x3f_1126_ = lean_ctor_get(v_v_1110_, 15);
v_charInst_x3f_1127_ = lean_ctor_get(v_v_1110_, 16);
v_zero_1128_ = lean_ctor_get(v_v_1110_, 17);
v_ofNatZero_1129_ = lean_ctor_get(v_v_1110_, 18);
v_one_x3f_1130_ = lean_ctor_get(v_v_1110_, 19);
v_leFn_x3f_1131_ = lean_ctor_get(v_v_1110_, 20);
v_ltFn_x3f_1132_ = lean_ctor_get(v_v_1110_, 21);
v_addFn_1133_ = lean_ctor_get(v_v_1110_, 22);
v_zsmulFn_1134_ = lean_ctor_get(v_v_1110_, 23);
v_nsmulFn_1135_ = lean_ctor_get(v_v_1110_, 24);
v_zsmulFn_x3f_1136_ = lean_ctor_get(v_v_1110_, 25);
v_nsmulFn_x3f_1137_ = lean_ctor_get(v_v_1110_, 26);
v_homomulFn_x3f_1138_ = lean_ctor_get(v_v_1110_, 27);
v_subFn_1139_ = lean_ctor_get(v_v_1110_, 28);
v_negFn_1140_ = lean_ctor_get(v_v_1110_, 29);
v_vars_1141_ = lean_ctor_get(v_v_1110_, 30);
v_varMap_1142_ = lean_ctor_get(v_v_1110_, 31);
v_lowers_1143_ = lean_ctor_get(v_v_1110_, 32);
v_uppers_1144_ = lean_ctor_get(v_v_1110_, 33);
v_diseqs_1145_ = lean_ctor_get(v_v_1110_, 34);
v_assignment_1146_ = lean_ctor_get(v_v_1110_, 35);
v_caseSplits_1147_ = lean_ctor_get_uint8(v_v_1110_, sizeof(void*)*42);
v_conflict_x3f_1148_ = lean_ctor_get(v_v_1110_, 36);
v_diseqSplits_1149_ = lean_ctor_get(v_v_1110_, 37);
v_elimEqs_1150_ = lean_ctor_get(v_v_1110_, 38);
v_elimStack_1151_ = lean_ctor_get(v_v_1110_, 39);
v_occurs_1152_ = lean_ctor_get(v_v_1110_, 40);
v_ignored_1153_ = lean_ctor_get(v_v_1110_, 41);
v_isSharedCheck_1167_ = !lean_is_exclusive(v_v_1110_);
if (v_isSharedCheck_1167_ == 0)
{
v___x_1155_ = v_v_1110_;
v_isShared_1156_ = v_isSharedCheck_1167_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_ignored_1153_);
lean_inc(v_occurs_1152_);
lean_inc(v_elimStack_1151_);
lean_inc(v_elimEqs_1150_);
lean_inc(v_diseqSplits_1149_);
lean_inc(v_conflict_x3f_1148_);
lean_inc(v_assignment_1146_);
lean_inc(v_diseqs_1145_);
lean_inc(v_uppers_1144_);
lean_inc(v_lowers_1143_);
lean_inc(v_varMap_1142_);
lean_inc(v_vars_1141_);
lean_inc(v_negFn_1140_);
lean_inc(v_subFn_1139_);
lean_inc(v_homomulFn_x3f_1138_);
lean_inc(v_nsmulFn_x3f_1137_);
lean_inc(v_zsmulFn_x3f_1136_);
lean_inc(v_nsmulFn_1135_);
lean_inc(v_zsmulFn_1134_);
lean_inc(v_addFn_1133_);
lean_inc(v_ltFn_x3f_1132_);
lean_inc(v_leFn_x3f_1131_);
lean_inc(v_one_x3f_1130_);
lean_inc(v_ofNatZero_1129_);
lean_inc(v_zero_1128_);
lean_inc(v_charInst_x3f_1127_);
lean_inc(v_fieldInst_x3f_1126_);
lean_inc(v_orderedRingInst_x3f_1125_);
lean_inc(v_commRingInst_x3f_1124_);
lean_inc(v_ringInst_x3f_1123_);
lean_inc(v_noNatDivInst_x3f_1122_);
lean_inc(v_isLinearInst_x3f_1121_);
lean_inc(v_orderedAddInst_x3f_1120_);
lean_inc(v_isPreorderInst_x3f_1119_);
lean_inc(v_lawfulOrderLTInst_x3f_1118_);
lean_inc(v_ltInst_x3f_1117_);
lean_inc(v_leInst_x3f_1116_);
lean_inc(v_intModuleInst_1115_);
lean_inc(v_u_1114_);
lean_inc(v_type_1113_);
lean_inc(v_ringId_x3f_1112_);
lean_inc(v_id_1111_);
lean_dec(v_v_1110_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1167_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1157_; lean_object* v_xs_x27_1158_; lean_object* v___x_1159_; lean_object* v___x_1161_; 
v___x_1157_ = lean_box(0);
v_xs_x27_1158_ = lean_array_fset(v_structs_1097_, v_a_1094_, v___x_1157_);
v___x_1159_ = l_Lean_PersistentArray_push___redArg(v_ignored_1153_, v_e_1095_);
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 41, v___x_1159_);
v___x_1161_ = v___x_1155_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v_id_1111_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_ringId_x3f_1112_);
lean_ctor_set(v_reuseFailAlloc_1166_, 2, v_type_1113_);
lean_ctor_set(v_reuseFailAlloc_1166_, 3, v_u_1114_);
lean_ctor_set(v_reuseFailAlloc_1166_, 4, v_intModuleInst_1115_);
lean_ctor_set(v_reuseFailAlloc_1166_, 5, v_leInst_x3f_1116_);
lean_ctor_set(v_reuseFailAlloc_1166_, 6, v_ltInst_x3f_1117_);
lean_ctor_set(v_reuseFailAlloc_1166_, 7, v_lawfulOrderLTInst_x3f_1118_);
lean_ctor_set(v_reuseFailAlloc_1166_, 8, v_isPreorderInst_x3f_1119_);
lean_ctor_set(v_reuseFailAlloc_1166_, 9, v_orderedAddInst_x3f_1120_);
lean_ctor_set(v_reuseFailAlloc_1166_, 10, v_isLinearInst_x3f_1121_);
lean_ctor_set(v_reuseFailAlloc_1166_, 11, v_noNatDivInst_x3f_1122_);
lean_ctor_set(v_reuseFailAlloc_1166_, 12, v_ringInst_x3f_1123_);
lean_ctor_set(v_reuseFailAlloc_1166_, 13, v_commRingInst_x3f_1124_);
lean_ctor_set(v_reuseFailAlloc_1166_, 14, v_orderedRingInst_x3f_1125_);
lean_ctor_set(v_reuseFailAlloc_1166_, 15, v_fieldInst_x3f_1126_);
lean_ctor_set(v_reuseFailAlloc_1166_, 16, v_charInst_x3f_1127_);
lean_ctor_set(v_reuseFailAlloc_1166_, 17, v_zero_1128_);
lean_ctor_set(v_reuseFailAlloc_1166_, 18, v_ofNatZero_1129_);
lean_ctor_set(v_reuseFailAlloc_1166_, 19, v_one_x3f_1130_);
lean_ctor_set(v_reuseFailAlloc_1166_, 20, v_leFn_x3f_1131_);
lean_ctor_set(v_reuseFailAlloc_1166_, 21, v_ltFn_x3f_1132_);
lean_ctor_set(v_reuseFailAlloc_1166_, 22, v_addFn_1133_);
lean_ctor_set(v_reuseFailAlloc_1166_, 23, v_zsmulFn_1134_);
lean_ctor_set(v_reuseFailAlloc_1166_, 24, v_nsmulFn_1135_);
lean_ctor_set(v_reuseFailAlloc_1166_, 25, v_zsmulFn_x3f_1136_);
lean_ctor_set(v_reuseFailAlloc_1166_, 26, v_nsmulFn_x3f_1137_);
lean_ctor_set(v_reuseFailAlloc_1166_, 27, v_homomulFn_x3f_1138_);
lean_ctor_set(v_reuseFailAlloc_1166_, 28, v_subFn_1139_);
lean_ctor_set(v_reuseFailAlloc_1166_, 29, v_negFn_1140_);
lean_ctor_set(v_reuseFailAlloc_1166_, 30, v_vars_1141_);
lean_ctor_set(v_reuseFailAlloc_1166_, 31, v_varMap_1142_);
lean_ctor_set(v_reuseFailAlloc_1166_, 32, v_lowers_1143_);
lean_ctor_set(v_reuseFailAlloc_1166_, 33, v_uppers_1144_);
lean_ctor_set(v_reuseFailAlloc_1166_, 34, v_diseqs_1145_);
lean_ctor_set(v_reuseFailAlloc_1166_, 35, v_assignment_1146_);
lean_ctor_set(v_reuseFailAlloc_1166_, 36, v_conflict_x3f_1148_);
lean_ctor_set(v_reuseFailAlloc_1166_, 37, v_diseqSplits_1149_);
lean_ctor_set(v_reuseFailAlloc_1166_, 38, v_elimEqs_1150_);
lean_ctor_set(v_reuseFailAlloc_1166_, 39, v_elimStack_1151_);
lean_ctor_set(v_reuseFailAlloc_1166_, 40, v_occurs_1152_);
lean_ctor_set(v_reuseFailAlloc_1166_, 41, v___x_1159_);
lean_ctor_set_uint8(v_reuseFailAlloc_1166_, sizeof(void*)*42, v_caseSplits_1147_);
v___x_1161_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1162_; lean_object* v___x_1164_; 
v___x_1162_ = lean_array_fset(v_xs_x27_1158_, v_a_1094_, v___x_1161_);
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 0, v___x_1162_);
v___x_1164_ = v___x_1108_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v___x_1162_);
lean_ctor_set(v_reuseFailAlloc_1165_, 1, v_typeIdOf_1098_);
lean_ctor_set(v_reuseFailAlloc_1165_, 2, v_exprToStructId_1099_);
lean_ctor_set(v_reuseFailAlloc_1165_, 3, v_exprToStructIdEntries_1100_);
lean_ctor_set(v_reuseFailAlloc_1165_, 4, v_forbiddenNatModules_1101_);
lean_ctor_set(v_reuseFailAlloc_1165_, 5, v_natStructs_1102_);
lean_ctor_set(v_reuseFailAlloc_1165_, 6, v_natTypeIdOf_1103_);
lean_ctor_set(v_reuseFailAlloc_1165_, 7, v_exprToNatStructId_1104_);
v___x_1164_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
return v___x_1164_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed(lean_object* v_a_1177_, lean_object* v_e_1178_, lean_object* v_s_1179_){
_start:
{
lean_object* v_res_1180_; 
v_res_1180_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0(v_a_1177_, v_e_1178_, v_s_1179_);
lean_dec(v_a_1177_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(lean_object* v_e_1181_, lean_object* v_lhs_1182_, lean_object* v_rhs_1183_, uint8_t v_strict_1184_, uint8_t v_eqTrue_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_){
_start:
{
lean_object* v___f_1198_; uint8_t v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
lean_inc_ref(v_e_1181_);
lean_inc(v_a_1186_);
v___f_1198_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1198_, 0, v_a_1186_);
lean_closure_set(v___f_1198_, 1, v_e_1181_);
v___x_1202_ = 0;
v___x_1203_ = lean_box(v___x_1202_);
v___x_1204_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_1204_, 0, v_lhs_1182_);
lean_closure_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_1204_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1205_) == 0)
{
lean_object* v_a_1206_; lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1368_; 
v_a_1206_ = lean_ctor_get(v___x_1205_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1205_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1208_ = v___x_1205_;
v_isShared_1209_ = v_isSharedCheck_1368_;
goto v_resetjp_1207_;
}
else
{
lean_inc(v_a_1206_);
lean_dec(v___x_1205_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1368_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
if (lean_obj_tag(v_a_1206_) == 1)
{
lean_object* v_val_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; 
lean_del_object(v___x_1208_);
v_val_1210_ = lean_ctor_get(v_a_1206_, 0);
lean_inc(v_val_1210_);
lean_dec_ref_known(v_a_1206_, 1);
v___x_1211_ = lean_box(v___x_1202_);
v___x_1212_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_reify_x3f___boxed), 14, 2);
lean_closure_set(v___x_1212_, 0, v_rhs_1183_);
lean_closure_set(v___x_1212_, 1, v___x_1211_);
v___x_1213_ = l_Lean_Meta_Grind_Arith_Linear_withRingM___redArg(v___x_1212_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1213_) == 0)
{
lean_object* v_a_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1355_; 
v_a_1214_ = lean_ctor_get(v___x_1213_, 0);
v_isSharedCheck_1355_ = !lean_is_exclusive(v___x_1213_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1216_ = v___x_1213_;
v_isShared_1217_ = v_isSharedCheck_1355_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_a_1214_);
lean_dec(v___x_1213_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1355_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
if (lean_obj_tag(v_a_1214_) == 1)
{
lean_object* v_val_1218_; lean_object* v___x_1219_; 
lean_del_object(v___x_1216_);
v_val_1218_ = lean_ctor_get(v_a_1214_, 0);
lean_inc(v_val_1218_);
lean_dec_ref_known(v_a_1214_, 1);
v___x_1219_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_1181_, v_a_1187_);
if (lean_ptr_tag(v___x_1219_) == 0)
{
if (v_eqTrue_1185_ == 0)
{
lean_object* v_a_1220_; lean_object* v___x_1221_; 
v_a_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_a_1220_);
lean_dec_ref_known(v___x_1219_, 1);
v___x_1221_ = l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1221_) == 0)
{
lean_object* v_a_1222_; uint8_t v___x_1223_; 
v_a_1222_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_a_1222_);
lean_dec_ref_known(v___x_1221_, 1);
v___x_1223_ = lean_unbox(v_a_1222_);
lean_dec(v_a_1222_);
if (v___x_1223_ == 0)
{
lean_dec(v_a_1220_);
lean_dec(v_val_1218_);
lean_dec(v_val_1210_);
lean_dec_ref(v_e_1181_);
goto v___jp_1199_;
}
else
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1224_) == 0)
{
lean_object* v_a_1225_; uint8_t v___x_1226_; 
v_a_1225_ = lean_ctor_get(v___x_1224_, 0);
lean_inc(v_a_1225_);
lean_dec_ref_known(v___x_1224_, 1);
v___x_1226_ = lean_unbox(v_a_1225_);
if (v___x_1226_ == 0)
{
lean_dec(v_a_1225_);
lean_dec(v_a_1220_);
lean_dec(v_val_1218_);
lean_dec(v_val_1210_);
lean_dec_ref(v_e_1181_);
goto v___jp_1199_;
}
else
{
lean_object* v___x_1227_; lean_object* v___x_1228_; uint8_t v___y_1230_; 
lean_dec_ref(v___f_1198_);
lean_inc(v_val_1210_);
lean_inc(v_val_1218_);
v___x_1227_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1227_, 0, v_val_1218_);
lean_ctor_set(v___x_1227_, 1, v_val_1210_);
v___x_1228_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_1227_);
if (v_strict_1184_ == 0)
{
uint8_t v___x_1277_; 
v___x_1277_ = lean_unbox(v_a_1225_);
lean_dec(v_a_1225_);
v___y_1230_ = v___x_1277_;
goto v___jp_1229_;
}
else
{
lean_dec(v_a_1225_);
v___y_1230_ = v_eqTrue_1185_;
goto v___jp_1229_;
}
v___jp_1229_:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1231_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1231_, 0, v_e_1181_);
lean_ctor_set(v___x_1231_, 1, v_val_1210_);
lean_ctor_set(v___x_1231_, 2, v_val_1218_);
v___x_1232_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1232_, 0, v___x_1228_);
lean_ctor_set(v___x_1232_, 1, v___x_1231_);
lean_ctor_set_uint8(v___x_1232_, sizeof(void*)*2, v___y_1230_);
v___x_1233_ = l_Lean_Meta_Grind_Arith_Linear_RingIneqCnstr_cleanupDenominators(v___x_1232_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1233_) == 0)
{
lean_object* v_a_1234_; lean_object* v_p_1235_; lean_object* v___x_1236_; 
v_a_1234_ = lean_ctor_get(v___x_1233_, 0);
lean_inc(v_a_1234_);
lean_dec_ref_known(v___x_1233_, 1);
v_p_1235_ = lean_ctor_get(v_a_1234_, 0);
lean_inc_ref(v_p_1235_);
v___x_1236_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_1235_, v_a_1220_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1236_) == 0)
{
lean_object* v_a_1237_; lean_object* v___x_1238_; 
v_a_1237_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_a_1237_);
lean_dec_ref_known(v___x_1236_, 1);
v___x_1238_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_1237_, v___x_1202_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1252_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1241_ = v___x_1238_;
v_isShared_1242_ = v_isSharedCheck_1252_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_a_1239_);
lean_dec(v___x_1238_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1252_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
if (lean_obj_tag(v_a_1239_) == 1)
{
lean_object* v_val_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
lean_del_object(v___x_1241_);
v_val_1243_ = lean_ctor_get(v_a_1239_, 0);
lean_inc_n(v_val_1243_, 2);
lean_dec_ref_known(v_a_1239_, 1);
v___x_1244_ = l_Lean_Grind_Linarith_Expr_norm(v_val_1243_);
v___x_1245_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1245_, 0, v_a_1234_);
lean_ctor_set(v___x_1245_, 1, v_val_1243_);
v___x_1246_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1246_, 0, v___x_1244_);
lean_ctor_set(v___x_1246_, 1, v___x_1245_);
lean_ctor_set_uint8(v___x_1246_, sizeof(void*)*2, v___y_1230_);
v___x_1247_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1246_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
return v___x_1247_;
}
else
{
lean_object* v___x_1248_; lean_object* v___x_1250_; 
lean_dec(v_a_1239_);
lean_dec(v_a_1234_);
v___x_1248_ = lean_box(0);
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 0, v___x_1248_);
v___x_1250_ = v___x_1241_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v___x_1248_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
}
}
else
{
lean_object* v_a_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1260_; 
lean_dec(v_a_1234_);
v_a_1253_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1260_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1260_ == 0)
{
v___x_1255_ = v___x_1238_;
v_isShared_1256_ = v_isSharedCheck_1260_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_a_1253_);
lean_dec(v___x_1238_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1260_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___x_1258_; 
if (v_isShared_1256_ == 0)
{
v___x_1258_ = v___x_1255_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_a_1253_);
v___x_1258_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
return v___x_1258_;
}
}
}
}
else
{
lean_object* v_a_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1268_; 
lean_dec(v_a_1234_);
v_a_1261_ = lean_ctor_get(v___x_1236_, 0);
v_isSharedCheck_1268_ = !lean_is_exclusive(v___x_1236_);
if (v_isSharedCheck_1268_ == 0)
{
v___x_1263_ = v___x_1236_;
v_isShared_1264_ = v_isSharedCheck_1268_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_a_1261_);
lean_dec(v___x_1236_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1268_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v___x_1266_; 
if (v_isShared_1264_ == 0)
{
v___x_1266_ = v___x_1263_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v_a_1261_);
v___x_1266_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
return v___x_1266_;
}
}
}
}
else
{
lean_object* v_a_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1276_; 
lean_dec(v_a_1220_);
v_a_1269_ = lean_ctor_get(v___x_1233_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1233_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1271_ = v___x_1233_;
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_a_1269_);
lean_dec(v___x_1233_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1274_; 
if (v_isShared_1272_ == 0)
{
v___x_1274_ = v___x_1271_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_a_1269_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
}
}
else
{
lean_object* v_a_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1285_; 
lean_dec(v_a_1220_);
lean_dec(v_val_1218_);
lean_dec(v_val_1210_);
lean_dec_ref(v___f_1198_);
lean_dec_ref(v_e_1181_);
v_a_1278_ = lean_ctor_get(v___x_1224_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1224_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1280_ = v___x_1224_;
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_a_1278_);
lean_dec(v___x_1224_);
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
else
{
lean_object* v_a_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1293_; 
lean_dec(v_a_1220_);
lean_dec(v_val_1218_);
lean_dec(v_val_1210_);
lean_dec_ref(v___f_1198_);
lean_dec_ref(v_e_1181_);
v_a_1286_ = lean_ctor_get(v___x_1221_, 0);
v_isSharedCheck_1293_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1288_ = v___x_1221_;
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_a_1286_);
lean_dec(v___x_1221_);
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
else
{
lean_object* v_a_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
lean_dec_ref(v___f_1198_);
v_a_1294_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_a_1294_);
lean_dec_ref_known(v___x_1219_, 1);
lean_inc(v_val_1218_);
lean_inc(v_val_1210_);
v___x_1295_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1295_, 0, v_val_1210_);
lean_ctor_set(v___x_1295_, 1, v_val_1218_);
v___x_1296_ = l_Lean_Grind_CommRing_Expr_toPoly(v___x_1295_);
v___x_1297_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1297_, 0, v_e_1181_);
lean_ctor_set(v___x_1297_, 1, v_val_1210_);
lean_ctor_set(v___x_1297_, 2, v_val_1218_);
v___x_1298_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1298_, 0, v___x_1296_);
lean_ctor_set(v___x_1298_, 1, v___x_1297_);
lean_ctor_set_uint8(v___x_1298_, sizeof(void*)*2, v_strict_1184_);
v___x_1299_ = l_Lean_Meta_Grind_Arith_Linear_RingIneqCnstr_cleanupDenominators(v___x_1298_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1299_) == 0)
{
lean_object* v_a_1300_; lean_object* v_p_1301_; lean_object* v___x_1302_; 
v_a_1300_ = lean_ctor_get(v___x_1299_, 0);
lean_inc(v_a_1300_);
lean_dec_ref_known(v___x_1299_, 1);
v_p_1301_ = lean_ctor_get(v_a_1300_, 0);
lean_inc_ref(v_p_1301_);
v___x_1302_ = l_Lean_Grind_CommRing_Poly_toIntModuleExpr(v_p_1301_, v_a_1294_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1302_) == 0)
{
lean_object* v_a_1303_; lean_object* v___x_1304_; 
v_a_1303_ = lean_ctor_get(v___x_1302_, 0);
lean_inc(v_a_1303_);
lean_dec_ref_known(v___x_1302_, 1);
v___x_1304_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_a_1303_, v___x_1202_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
if (lean_ptr_tag(v___x_1304_) == 0)
{
lean_object* v_a_1305_; lean_object* v___x_1307_; uint8_t v_isShared_1308_; uint8_t v_isSharedCheck_1318_; 
v_a_1305_ = lean_ctor_get(v___x_1304_, 0);
v_isSharedCheck_1318_ = !lean_is_exclusive(v___x_1304_);
if (v_isSharedCheck_1318_ == 0)
{
v___x_1307_ = v___x_1304_;
v_isShared_1308_ = v_isSharedCheck_1318_;
goto v_resetjp_1306_;
}
else
{
lean_inc(v_a_1305_);
lean_dec(v___x_1304_);
v___x_1307_ = lean_box(0);
v_isShared_1308_ = v_isSharedCheck_1318_;
goto v_resetjp_1306_;
}
v_resetjp_1306_:
{
if (lean_obj_tag(v_a_1305_) == 1)
{
lean_object* v_val_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
lean_del_object(v___x_1307_);
v_val_1309_ = lean_ctor_get(v_a_1305_, 0);
lean_inc_n(v_val_1309_, 2);
lean_dec_ref_known(v_a_1305_, 1);
v___x_1310_ = l_Lean_Grind_Linarith_Expr_norm(v_val_1309_);
v___x_1311_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1311_, 0, v_a_1300_);
lean_ctor_set(v___x_1311_, 1, v_val_1309_);
v___x_1312_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1312_, 0, v___x_1310_);
lean_ctor_set(v___x_1312_, 1, v___x_1311_);
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*2, v_strict_1184_);
v___x_1313_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1312_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
return v___x_1313_;
}
else
{
lean_object* v___x_1314_; lean_object* v___x_1316_; 
lean_dec(v_a_1305_);
lean_dec(v_a_1300_);
v___x_1314_ = lean_box(0);
if (v_isShared_1308_ == 0)
{
lean_ctor_set(v___x_1307_, 0, v___x_1314_);
v___x_1316_ = v___x_1307_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v___x_1314_);
v___x_1316_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
return v___x_1316_;
}
}
}
}
else
{
lean_object* v_a_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1326_; 
lean_dec(v_a_1300_);
v_a_1319_ = lean_ctor_get(v___x_1304_, 0);
v_isSharedCheck_1326_ = !lean_is_exclusive(v___x_1304_);
if (v_isSharedCheck_1326_ == 0)
{
v___x_1321_ = v___x_1304_;
v_isShared_1322_ = v_isSharedCheck_1326_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_a_1319_);
lean_dec(v___x_1304_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1326_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___x_1324_; 
if (v_isShared_1322_ == 0)
{
v___x_1324_ = v___x_1321_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_a_1319_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
}
else
{
lean_object* v_a_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1334_; 
lean_dec(v_a_1300_);
v_a_1327_ = lean_ctor_get(v___x_1302_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1302_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1329_ = v___x_1302_;
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_a_1327_);
lean_dec(v___x_1302_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1332_; 
if (v_isShared_1330_ == 0)
{
v___x_1332_ = v___x_1329_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_a_1327_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
return v___x_1332_;
}
}
}
}
else
{
lean_object* v_a_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1342_; 
lean_dec(v_a_1294_);
v_a_1335_ = lean_ctor_get(v___x_1299_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v___x_1299_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1337_ = v___x_1299_;
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_a_1335_);
lean_dec(v___x_1299_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___x_1340_; 
if (v_isShared_1338_ == 0)
{
v___x_1340_ = v___x_1337_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_a_1335_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
return v___x_1340_;
}
}
}
}
}
else
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1350_; 
lean_dec(v_val_1218_);
lean_dec(v_val_1210_);
lean_dec_ref(v___f_1198_);
lean_dec_ref(v_e_1181_);
v_a_1343_ = lean_ctor_get(v___x_1219_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1219_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1345_ = v___x_1219_;
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v___x_1219_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
return v___x_1348_;
}
}
}
}
else
{
lean_object* v___x_1351_; lean_object* v___x_1353_; 
lean_dec(v_a_1214_);
lean_dec(v_val_1210_);
lean_dec_ref(v___f_1198_);
lean_dec_ref(v_e_1181_);
v___x_1351_ = lean_box(0);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v___x_1351_);
v___x_1353_ = v___x_1216_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
}
else
{
lean_object* v_a_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1363_; 
lean_dec(v_val_1210_);
lean_dec_ref(v___f_1198_);
lean_dec_ref(v_e_1181_);
v_a_1356_ = lean_ctor_get(v___x_1213_, 0);
v_isSharedCheck_1363_ = !lean_is_exclusive(v___x_1213_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1358_ = v___x_1213_;
v_isShared_1359_ = v_isSharedCheck_1363_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_a_1356_);
lean_dec(v___x_1213_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1363_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
lean_object* v___x_1361_; 
if (v_isShared_1359_ == 0)
{
v___x_1361_ = v___x_1358_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v_a_1356_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
return v___x_1361_;
}
}
}
}
else
{
lean_object* v___x_1364_; lean_object* v___x_1366_; 
lean_dec(v_a_1206_);
lean_dec_ref(v___f_1198_);
lean_dec_ref(v_rhs_1183_);
lean_dec_ref(v_e_1181_);
v___x_1364_ = lean_box(0);
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 0, v___x_1364_);
v___x_1366_ = v___x_1208_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v___x_1364_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
}
else
{
lean_object* v_a_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1376_; 
lean_dec_ref(v___f_1198_);
lean_dec_ref(v_rhs_1183_);
lean_dec_ref(v_e_1181_);
v_a_1369_ = lean_ctor_get(v___x_1205_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1205_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1371_ = v___x_1205_;
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_a_1369_);
lean_dec(v___x_1205_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1374_; 
if (v_isShared_1372_ == 0)
{
v___x_1374_ = v___x_1371_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_a_1369_);
v___x_1374_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
return v___x_1374_;
}
}
}
v___jp_1199_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_1201_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1200_, v___f_1198_, v_a_1187_);
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___boxed(lean_object** _args){
lean_object* v_e_1377_ = _args[0];
lean_object* v_lhs_1378_ = _args[1];
lean_object* v_rhs_1379_ = _args[2];
lean_object* v_strict_1380_ = _args[3];
lean_object* v_eqTrue_1381_ = _args[4];
lean_object* v_a_1382_ = _args[5];
lean_object* v_a_1383_ = _args[6];
lean_object* v_a_1384_ = _args[7];
lean_object* v_a_1385_ = _args[8];
lean_object* v_a_1386_ = _args[9];
lean_object* v_a_1387_ = _args[10];
lean_object* v_a_1388_ = _args[11];
lean_object* v_a_1389_ = _args[12];
lean_object* v_a_1390_ = _args[13];
lean_object* v_a_1391_ = _args[14];
lean_object* v_a_1392_ = _args[15];
lean_object* v_a_1393_ = _args[16];
_start:
{
uint8_t v_strict_boxed_1394_; uint8_t v_eqTrue_boxed_1395_; lean_object* v_res_1396_; 
v_strict_boxed_1394_ = lean_unbox(v_strict_1380_);
v_eqTrue_boxed_1395_ = lean_unbox(v_eqTrue_1381_);
v_res_1396_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(v_e_1377_, v_lhs_1378_, v_rhs_1379_, v_strict_boxed_1394_, v_eqTrue_boxed_1395_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
lean_dec(v_a_1392_);
lean_dec_ref(v_a_1391_);
lean_dec(v_a_1390_);
lean_dec_ref(v_a_1389_);
lean_dec(v_a_1388_);
lean_dec_ref(v_a_1387_);
lean_dec(v_a_1386_);
lean_dec_ref(v_a_1385_);
lean_dec(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec(v_a_1382_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(lean_object* v_e_1397_, lean_object* v_lhs_1398_, lean_object* v_rhs_1399_, uint8_t v_strict_1400_, uint8_t v_eqTrue_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_){
_start:
{
lean_object* v___f_1414_; uint8_t v___x_1418_; lean_object* v___x_1419_; 
lean_inc_ref(v_e_1397_);
lean_inc(v_a_1402_);
v___f_1414_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1414_, 0, v_a_1402_);
lean_closure_set(v___f_1414_, 1, v_e_1397_);
v___x_1418_ = 0;
v___x_1419_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_lhs_1398_, v___x_1418_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
if (lean_ptr_tag(v___x_1419_) == 0)
{
lean_object* v_a_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1484_; 
v_a_1420_ = lean_ctor_get(v___x_1419_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1422_ = v___x_1419_;
v_isShared_1423_ = v_isSharedCheck_1484_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_a_1420_);
lean_dec(v___x_1419_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1484_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
if (lean_obj_tag(v_a_1420_) == 1)
{
lean_object* v_val_1424_; lean_object* v___x_1425_; 
lean_del_object(v___x_1422_);
v_val_1424_ = lean_ctor_get(v_a_1420_, 0);
lean_inc(v_val_1424_);
lean_dec_ref_known(v_a_1420_, 1);
v___x_1425_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_rhs_1399_, v___x_1418_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
if (lean_ptr_tag(v___x_1425_) == 0)
{
lean_object* v_a_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1471_; 
v_a_1426_ = lean_ctor_get(v___x_1425_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1425_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1428_ = v___x_1425_;
v_isShared_1429_ = v_isSharedCheck_1471_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_a_1426_);
lean_dec(v___x_1425_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1471_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
if (lean_obj_tag(v_a_1426_) == 1)
{
lean_del_object(v___x_1428_);
if (v_eqTrue_1401_ == 0)
{
lean_object* v_val_1430_; lean_object* v___x_1431_; 
v_val_1430_ = lean_ctor_get(v_a_1426_, 0);
lean_inc(v_val_1430_);
lean_dec_ref_known(v_a_1426_, 1);
v___x_1431_ = l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
if (lean_ptr_tag(v___x_1431_) == 0)
{
lean_object* v_a_1432_; uint8_t v___x_1433_; 
v_a_1432_ = lean_ctor_get(v___x_1431_, 0);
lean_inc(v_a_1432_);
lean_dec_ref_known(v___x_1431_, 1);
v___x_1433_ = lean_unbox(v_a_1432_);
lean_dec(v_a_1432_);
if (v___x_1433_ == 0)
{
lean_dec(v_val_1430_);
lean_dec(v_val_1424_);
lean_dec_ref(v_e_1397_);
goto v___jp_1415_;
}
else
{
lean_object* v___x_1434_; 
v___x_1434_ = l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
if (lean_ptr_tag(v___x_1434_) == 0)
{
lean_object* v_a_1435_; uint8_t v___x_1436_; 
v_a_1435_ = lean_ctor_get(v___x_1434_, 0);
lean_inc(v_a_1435_);
lean_dec_ref_known(v___x_1434_, 1);
v___x_1436_ = lean_unbox(v_a_1435_);
if (v___x_1436_ == 0)
{
lean_dec(v_a_1435_);
lean_dec(v_val_1430_);
lean_dec(v_val_1424_);
lean_dec_ref(v_e_1397_);
goto v___jp_1415_;
}
else
{
lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v___y_1440_; 
lean_dec_ref(v___f_1414_);
lean_inc(v_val_1424_);
lean_inc(v_val_1430_);
v___x_1437_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1437_, 0, v_val_1430_);
lean_ctor_set(v___x_1437_, 1, v_val_1424_);
v___x_1438_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1437_);
if (v_strict_1400_ == 0)
{
uint8_t v___x_1444_; 
v___x_1444_ = lean_unbox(v_a_1435_);
lean_dec(v_a_1435_);
v___y_1440_ = v___x_1444_;
goto v___jp_1439_;
}
else
{
lean_dec(v_a_1435_);
v___y_1440_ = v_eqTrue_1401_;
goto v___jp_1439_;
}
v___jp_1439_:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1441_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1441_, 0, v_e_1397_);
lean_ctor_set(v___x_1441_, 1, v_val_1424_);
lean_ctor_set(v___x_1441_, 2, v_val_1430_);
v___x_1442_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1442_, 0, v___x_1438_);
lean_ctor_set(v___x_1442_, 1, v___x_1441_);
lean_ctor_set_uint8(v___x_1442_, sizeof(void*)*2, v___y_1440_);
v___x_1443_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1442_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
return v___x_1443_;
}
}
}
else
{
lean_object* v_a_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1452_; 
lean_dec(v_val_1430_);
lean_dec(v_val_1424_);
lean_dec_ref(v___f_1414_);
lean_dec_ref(v_e_1397_);
v_a_1445_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1447_ = v___x_1434_;
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_a_1445_);
lean_dec(v___x_1434_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1452_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_a_1445_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
}
else
{
lean_object* v_a_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1460_; 
lean_dec(v_val_1430_);
lean_dec(v_val_1424_);
lean_dec_ref(v___f_1414_);
lean_dec_ref(v_e_1397_);
v_a_1453_ = lean_ctor_get(v___x_1431_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1455_ = v___x_1431_;
v_isShared_1456_ = v_isSharedCheck_1460_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_a_1453_);
lean_dec(v___x_1431_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1460_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v___x_1458_; 
if (v_isShared_1456_ == 0)
{
v___x_1458_ = v___x_1455_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_a_1453_);
v___x_1458_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
return v___x_1458_;
}
}
}
}
else
{
lean_object* v_val_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
lean_dec_ref(v___f_1414_);
v_val_1461_ = lean_ctor_get(v_a_1426_, 0);
lean_inc_n(v_val_1461_, 2);
lean_dec_ref_known(v_a_1426_, 1);
lean_inc(v_val_1424_);
v___x_1462_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1462_, 0, v_val_1424_);
lean_ctor_set(v___x_1462_, 1, v_val_1461_);
v___x_1463_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1462_);
v___x_1464_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1464_, 0, v_e_1397_);
lean_ctor_set(v___x_1464_, 1, v_val_1424_);
lean_ctor_set(v___x_1464_, 2, v_val_1461_);
v___x_1465_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1465_, 0, v___x_1463_);
lean_ctor_set(v___x_1465_, 1, v___x_1464_);
lean_ctor_set_uint8(v___x_1465_, sizeof(void*)*2, v_strict_1400_);
v___x_1466_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1465_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
return v___x_1466_;
}
}
else
{
lean_object* v___x_1467_; lean_object* v___x_1469_; 
lean_dec(v_a_1426_);
lean_dec(v_val_1424_);
lean_dec_ref(v___f_1414_);
lean_dec_ref(v_e_1397_);
v___x_1467_ = lean_box(0);
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 0, v___x_1467_);
v___x_1469_ = v___x_1428_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
else
{
lean_object* v_a_1472_; lean_object* v___x_1474_; uint8_t v_isShared_1475_; uint8_t v_isSharedCheck_1479_; 
lean_dec(v_val_1424_);
lean_dec_ref(v___f_1414_);
lean_dec_ref(v_e_1397_);
v_a_1472_ = lean_ctor_get(v___x_1425_, 0);
v_isSharedCheck_1479_ = !lean_is_exclusive(v___x_1425_);
if (v_isSharedCheck_1479_ == 0)
{
v___x_1474_ = v___x_1425_;
v_isShared_1475_ = v_isSharedCheck_1479_;
goto v_resetjp_1473_;
}
else
{
lean_inc(v_a_1472_);
lean_dec(v___x_1425_);
v___x_1474_ = lean_box(0);
v_isShared_1475_ = v_isSharedCheck_1479_;
goto v_resetjp_1473_;
}
v_resetjp_1473_:
{
lean_object* v___x_1477_; 
if (v_isShared_1475_ == 0)
{
v___x_1477_ = v___x_1474_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v_a_1472_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
}
}
else
{
lean_object* v___x_1480_; lean_object* v___x_1482_; 
lean_dec(v_a_1420_);
lean_dec_ref(v___f_1414_);
lean_dec_ref(v_rhs_1399_);
lean_dec_ref(v_e_1397_);
v___x_1480_ = lean_box(0);
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 0, v___x_1480_);
v___x_1482_ = v___x_1422_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v___x_1480_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
}
}
else
{
lean_object* v_a_1485_; lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1492_; 
lean_dec_ref(v___f_1414_);
lean_dec_ref(v_rhs_1399_);
lean_dec_ref(v_e_1397_);
v_a_1485_ = lean_ctor_get(v___x_1419_, 0);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1492_ == 0)
{
v___x_1487_ = v___x_1419_;
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
else
{
lean_inc(v_a_1485_);
lean_dec(v___x_1419_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1490_; 
if (v_isShared_1488_ == 0)
{
v___x_1490_ = v___x_1487_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_a_1485_);
v___x_1490_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
return v___x_1490_;
}
}
}
v___jp_1415_:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1416_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_1417_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1416_, v___f_1414_, v_a_1403_);
return v___x_1417_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq___boxed(lean_object** _args){
lean_object* v_e_1493_ = _args[0];
lean_object* v_lhs_1494_ = _args[1];
lean_object* v_rhs_1495_ = _args[2];
lean_object* v_strict_1496_ = _args[3];
lean_object* v_eqTrue_1497_ = _args[4];
lean_object* v_a_1498_ = _args[5];
lean_object* v_a_1499_ = _args[6];
lean_object* v_a_1500_ = _args[7];
lean_object* v_a_1501_ = _args[8];
lean_object* v_a_1502_ = _args[9];
lean_object* v_a_1503_ = _args[10];
lean_object* v_a_1504_ = _args[11];
lean_object* v_a_1505_ = _args[12];
lean_object* v_a_1506_ = _args[13];
lean_object* v_a_1507_ = _args[14];
lean_object* v_a_1508_ = _args[15];
lean_object* v_a_1509_ = _args[16];
_start:
{
uint8_t v_strict_boxed_1510_; uint8_t v_eqTrue_boxed_1511_; lean_object* v_res_1512_; 
v_strict_boxed_1510_ = lean_unbox(v_strict_1496_);
v_eqTrue_boxed_1511_ = lean_unbox(v_eqTrue_1497_);
v_res_1512_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(v_e_1493_, v_lhs_1494_, v_rhs_1495_, v_strict_boxed_1510_, v_eqTrue_boxed_1511_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_);
lean_dec(v_a_1508_);
lean_dec_ref(v_a_1507_);
lean_dec(v_a_1506_);
lean_dec_ref(v_a_1505_);
lean_dec(v_a_1504_);
lean_dec_ref(v_a_1503_);
lean_dec(v_a_1502_);
lean_dec_ref(v_a_1501_);
lean_dec(v_a_1500_);
lean_dec(v_a_1499_);
lean_dec(v_a_1498_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(lean_object* v_e_1513_, lean_object* v_lhs_1514_, lean_object* v_rhs_1515_, uint8_t v_strict_1516_, uint8_t v_eqTrue_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v___x_1530_; 
v___x_1530_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
if (lean_ptr_tag(v___x_1530_) == 0)
{
lean_object* v_a_1531_; lean_object* v___x_1532_; 
v_a_1531_ = lean_ctor_get(v___x_1530_, 0);
lean_inc(v_a_1531_);
lean_dec_ref_known(v___x_1530_, 1);
v___x_1532_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_lhs_1514_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
if (lean_ptr_tag(v___x_1532_) == 0)
{
lean_object* v_a_1533_; lean_object* v_fst_1534_; lean_object* v___x_1535_; 
v_a_1533_ = lean_ctor_get(v___x_1532_, 0);
lean_inc(v_a_1533_);
lean_dec_ref_known(v___x_1532_, 1);
v_fst_1534_ = lean_ctor_get(v_a_1533_, 0);
lean_inc(v_fst_1534_);
lean_dec(v_a_1533_);
v___x_1535_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_rhs_1515_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
if (lean_ptr_tag(v___x_1535_) == 0)
{
lean_object* v_a_1536_; lean_object* v_fst_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1600_; 
v_a_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc(v_a_1536_);
lean_dec_ref_known(v___x_1535_, 1);
v_fst_1537_ = lean_ctor_get(v_a_1536_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v_a_1536_);
if (v_isSharedCheck_1600_ == 0)
{
lean_object* v_unused_1601_; 
v_unused_1601_ = lean_ctor_get(v_a_1536_, 1);
lean_dec(v_unused_1601_);
v___x_1539_ = v_a_1536_;
v_isShared_1540_ = v_isSharedCheck_1600_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_fst_1537_);
lean_dec(v_a_1536_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1600_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v_id_1541_; lean_object* v_structId_1542_; uint8_t v___x_1543_; lean_object* v___x_1544_; 
v_id_1541_ = lean_ctor_get(v_a_1531_, 0);
lean_inc(v_id_1541_);
v_structId_1542_ = lean_ctor_get(v_a_1531_, 1);
lean_inc(v_structId_1542_);
lean_dec(v_a_1531_);
v___x_1543_ = 0;
v___x_1544_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_1534_, v___x_1543_, v_structId_1542_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
if (lean_ptr_tag(v___x_1544_) == 0)
{
lean_object* v_a_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1591_; 
v_a_1545_ = lean_ctor_get(v___x_1544_, 0);
v_isSharedCheck_1591_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1591_ == 0)
{
v___x_1547_ = v___x_1544_;
v_isShared_1548_ = v_isSharedCheck_1591_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_a_1545_);
lean_dec(v___x_1544_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1591_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
if (lean_obj_tag(v_a_1545_) == 1)
{
lean_object* v_val_1549_; lean_object* v___x_1550_; 
lean_del_object(v___x_1547_);
v_val_1549_ = lean_ctor_get(v_a_1545_, 0);
lean_inc(v_val_1549_);
lean_dec_ref_known(v_a_1545_, 1);
v___x_1550_ = l_Lean_Meta_Grind_Arith_Linear_reify_x3f(v_fst_1537_, v___x_1543_, v_structId_1542_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
if (lean_ptr_tag(v___x_1550_) == 0)
{
lean_object* v_a_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1578_; 
v_a_1551_ = lean_ctor_get(v___x_1550_, 0);
v_isSharedCheck_1578_ = !lean_is_exclusive(v___x_1550_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1553_ = v___x_1550_;
v_isShared_1554_ = v_isSharedCheck_1578_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_a_1551_);
lean_dec(v___x_1550_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1578_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
if (lean_obj_tag(v_a_1551_) == 1)
{
lean_del_object(v___x_1553_);
if (v_eqTrue_1517_ == 0)
{
lean_object* v_val_1555_; lean_object* v___x_1557_; 
v_val_1555_ = lean_ctor_get(v_a_1551_, 0);
lean_inc_n(v_val_1555_, 2);
lean_dec_ref_known(v_a_1551_, 1);
lean_inc(v_val_1549_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set_tag(v___x_1539_, 3);
lean_ctor_set(v___x_1539_, 1, v_val_1549_);
lean_ctor_set(v___x_1539_, 0, v_val_1555_);
v___x_1557_ = v___x_1539_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v_val_1555_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v_val_1549_);
v___x_1557_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
lean_object* v___x_1558_; uint8_t v___y_1560_; 
v___x_1558_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1557_);
if (v_strict_1516_ == 0)
{
uint8_t v___x_1564_; 
v___x_1564_ = 1;
v___y_1560_ = v___x_1564_;
goto v___jp_1559_;
}
else
{
v___y_1560_ = v_eqTrue_1517_;
goto v___jp_1559_;
}
v___jp_1559_:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1561_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v___x_1561_, 0, v_e_1513_);
lean_ctor_set(v___x_1561_, 1, v_id_1541_);
lean_ctor_set(v___x_1561_, 2, v_val_1549_);
lean_ctor_set(v___x_1561_, 3, v_val_1555_);
v___x_1562_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1562_, 0, v___x_1558_);
lean_ctor_set(v___x_1562_, 1, v___x_1561_);
lean_ctor_set_uint8(v___x_1562_, sizeof(void*)*2, v___y_1560_);
v___x_1563_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1562_, v_structId_1542_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
lean_dec(v_structId_1542_);
return v___x_1563_;
}
}
}
else
{
lean_object* v_val_1566_; lean_object* v___x_1568_; 
v_val_1566_ = lean_ctor_get(v_a_1551_, 0);
lean_inc_n(v_val_1566_, 2);
lean_dec_ref_known(v_a_1551_, 1);
lean_inc(v_val_1549_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set_tag(v___x_1539_, 3);
lean_ctor_set(v___x_1539_, 1, v_val_1566_);
lean_ctor_set(v___x_1539_, 0, v_val_1549_);
v___x_1568_ = v___x_1539_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v_val_1549_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v_val_1566_);
v___x_1568_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___x_1569_ = l_Lean_Grind_Linarith_Expr_norm(v___x_1568_);
v___x_1570_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1570_, 0, v_e_1513_);
lean_ctor_set(v___x_1570_, 1, v_id_1541_);
lean_ctor_set(v___x_1570_, 2, v_val_1549_);
lean_ctor_set(v___x_1570_, 3, v_val_1566_);
v___x_1571_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1571_, 0, v___x_1569_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
lean_ctor_set_uint8(v___x_1571_, sizeof(void*)*2, v_strict_1516_);
v___x_1572_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_1571_, v_structId_1542_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_);
lean_dec(v_structId_1542_);
return v___x_1572_;
}
}
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1576_; 
lean_dec(v_a_1551_);
lean_dec(v_val_1549_);
lean_dec(v_structId_1542_);
lean_dec(v_id_1541_);
lean_del_object(v___x_1539_);
lean_dec_ref(v_e_1513_);
v___x_1574_ = lean_box(0);
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 0, v___x_1574_);
v___x_1576_ = v___x_1553_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1574_);
v___x_1576_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
return v___x_1576_;
}
}
}
}
else
{
lean_object* v_a_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1586_; 
lean_dec(v_val_1549_);
lean_dec(v_structId_1542_);
lean_dec(v_id_1541_);
lean_del_object(v___x_1539_);
lean_dec_ref(v_e_1513_);
v_a_1579_ = lean_ctor_get(v___x_1550_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1550_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1581_ = v___x_1550_;
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_a_1579_);
lean_dec(v___x_1550_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1584_; 
if (v_isShared_1582_ == 0)
{
v___x_1584_ = v___x_1581_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_a_1579_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
}
else
{
lean_object* v___x_1587_; lean_object* v___x_1589_; 
lean_dec(v_a_1545_);
lean_dec(v_structId_1542_);
lean_dec(v_id_1541_);
lean_del_object(v___x_1539_);
lean_dec(v_fst_1537_);
lean_dec_ref(v_e_1513_);
v___x_1587_ = lean_box(0);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___x_1587_);
v___x_1589_ = v___x_1547_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v___x_1587_);
v___x_1589_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
return v___x_1589_;
}
}
}
}
else
{
lean_object* v_a_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1599_; 
lean_dec(v_structId_1542_);
lean_dec(v_id_1541_);
lean_del_object(v___x_1539_);
lean_dec(v_fst_1537_);
lean_dec_ref(v_e_1513_);
v_a_1592_ = lean_ctor_get(v___x_1544_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1594_ = v___x_1544_;
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_a_1592_);
lean_dec(v___x_1544_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v___x_1597_; 
if (v_isShared_1595_ == 0)
{
v___x_1597_ = v___x_1594_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v_a_1592_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
}
else
{
lean_object* v_a_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1609_; 
lean_dec(v_fst_1534_);
lean_dec(v_a_1531_);
lean_dec_ref(v_e_1513_);
v_a_1602_ = lean_ctor_get(v___x_1535_, 0);
v_isSharedCheck_1609_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1609_ == 0)
{
v___x_1604_ = v___x_1535_;
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_a_1602_);
lean_dec(v___x_1535_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1609_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v___x_1607_; 
if (v_isShared_1605_ == 0)
{
v___x_1607_ = v___x_1604_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_a_1602_);
v___x_1607_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
return v___x_1607_;
}
}
}
}
else
{
lean_object* v_a_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1617_; 
lean_dec(v_a_1531_);
lean_dec_ref(v_rhs_1515_);
lean_dec_ref(v_e_1513_);
v_a_1610_ = lean_ctor_get(v___x_1532_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1612_ = v___x_1532_;
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_a_1610_);
lean_dec(v___x_1532_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1613_ == 0)
{
v___x_1615_ = v___x_1612_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_a_1610_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
}
else
{
lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1625_; 
lean_dec_ref(v_rhs_1515_);
lean_dec_ref(v_lhs_1514_);
lean_dec_ref(v_e_1513_);
v_a_1618_ = lean_ctor_get(v___x_1530_, 0);
v_isSharedCheck_1625_ = !lean_is_exclusive(v___x_1530_);
if (v_isSharedCheck_1625_ == 0)
{
v___x_1620_ = v___x_1530_;
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v___x_1530_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1623_; 
if (v_isShared_1621_ == 0)
{
v___x_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_a_1618_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq___boxed(lean_object** _args){
lean_object* v_e_1626_ = _args[0];
lean_object* v_lhs_1627_ = _args[1];
lean_object* v_rhs_1628_ = _args[2];
lean_object* v_strict_1629_ = _args[3];
lean_object* v_eqTrue_1630_ = _args[4];
lean_object* v_a_1631_ = _args[5];
lean_object* v_a_1632_ = _args[6];
lean_object* v_a_1633_ = _args[7];
lean_object* v_a_1634_ = _args[8];
lean_object* v_a_1635_ = _args[9];
lean_object* v_a_1636_ = _args[10];
lean_object* v_a_1637_ = _args[11];
lean_object* v_a_1638_ = _args[12];
lean_object* v_a_1639_ = _args[13];
lean_object* v_a_1640_ = _args[14];
lean_object* v_a_1641_ = _args[15];
lean_object* v_a_1642_ = _args[16];
_start:
{
uint8_t v_strict_boxed_1643_; uint8_t v_eqTrue_boxed_1644_; lean_object* v_res_1645_; 
v_strict_boxed_1643_ = lean_unbox(v_strict_1629_);
v_eqTrue_boxed_1644_ = lean_unbox(v_eqTrue_1630_);
v_res_1645_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(v_e_1626_, v_lhs_1627_, v_rhs_1628_, v_strict_boxed_1643_, v_eqTrue_boxed_1644_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_);
lean_dec(v_a_1641_);
lean_dec_ref(v_a_1640_);
lean_dec(v_a_1639_);
lean_dec_ref(v_a_1638_);
lean_dec(v_a_1637_);
lean_dec_ref(v_a_1636_);
lean_dec(v_a_1635_);
lean_dec_ref(v_a_1634_);
lean_dec(v_a_1633_);
lean_dec(v_a_1632_);
lean_dec(v_a_1631_);
return v_res_1645_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(lean_object* v_x_1646_, lean_object* v_x_1647_){
_start:
{
if (!lean_is_scalar(v_x_1646_))
{
if (!lean_is_scalar(v_x_1647_))
{
lean_object* v_val_1651_; lean_object* v_val_1652_; uint8_t v___x_1653_; 
v_val_1651_ = lean_ctor_get(v_x_1646_, 0);
v_val_1652_ = lean_ctor_get(v_x_1647_, 0);
v___x_1653_ = lean_expr_eqv(v_val_1651_, v_val_1652_);
return v___x_1653_;
}
else
{
uint8_t v___x_1650_; 
v___x_1650_ = 0;
return v___x_1650_;
}
}
else
{
if (!lean_is_scalar(v_x_1647_))
{
uint8_t v___x_1649_; 
v___x_1649_ = 0;
return v___x_1649_;
}
else
{
uint8_t v___x_1648_; 
v___x_1648_ = 1;
return v___x_1648_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0___boxed(lean_object* v_x_1654_, lean_object* v_x_1655_){
_start:
{
uint8_t v_res_1656_; lean_object* v_r_1657_; 
v_res_1656_ = l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(v_x_1654_, v_x_1655_);
lean_dec(v_x_1655_);
lean_dec(v_x_1654_);
v_r_1657_ = lean_box(v_res_1656_);
return v_r_1657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0(lean_object* v___y_1658_, lean_object* v_e_1659_, lean_object* v_s_1660_){
_start:
{
lean_object* v_structs_1661_; lean_object* v_typeIdOf_1662_; lean_object* v_exprToStructId_1663_; lean_object* v_exprToStructIdEntries_1664_; lean_object* v_forbiddenNatModules_1665_; lean_object* v_natStructs_1666_; lean_object* v_natTypeIdOf_1667_; lean_object* v_exprToNatStructId_1668_; lean_object* v___x_1669_; uint8_t v___x_1670_; 
v_structs_1661_ = lean_ctor_get(v_s_1660_, 0);
v_typeIdOf_1662_ = lean_ctor_get(v_s_1660_, 1);
v_exprToStructId_1663_ = lean_ctor_get(v_s_1660_, 2);
v_exprToStructIdEntries_1664_ = lean_ctor_get(v_s_1660_, 3);
v_forbiddenNatModules_1665_ = lean_ctor_get(v_s_1660_, 4);
v_natStructs_1666_ = lean_ctor_get(v_s_1660_, 5);
v_natTypeIdOf_1667_ = lean_ctor_get(v_s_1660_, 6);
v_exprToNatStructId_1668_ = lean_ctor_get(v_s_1660_, 7);
v___x_1669_ = lean_array_get_size(v_structs_1661_);
v___x_1670_ = lean_nat_dec_lt(v___y_1658_, v___x_1669_);
if (v___x_1670_ == 0)
{
lean_dec_ref(v_e_1659_);
return v_s_1660_;
}
else
{
lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1732_; 
lean_inc_ref(v_exprToNatStructId_1668_);
lean_inc_ref(v_natTypeIdOf_1667_);
lean_inc_ref(v_natStructs_1666_);
lean_inc_ref(v_forbiddenNatModules_1665_);
lean_inc_ref(v_exprToStructIdEntries_1664_);
lean_inc_ref(v_exprToStructId_1663_);
lean_inc_ref(v_typeIdOf_1662_);
lean_inc_ref(v_structs_1661_);
v_isSharedCheck_1732_ = !lean_is_exclusive(v_s_1660_);
if (v_isSharedCheck_1732_ == 0)
{
lean_object* v_unused_1733_; lean_object* v_unused_1734_; lean_object* v_unused_1735_; lean_object* v_unused_1736_; lean_object* v_unused_1737_; lean_object* v_unused_1738_; lean_object* v_unused_1739_; lean_object* v_unused_1740_; 
v_unused_1733_ = lean_ctor_get(v_s_1660_, 7);
lean_dec(v_unused_1733_);
v_unused_1734_ = lean_ctor_get(v_s_1660_, 6);
lean_dec(v_unused_1734_);
v_unused_1735_ = lean_ctor_get(v_s_1660_, 5);
lean_dec(v_unused_1735_);
v_unused_1736_ = lean_ctor_get(v_s_1660_, 4);
lean_dec(v_unused_1736_);
v_unused_1737_ = lean_ctor_get(v_s_1660_, 3);
lean_dec(v_unused_1737_);
v_unused_1738_ = lean_ctor_get(v_s_1660_, 2);
lean_dec(v_unused_1738_);
v_unused_1739_ = lean_ctor_get(v_s_1660_, 1);
lean_dec(v_unused_1739_);
v_unused_1740_ = lean_ctor_get(v_s_1660_, 0);
lean_dec(v_unused_1740_);
v___x_1672_ = v_s_1660_;
v_isShared_1673_ = v_isSharedCheck_1732_;
goto v_resetjp_1671_;
}
else
{
lean_dec(v_s_1660_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1732_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v_v_1674_; lean_object* v_id_1675_; lean_object* v_ringId_x3f_1676_; lean_object* v_type_1677_; lean_object* v_u_1678_; lean_object* v_intModuleInst_1679_; lean_object* v_leInst_x3f_1680_; lean_object* v_ltInst_x3f_1681_; lean_object* v_lawfulOrderLTInst_x3f_1682_; lean_object* v_isPreorderInst_x3f_1683_; lean_object* v_orderedAddInst_x3f_1684_; lean_object* v_isLinearInst_x3f_1685_; lean_object* v_noNatDivInst_x3f_1686_; lean_object* v_ringInst_x3f_1687_; lean_object* v_commRingInst_x3f_1688_; lean_object* v_orderedRingInst_x3f_1689_; lean_object* v_fieldInst_x3f_1690_; lean_object* v_charInst_x3f_1691_; lean_object* v_zero_1692_; lean_object* v_ofNatZero_1693_; lean_object* v_one_x3f_1694_; lean_object* v_leFn_x3f_1695_; lean_object* v_ltFn_x3f_1696_; lean_object* v_addFn_1697_; lean_object* v_zsmulFn_1698_; lean_object* v_nsmulFn_1699_; lean_object* v_zsmulFn_x3f_1700_; lean_object* v_nsmulFn_x3f_1701_; lean_object* v_homomulFn_x3f_1702_; lean_object* v_subFn_1703_; lean_object* v_negFn_1704_; lean_object* v_vars_1705_; lean_object* v_varMap_1706_; lean_object* v_lowers_1707_; lean_object* v_uppers_1708_; lean_object* v_diseqs_1709_; lean_object* v_assignment_1710_; uint8_t v_caseSplits_1711_; lean_object* v_conflict_x3f_1712_; lean_object* v_diseqSplits_1713_; lean_object* v_elimEqs_1714_; lean_object* v_elimStack_1715_; lean_object* v_occurs_1716_; lean_object* v_ignored_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1731_; 
v_v_1674_ = lean_array_fget(v_structs_1661_, v___y_1658_);
v_id_1675_ = lean_ctor_get(v_v_1674_, 0);
v_ringId_x3f_1676_ = lean_ctor_get(v_v_1674_, 1);
v_type_1677_ = lean_ctor_get(v_v_1674_, 2);
v_u_1678_ = lean_ctor_get(v_v_1674_, 3);
v_intModuleInst_1679_ = lean_ctor_get(v_v_1674_, 4);
v_leInst_x3f_1680_ = lean_ctor_get(v_v_1674_, 5);
v_ltInst_x3f_1681_ = lean_ctor_get(v_v_1674_, 6);
v_lawfulOrderLTInst_x3f_1682_ = lean_ctor_get(v_v_1674_, 7);
v_isPreorderInst_x3f_1683_ = lean_ctor_get(v_v_1674_, 8);
v_orderedAddInst_x3f_1684_ = lean_ctor_get(v_v_1674_, 9);
v_isLinearInst_x3f_1685_ = lean_ctor_get(v_v_1674_, 10);
v_noNatDivInst_x3f_1686_ = lean_ctor_get(v_v_1674_, 11);
v_ringInst_x3f_1687_ = lean_ctor_get(v_v_1674_, 12);
v_commRingInst_x3f_1688_ = lean_ctor_get(v_v_1674_, 13);
v_orderedRingInst_x3f_1689_ = lean_ctor_get(v_v_1674_, 14);
v_fieldInst_x3f_1690_ = lean_ctor_get(v_v_1674_, 15);
v_charInst_x3f_1691_ = lean_ctor_get(v_v_1674_, 16);
v_zero_1692_ = lean_ctor_get(v_v_1674_, 17);
v_ofNatZero_1693_ = lean_ctor_get(v_v_1674_, 18);
v_one_x3f_1694_ = lean_ctor_get(v_v_1674_, 19);
v_leFn_x3f_1695_ = lean_ctor_get(v_v_1674_, 20);
v_ltFn_x3f_1696_ = lean_ctor_get(v_v_1674_, 21);
v_addFn_1697_ = lean_ctor_get(v_v_1674_, 22);
v_zsmulFn_1698_ = lean_ctor_get(v_v_1674_, 23);
v_nsmulFn_1699_ = lean_ctor_get(v_v_1674_, 24);
v_zsmulFn_x3f_1700_ = lean_ctor_get(v_v_1674_, 25);
v_nsmulFn_x3f_1701_ = lean_ctor_get(v_v_1674_, 26);
v_homomulFn_x3f_1702_ = lean_ctor_get(v_v_1674_, 27);
v_subFn_1703_ = lean_ctor_get(v_v_1674_, 28);
v_negFn_1704_ = lean_ctor_get(v_v_1674_, 29);
v_vars_1705_ = lean_ctor_get(v_v_1674_, 30);
v_varMap_1706_ = lean_ctor_get(v_v_1674_, 31);
v_lowers_1707_ = lean_ctor_get(v_v_1674_, 32);
v_uppers_1708_ = lean_ctor_get(v_v_1674_, 33);
v_diseqs_1709_ = lean_ctor_get(v_v_1674_, 34);
v_assignment_1710_ = lean_ctor_get(v_v_1674_, 35);
v_caseSplits_1711_ = lean_ctor_get_uint8(v_v_1674_, sizeof(void*)*42);
v_conflict_x3f_1712_ = lean_ctor_get(v_v_1674_, 36);
v_diseqSplits_1713_ = lean_ctor_get(v_v_1674_, 37);
v_elimEqs_1714_ = lean_ctor_get(v_v_1674_, 38);
v_elimStack_1715_ = lean_ctor_get(v_v_1674_, 39);
v_occurs_1716_ = lean_ctor_get(v_v_1674_, 40);
v_ignored_1717_ = lean_ctor_get(v_v_1674_, 41);
v_isSharedCheck_1731_ = !lean_is_exclusive(v_v_1674_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1719_ = v_v_1674_;
v_isShared_1720_ = v_isSharedCheck_1731_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_ignored_1717_);
lean_inc(v_occurs_1716_);
lean_inc(v_elimStack_1715_);
lean_inc(v_elimEqs_1714_);
lean_inc(v_diseqSplits_1713_);
lean_inc(v_conflict_x3f_1712_);
lean_inc(v_assignment_1710_);
lean_inc(v_diseqs_1709_);
lean_inc(v_uppers_1708_);
lean_inc(v_lowers_1707_);
lean_inc(v_varMap_1706_);
lean_inc(v_vars_1705_);
lean_inc(v_negFn_1704_);
lean_inc(v_subFn_1703_);
lean_inc(v_homomulFn_x3f_1702_);
lean_inc(v_nsmulFn_x3f_1701_);
lean_inc(v_zsmulFn_x3f_1700_);
lean_inc(v_nsmulFn_1699_);
lean_inc(v_zsmulFn_1698_);
lean_inc(v_addFn_1697_);
lean_inc(v_ltFn_x3f_1696_);
lean_inc(v_leFn_x3f_1695_);
lean_inc(v_one_x3f_1694_);
lean_inc(v_ofNatZero_1693_);
lean_inc(v_zero_1692_);
lean_inc(v_charInst_x3f_1691_);
lean_inc(v_fieldInst_x3f_1690_);
lean_inc(v_orderedRingInst_x3f_1689_);
lean_inc(v_commRingInst_x3f_1688_);
lean_inc(v_ringInst_x3f_1687_);
lean_inc(v_noNatDivInst_x3f_1686_);
lean_inc(v_isLinearInst_x3f_1685_);
lean_inc(v_orderedAddInst_x3f_1684_);
lean_inc(v_isPreorderInst_x3f_1683_);
lean_inc(v_lawfulOrderLTInst_x3f_1682_);
lean_inc(v_ltInst_x3f_1681_);
lean_inc(v_leInst_x3f_1680_);
lean_inc(v_intModuleInst_1679_);
lean_inc(v_u_1678_);
lean_inc(v_type_1677_);
lean_inc(v_ringId_x3f_1676_);
lean_inc(v_id_1675_);
lean_dec(v_v_1674_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1731_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1721_; lean_object* v_xs_x27_1722_; lean_object* v___x_1723_; lean_object* v___x_1725_; 
v___x_1721_ = lean_box(0);
v_xs_x27_1722_ = lean_array_fset(v_structs_1661_, v___y_1658_, v___x_1721_);
v___x_1723_ = l_Lean_PersistentArray_push___redArg(v_ignored_1717_, v_e_1659_);
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 41, v___x_1723_);
v___x_1725_ = v___x_1719_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_id_1675_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v_ringId_x3f_1676_);
lean_ctor_set(v_reuseFailAlloc_1730_, 2, v_type_1677_);
lean_ctor_set(v_reuseFailAlloc_1730_, 3, v_u_1678_);
lean_ctor_set(v_reuseFailAlloc_1730_, 4, v_intModuleInst_1679_);
lean_ctor_set(v_reuseFailAlloc_1730_, 5, v_leInst_x3f_1680_);
lean_ctor_set(v_reuseFailAlloc_1730_, 6, v_ltInst_x3f_1681_);
lean_ctor_set(v_reuseFailAlloc_1730_, 7, v_lawfulOrderLTInst_x3f_1682_);
lean_ctor_set(v_reuseFailAlloc_1730_, 8, v_isPreorderInst_x3f_1683_);
lean_ctor_set(v_reuseFailAlloc_1730_, 9, v_orderedAddInst_x3f_1684_);
lean_ctor_set(v_reuseFailAlloc_1730_, 10, v_isLinearInst_x3f_1685_);
lean_ctor_set(v_reuseFailAlloc_1730_, 11, v_noNatDivInst_x3f_1686_);
lean_ctor_set(v_reuseFailAlloc_1730_, 12, v_ringInst_x3f_1687_);
lean_ctor_set(v_reuseFailAlloc_1730_, 13, v_commRingInst_x3f_1688_);
lean_ctor_set(v_reuseFailAlloc_1730_, 14, v_orderedRingInst_x3f_1689_);
lean_ctor_set(v_reuseFailAlloc_1730_, 15, v_fieldInst_x3f_1690_);
lean_ctor_set(v_reuseFailAlloc_1730_, 16, v_charInst_x3f_1691_);
lean_ctor_set(v_reuseFailAlloc_1730_, 17, v_zero_1692_);
lean_ctor_set(v_reuseFailAlloc_1730_, 18, v_ofNatZero_1693_);
lean_ctor_set(v_reuseFailAlloc_1730_, 19, v_one_x3f_1694_);
lean_ctor_set(v_reuseFailAlloc_1730_, 20, v_leFn_x3f_1695_);
lean_ctor_set(v_reuseFailAlloc_1730_, 21, v_ltFn_x3f_1696_);
lean_ctor_set(v_reuseFailAlloc_1730_, 22, v_addFn_1697_);
lean_ctor_set(v_reuseFailAlloc_1730_, 23, v_zsmulFn_1698_);
lean_ctor_set(v_reuseFailAlloc_1730_, 24, v_nsmulFn_1699_);
lean_ctor_set(v_reuseFailAlloc_1730_, 25, v_zsmulFn_x3f_1700_);
lean_ctor_set(v_reuseFailAlloc_1730_, 26, v_nsmulFn_x3f_1701_);
lean_ctor_set(v_reuseFailAlloc_1730_, 27, v_homomulFn_x3f_1702_);
lean_ctor_set(v_reuseFailAlloc_1730_, 28, v_subFn_1703_);
lean_ctor_set(v_reuseFailAlloc_1730_, 29, v_negFn_1704_);
lean_ctor_set(v_reuseFailAlloc_1730_, 30, v_vars_1705_);
lean_ctor_set(v_reuseFailAlloc_1730_, 31, v_varMap_1706_);
lean_ctor_set(v_reuseFailAlloc_1730_, 32, v_lowers_1707_);
lean_ctor_set(v_reuseFailAlloc_1730_, 33, v_uppers_1708_);
lean_ctor_set(v_reuseFailAlloc_1730_, 34, v_diseqs_1709_);
lean_ctor_set(v_reuseFailAlloc_1730_, 35, v_assignment_1710_);
lean_ctor_set(v_reuseFailAlloc_1730_, 36, v_conflict_x3f_1712_);
lean_ctor_set(v_reuseFailAlloc_1730_, 37, v_diseqSplits_1713_);
lean_ctor_set(v_reuseFailAlloc_1730_, 38, v_elimEqs_1714_);
lean_ctor_set(v_reuseFailAlloc_1730_, 39, v_elimStack_1715_);
lean_ctor_set(v_reuseFailAlloc_1730_, 40, v_occurs_1716_);
lean_ctor_set(v_reuseFailAlloc_1730_, 41, v___x_1723_);
lean_ctor_set_uint8(v_reuseFailAlloc_1730_, sizeof(void*)*42, v_caseSplits_1711_);
v___x_1725_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
lean_object* v___x_1726_; lean_object* v___x_1728_; 
v___x_1726_ = lean_array_fset(v_xs_x27_1722_, v___y_1658_, v___x_1725_);
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 0, v___x_1726_);
v___x_1728_ = v___x_1672_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v___x_1726_);
lean_ctor_set(v_reuseFailAlloc_1729_, 1, v_typeIdOf_1662_);
lean_ctor_set(v_reuseFailAlloc_1729_, 2, v_exprToStructId_1663_);
lean_ctor_set(v_reuseFailAlloc_1729_, 3, v_exprToStructIdEntries_1664_);
lean_ctor_set(v_reuseFailAlloc_1729_, 4, v_forbiddenNatModules_1665_);
lean_ctor_set(v_reuseFailAlloc_1729_, 5, v_natStructs_1666_);
lean_ctor_set(v_reuseFailAlloc_1729_, 6, v_natTypeIdOf_1667_);
lean_ctor_set(v_reuseFailAlloc_1729_, 7, v_exprToNatStructId_1668_);
v___x_1728_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
return v___x_1728_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0___boxed(lean_object* v___y_1741_, lean_object* v_e_1742_, lean_object* v_s_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0(v___y_1741_, v_e_1742_, v_s_1743_);
lean_dec(v___y_1741_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq(lean_object* v_e_1745_, uint8_t v_eqTrue_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___x_1772_; 
v___x_1772_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_1749_);
if (lean_ptr_tag(v___x_1772_) == 0)
{
lean_object* v_a_1773_; lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1978_; 
v_a_1773_ = lean_ctor_get(v___x_1772_, 0);
v_isSharedCheck_1978_ = !lean_is_exclusive(v___x_1772_);
if (v_isSharedCheck_1978_ == 0)
{
v___x_1775_ = v___x_1772_;
v_isShared_1776_ = v_isSharedCheck_1978_;
goto v_resetjp_1774_;
}
else
{
lean_inc(v_a_1773_);
lean_dec(v___x_1772_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1978_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
uint8_t v_linarith_1777_; 
v_linarith_1777_ = lean_ctor_get_uint8(v_a_1773_, sizeof(void*)*19 + 24);
lean_dec(v_a_1773_);
if (v_linarith_1777_ == 0)
{
lean_object* v___x_1778_; lean_object* v___x_1780_; 
lean_dec_ref(v_e_1745_);
v___x_1778_ = lean_box(0);
if (v_isShared_1776_ == 0)
{
lean_ctor_set(v___x_1775_, 0, v___x_1778_);
v___x_1780_ = v___x_1775_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
else
{
lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v___x_1784_; 
v___x_1782_ = l_Lean_Expr_getAppNumArgs(v_e_1745_);
v___x_1783_ = lean_unsigned_to_nat(4u);
v___x_1784_ = lean_nat_dec_eq(v___x_1782_, v___x_1783_);
if (v___x_1784_ == 0)
{
lean_object* v___x_1785_; lean_object* v___x_1787_; 
lean_dec(v___x_1782_);
lean_dec_ref(v_e_1745_);
v___x_1785_ = lean_box(0);
if (v_isShared_1776_ == 0)
{
lean_ctor_set(v___x_1775_, 0, v___x_1785_);
v___x_1787_ = v___x_1775_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v___x_1785_);
v___x_1787_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
return v___x_1787_;
}
}
else
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; uint8_t v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v___x_1828_; 
lean_del_object(v___x_1775_);
v___x_1789_ = lean_unsigned_to_nat(1u);
v___x_1790_ = lean_nat_sub(v___x_1782_, v___x_1789_);
lean_inc(v___x_1790_);
v___x_1791_ = l_Lean_Expr_getRevArg_x21(v_e_1745_, v___x_1790_);
v___x_1792_ = lean_nat_sub(v___x_1790_, v___x_1789_);
lean_dec(v___x_1790_);
v___x_1793_ = l_Lean_Expr_getRevArg_x21(v_e_1745_, v___x_1792_);
v___x_1794_ = lean_unsigned_to_nat(2u);
v___x_1795_ = lean_nat_sub(v___x_1782_, v___x_1794_);
v___x_1796_ = lean_nat_sub(v___x_1795_, v___x_1789_);
lean_dec(v___x_1795_);
v___x_1797_ = l_Lean_Expr_getRevArg_x21(v_e_1745_, v___x_1796_);
v___x_1798_ = lean_unsigned_to_nat(3u);
v___x_1799_ = lean_nat_sub(v___x_1782_, v___x_1798_);
lean_dec(v___x_1782_);
v___x_1800_ = lean_nat_sub(v___x_1799_, v___x_1789_);
lean_dec(v___x_1799_);
v___x_1801_ = l_Lean_Expr_getRevArg_x21(v_e_1745_, v___x_1800_);
lean_inc_ref(v___x_1791_);
v___x_1828_ = l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(v___x_1791_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_);
if (lean_ptr_tag(v___x_1828_) == 0)
{
lean_object* v_a_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1969_; 
v_a_1829_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1831_ = v___x_1828_;
v_isShared_1832_ = v_isSharedCheck_1969_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_a_1829_);
lean_dec(v___x_1828_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1969_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
if (lean_obj_tag(v_a_1829_) == 1)
{
lean_object* v_val_1833_; lean_object* v___x_1834_; 
lean_del_object(v___x_1831_);
lean_dec_ref(v___x_1791_);
v_val_1833_ = lean_ctor_get(v_a_1829_, 0);
lean_inc(v_val_1833_);
lean_dec_ref_known(v_a_1829_, 1);
v___x_1834_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_val_1833_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_);
if (lean_ptr_tag(v___x_1834_) == 0)
{
lean_object* v_a_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1864_; 
v_a_1835_ = lean_ctor_get(v___x_1834_, 0);
v_isSharedCheck_1864_ = !lean_is_exclusive(v___x_1834_);
if (v_isSharedCheck_1864_ == 0)
{
v___x_1837_ = v___x_1834_;
v_isShared_1838_ = v_isSharedCheck_1864_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_a_1835_);
lean_dec(v___x_1834_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1864_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v_lawfulOrderLTInst_x3f_1839_; lean_object* v_orderedAddInst_x3f_1840_; lean_object* v_leFn_x3f_1841_; lean_object* v_ltFn_x3f_1842_; uint8_t v_strict_1844_; lean_object* v___y_1845_; lean_object* v___y_1846_; lean_object* v___y_1847_; lean_object* v___y_1848_; lean_object* v___y_1849_; lean_object* v___y_1850_; lean_object* v___y_1851_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v___y_1854_; lean_object* v___y_1855_; uint8_t v___x_1857_; 
v_lawfulOrderLTInst_x3f_1839_ = lean_ctor_get(v_a_1835_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_1839_);
v_orderedAddInst_x3f_1840_ = lean_ctor_get(v_a_1835_, 9);
lean_inc(v_orderedAddInst_x3f_1840_);
v_leFn_x3f_1841_ = lean_ctor_get(v_a_1835_, 20);
lean_inc(v_leFn_x3f_1841_);
v_ltFn_x3f_1842_ = lean_ctor_get(v_a_1835_, 21);
lean_inc(v_ltFn_x3f_1842_);
lean_dec(v_a_1835_);
v___x_1857_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf(v_leFn_x3f_1841_, v___x_1793_);
lean_dec(v_leFn_x3f_1841_);
if (v___x_1857_ == 0)
{
uint8_t v___x_1858_; 
v___x_1858_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_isInstOf(v_ltFn_x3f_1842_, v___x_1793_);
lean_dec_ref(v___x_1793_);
lean_dec(v_ltFn_x3f_1842_);
if (v___x_1858_ == 0)
{
lean_object* v___x_1859_; lean_object* v___x_1861_; 
lean_dec(v_orderedAddInst_x3f_1840_);
lean_dec(v_lawfulOrderLTInst_x3f_1839_);
lean_dec(v_val_1833_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v_e_1745_);
v___x_1859_ = lean_box(0);
if (v_isShared_1838_ == 0)
{
lean_ctor_set(v___x_1837_, 0, v___x_1859_);
v___x_1861_ = v___x_1837_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v___x_1859_);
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
lean_del_object(v___x_1837_);
v_strict_1844_ = v___x_1784_;
v___y_1845_ = v_val_1833_;
v___y_1846_ = v_a_1747_;
v___y_1847_ = v_a_1748_;
v___y_1848_ = v_a_1749_;
v___y_1849_ = v_a_1750_;
v___y_1850_ = v_a_1751_;
v___y_1851_ = v_a_1752_;
v___y_1852_ = v_a_1753_;
v___y_1853_ = v_a_1754_;
v___y_1854_ = v_a_1755_;
v___y_1855_ = v_a_1756_;
goto v___jp_1843_;
}
}
else
{
uint8_t v___x_1863_; 
lean_dec(v_ltFn_x3f_1842_);
lean_del_object(v___x_1837_);
lean_dec_ref(v___x_1793_);
v___x_1863_ = 0;
v_strict_1844_ = v___x_1863_;
v___y_1845_ = v_val_1833_;
v___y_1846_ = v_a_1747_;
v___y_1847_ = v_a_1748_;
v___y_1848_ = v_a_1749_;
v___y_1849_ = v_a_1750_;
v___y_1850_ = v_a_1751_;
v___y_1851_ = v_a_1752_;
v___y_1852_ = v_a_1753_;
v___y_1853_ = v_a_1754_;
v___y_1854_ = v_a_1755_;
v___y_1855_ = v_a_1756_;
goto v___jp_1843_;
}
v___jp_1843_:
{
lean_object* v___f_1856_; 
lean_inc_ref(v_e_1745_);
lean_inc(v___y_1845_);
v___f_1856_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_propagateIneq___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1856_, 0, v___y_1845_);
lean_closure_set(v___f_1856_, 1, v_e_1745_);
if (!lean_is_scalar(v_orderedAddInst_x3f_1840_))
{
lean_dec_ref_known(v_orderedAddInst_x3f_1840_, 1);
if (v_strict_1844_ == 0)
{
lean_dec_ref(v___f_1856_);
lean_dec(v_lawfulOrderLTInst_x3f_1839_);
v___y_1803_ = v___y_1845_;
v___y_1804_ = v___y_1854_;
v___y_1805_ = v___y_1855_;
v___y_1806_ = v___y_1852_;
v___y_1807_ = v___y_1847_;
v___y_1808_ = v___y_1849_;
v___y_1809_ = v___y_1846_;
v___y_1810_ = v___y_1850_;
v___y_1811_ = v___y_1853_;
v___y_1812_ = v_strict_1844_;
v___y_1813_ = v___y_1848_;
v___y_1814_ = v___y_1851_;
goto v___jp_1802_;
}
else
{
if (!lean_is_scalar(v_lawfulOrderLTInst_x3f_1839_))
{
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_1839_, 1);
lean_dec_ref(v___f_1856_);
v___y_1803_ = v___y_1845_;
v___y_1804_ = v___y_1854_;
v___y_1805_ = v___y_1855_;
v___y_1806_ = v___y_1852_;
v___y_1807_ = v___y_1847_;
v___y_1808_ = v___y_1849_;
v___y_1809_ = v___y_1846_;
v___y_1810_ = v___y_1850_;
v___y_1811_ = v___y_1853_;
v___y_1812_ = v_strict_1844_;
v___y_1813_ = v___y_1848_;
v___y_1814_ = v___y_1851_;
goto v___jp_1802_;
}
else
{
lean_dec(v___y_1845_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v_e_1745_);
v___y_1759_ = v___f_1856_;
v___y_1760_ = v___y_1846_;
goto v___jp_1758_;
}
}
}
else
{
lean_dec(v___y_1845_);
lean_dec(v_lawfulOrderLTInst_x3f_1839_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v_e_1745_);
v___y_1759_ = v___f_1856_;
v___y_1760_ = v___y_1846_;
goto v___jp_1758_;
}
}
}
}
else
{
lean_object* v_a_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1872_; 
lean_dec(v_val_1833_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v_e_1745_);
v_a_1865_ = lean_ctor_get(v___x_1834_, 0);
v_isSharedCheck_1872_ = !lean_is_exclusive(v___x_1834_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1867_ = v___x_1834_;
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_a_1865_);
lean_dec(v___x_1834_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1870_; 
if (v_isShared_1868_ == 0)
{
v___x_1870_ = v___x_1867_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_a_1865_);
v___x_1870_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
return v___x_1870_;
}
}
}
}
else
{
lean_object* v___x_1873_; 
lean_dec(v_a_1829_);
v___x_1873_ = l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f(v___x_1791_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_);
if (lean_ptr_tag(v___x_1873_) == 0)
{
lean_object* v_a_1874_; lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1960_; 
v_a_1874_ = lean_ctor_get(v___x_1873_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1873_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1876_ = v___x_1873_;
v_isShared_1877_ = v_isSharedCheck_1960_;
goto v_resetjp_1875_;
}
else
{
lean_inc(v_a_1874_);
lean_dec(v___x_1873_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1960_;
goto v_resetjp_1875_;
}
v_resetjp_1875_:
{
if (lean_obj_tag(v_a_1874_) == 1)
{
lean_object* v_val_1878_; lean_object* v___x_1879_; 
v_val_1878_ = lean_ctor_get(v_a_1874_, 0);
lean_inc(v_val_1878_);
lean_dec_ref_known(v_a_1874_, 1);
v___x_1879_ = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_val_1878_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_);
if (lean_ptr_tag(v___x_1879_) == 0)
{
lean_object* v_a_1880_; lean_object* v___x_1882_; uint8_t v_isShared_1883_; uint8_t v_isSharedCheck_1947_; 
v_a_1880_ = lean_ctor_get(v___x_1879_, 0);
v_isSharedCheck_1947_ = !lean_is_exclusive(v___x_1879_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1882_ = v___x_1879_;
v_isShared_1883_ = v_isSharedCheck_1947_;
goto v_resetjp_1881_;
}
else
{
lean_inc(v_a_1880_);
lean_dec(v___x_1879_);
v___x_1882_ = lean_box(0);
v_isShared_1883_ = v_isSharedCheck_1947_;
goto v_resetjp_1881_;
}
v_resetjp_1881_:
{
lean_object* v_leInst_x3f_1889_; lean_object* v_ltInst_x3f_1890_; lean_object* v_lawfulOrderLTInst_x3f_1891_; lean_object* v_isPreorderInst_x3f_1892_; lean_object* v_orderedAddInst_x3f_1893_; lean_object* v_isLinearInst_x3f_1894_; lean_object* v___y_1896_; lean_object* v___y_1897_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___y_1904_; lean_object* v___y_1905_; lean_object* v___y_1906_; uint8_t v___y_1907_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___y_1916_; lean_object* v___y_1917_; lean_object* v___y_1918_; lean_object* v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; uint8_t v___y_1926_; 
v_leInst_x3f_1889_ = lean_ctor_get(v_a_1880_, 5);
lean_inc(v_leInst_x3f_1889_);
v_ltInst_x3f_1890_ = lean_ctor_get(v_a_1880_, 6);
lean_inc(v_ltInst_x3f_1890_);
v_lawfulOrderLTInst_x3f_1891_ = lean_ctor_get(v_a_1880_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_1891_);
v_isPreorderInst_x3f_1892_ = lean_ctor_get(v_a_1880_, 8);
lean_inc(v_isPreorderInst_x3f_1892_);
v_orderedAddInst_x3f_1893_ = lean_ctor_get(v_a_1880_, 9);
lean_inc(v_orderedAddInst_x3f_1893_);
v_isLinearInst_x3f_1894_ = lean_ctor_get(v_a_1880_, 10);
lean_inc(v_isLinearInst_x3f_1894_);
lean_dec(v_a_1880_);
if (!lean_is_scalar(v_leInst_x3f_1889_))
{
if (!lean_is_scalar(v_isPreorderInst_x3f_1892_))
{
lean_dec_ref_known(v_isPreorderInst_x3f_1892_, 1);
if (!lean_is_scalar(v_orderedAddInst_x3f_1893_))
{
lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1945_; 
lean_del_object(v___x_1882_);
v_isSharedCheck_1945_ = !lean_is_exclusive(v_orderedAddInst_x3f_1893_);
if (v_isSharedCheck_1945_ == 0)
{
lean_object* v_unused_1946_; 
v_unused_1946_ = lean_ctor_get(v_orderedAddInst_x3f_1893_, 0);
lean_dec(v_unused_1946_);
v___x_1929_ = v_orderedAddInst_x3f_1893_;
v_isShared_1930_ = v_isSharedCheck_1945_;
goto v_resetjp_1928_;
}
else
{
lean_dec(v_orderedAddInst_x3f_1893_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1945_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
uint8_t v___x_1931_; lean_object* v___x_1933_; 
v___x_1931_ = 0;
if (v_isShared_1930_ == 0)
{
lean_ctor_set(v___x_1929_, 0, v___x_1793_);
v___x_1933_ = v___x_1929_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v___x_1793_);
v___x_1933_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
uint8_t v___x_1934_; 
v___x_1934_ = l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(v___x_1933_, v_leInst_x3f_1889_);
lean_dec_ref_known(v_leInst_x3f_1889_, 1);
if (v___x_1934_ == 0)
{
uint8_t v___x_1935_; 
v___x_1935_ = l_instBEqOption_beq___at___00Lean_Meta_Grind_Arith_Linear_propagateIneq_spec__0(v___x_1933_, v_ltInst_x3f_1890_);
lean_dec(v_ltInst_x3f_1890_);
lean_dec_ref(v___x_1933_);
if (v___x_1935_ == 0)
{
lean_object* v___x_1936_; lean_object* v___x_1938_; 
lean_dec(v_isLinearInst_x3f_1894_);
lean_dec(v_lawfulOrderLTInst_x3f_1891_);
lean_dec(v_val_1878_);
lean_del_object(v___x_1876_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v_e_1745_);
v___x_1936_ = lean_box(0);
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 0, v___x_1936_);
v___x_1938_ = v___x_1831_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v___x_1936_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
else
{
if (!lean_is_scalar(v_lawfulOrderLTInst_x3f_1891_))
{
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_1891_, 1);
lean_del_object(v___x_1831_);
v___y_1914_ = v_val_1878_;
v___y_1915_ = v_a_1747_;
v___y_1916_ = v_a_1748_;
v___y_1917_ = v_a_1750_;
v___y_1918_ = v_a_1754_;
v___y_1919_ = v_a_1755_;
v___y_1920_ = v_a_1753_;
v___y_1921_ = v_a_1756_;
v___y_1922_ = v_a_1752_;
v___y_1923_ = v_a_1749_;
v___y_1924_ = v_a_1751_;
v___y_1925_ = v___x_1784_;
v___y_1926_ = v___x_1931_;
goto v___jp_1913_;
}
else
{
lean_object* v___x_1940_; lean_object* v___x_1942_; 
lean_dec(v_isLinearInst_x3f_1894_);
lean_dec(v_val_1878_);
lean_del_object(v___x_1876_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v_e_1745_);
v___x_1940_ = lean_box(0);
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 0, v___x_1940_);
v___x_1942_ = v___x_1831_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v___x_1940_);
v___x_1942_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
return v___x_1942_;
}
}
}
}
else
{
lean_dec_ref(v___x_1933_);
lean_dec(v_lawfulOrderLTInst_x3f_1891_);
lean_dec(v_ltInst_x3f_1890_);
lean_del_object(v___x_1831_);
v___y_1914_ = v_val_1878_;
v___y_1915_ = v_a_1747_;
v___y_1916_ = v_a_1748_;
v___y_1917_ = v_a_1750_;
v___y_1918_ = v_a_1754_;
v___y_1919_ = v_a_1755_;
v___y_1920_ = v_a_1753_;
v___y_1921_ = v_a_1756_;
v___y_1922_ = v_a_1752_;
v___y_1923_ = v_a_1749_;
v___y_1924_ = v_a_1751_;
v___y_1925_ = v___x_1931_;
v___y_1926_ = v___x_1931_;
goto v___jp_1913_;
}
}
}
}
else
{
lean_dec_ref_known(v_leInst_x3f_1889_, 1);
lean_dec(v_isLinearInst_x3f_1894_);
lean_dec(v_lawfulOrderLTInst_x3f_1891_);
lean_dec(v_ltInst_x3f_1890_);
lean_dec(v_val_1878_);
lean_del_object(v___x_1876_);
lean_del_object(v___x_1831_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v_e_1745_);
goto v___jp_1884_;
}
}
else
{
lean_dec_ref_known(v_leInst_x3f_1889_, 1);
lean_dec(v_isLinearInst_x3f_1894_);
lean_dec(v_orderedAddInst_x3f_1893_);
lean_dec(v_lawfulOrderLTInst_x3f_1891_);
lean_dec(v_ltInst_x3f_1890_);
lean_dec(v_val_1878_);
lean_del_object(v___x_1876_);
lean_del_object(v___x_1831_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v_e_1745_);
goto v___jp_1884_;
}
}
else
{
lean_dec(v_isLinearInst_x3f_1894_);
lean_dec(v_orderedAddInst_x3f_1893_);
lean_dec(v_isPreorderInst_x3f_1892_);
lean_dec(v_lawfulOrderLTInst_x3f_1891_);
lean_dec(v_ltInst_x3f_1890_);
lean_dec(v_val_1878_);
lean_del_object(v___x_1876_);
lean_del_object(v___x_1831_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v_e_1745_);
goto v___jp_1884_;
}
v___jp_1884_:
{
lean_object* v___x_1885_; lean_object* v___x_1887_; 
v___x_1885_ = lean_box(0);
if (v_isShared_1883_ == 0)
{
lean_ctor_set(v___x_1882_, 0, v___x_1885_);
v___x_1887_ = v___x_1882_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v___x_1885_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
return v___x_1887_;
}
}
v___jp_1895_:
{
if (!lean_is_scalar(v_isLinearInst_x3f_1894_))
{
lean_object* v___x_1912_; 
lean_dec_ref_known(v_isLinearInst_x3f_1894_, 1);
lean_del_object(v___x_1876_);
v___x_1912_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(v_e_1745_, v___x_1797_, v___x_1801_, v___y_1907_, v_eqTrue_1746_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1905_, v___y_1899_, v___y_1906_, v___y_1904_, v___y_1902_, v___y_1900_, v___y_1901_, v___y_1903_);
lean_dec(v___y_1896_);
return v___x_1912_;
}
else
{
lean_object* v___x_1908_; lean_object* v___x_1910_; 
lean_dec(v___y_1896_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v_e_1745_);
v___x_1908_ = lean_box(0);
if (v_isShared_1877_ == 0)
{
lean_ctor_set(v___x_1876_, 0, v___x_1908_);
v___x_1910_ = v___x_1876_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1908_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
v___jp_1913_:
{
if (v_eqTrue_1746_ == 0)
{
v___y_1896_ = v___y_1914_;
v___y_1897_ = v___y_1915_;
v___y_1898_ = v___y_1916_;
v___y_1899_ = v___y_1917_;
v___y_1900_ = v___y_1918_;
v___y_1901_ = v___y_1919_;
v___y_1902_ = v___y_1920_;
v___y_1903_ = v___y_1921_;
v___y_1904_ = v___y_1922_;
v___y_1905_ = v___y_1923_;
v___y_1906_ = v___y_1924_;
v___y_1907_ = v___y_1925_;
goto v___jp_1895_;
}
else
{
lean_object* v___x_1927_; 
lean_dec(v_isLinearInst_x3f_1894_);
lean_del_object(v___x_1876_);
v___x_1927_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateNatModuleIneq(v_e_1745_, v___x_1797_, v___x_1801_, v___y_1925_, v_eqTrue_1746_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1923_, v___y_1917_, v___y_1924_, v___y_1922_, v___y_1920_, v___y_1918_, v___y_1919_, v___y_1921_);
lean_dec(v___y_1914_);
return v___x_1927_;
}
}
}
}
else
{
lean_object* v_a_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1955_; 
lean_dec(v_val_1878_);
lean_del_object(v___x_1876_);
lean_del_object(v___x_1831_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v_e_1745_);
v_a_1948_ = lean_ctor_get(v___x_1879_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1879_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1950_ = v___x_1879_;
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_a_1948_);
lean_dec(v___x_1879_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v___x_1953_; 
if (v_isShared_1951_ == 0)
{
v___x_1953_ = v___x_1950_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_a_1948_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
}
else
{
lean_object* v___x_1956_; lean_object* v___x_1958_; 
lean_dec(v_a_1874_);
lean_del_object(v___x_1831_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v_e_1745_);
v___x_1956_ = lean_box(0);
if (v_isShared_1877_ == 0)
{
lean_ctor_set(v___x_1876_, 0, v___x_1956_);
v___x_1958_ = v___x_1876_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v___x_1956_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
else
{
lean_object* v_a_1961_; lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1968_; 
lean_del_object(v___x_1831_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v_e_1745_);
v_a_1961_ = lean_ctor_get(v___x_1873_, 0);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1873_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1963_ = v___x_1873_;
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
else
{
lean_inc(v_a_1961_);
lean_dec(v___x_1873_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1966_; 
if (v_isShared_1964_ == 0)
{
v___x_1966_ = v___x_1963_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_a_1961_);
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
}
}
else
{
lean_object* v_a_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1977_; 
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v___x_1793_);
lean_dec_ref(v___x_1791_);
lean_dec_ref(v_e_1745_);
v_a_1970_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1977_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1972_ = v___x_1828_;
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_a_1970_);
lean_dec(v___x_1828_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1975_; 
if (v_isShared_1973_ == 0)
{
v___x_1975_ = v___x_1972_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v_a_1970_);
v___x_1975_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
return v___x_1975_;
}
}
}
v___jp_1802_:
{
lean_object* v___x_1815_; 
v___x_1815_ = l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(v___y_1803_, v___y_1809_, v___y_1807_, v___y_1813_, v___y_1808_, v___y_1810_, v___y_1814_, v___y_1806_, v___y_1811_, v___y_1804_, v___y_1805_);
if (lean_ptr_tag(v___x_1815_) == 0)
{
lean_object* v_a_1816_; uint8_t v___x_1817_; 
v_a_1816_ = lean_ctor_get(v___x_1815_, 0);
lean_inc(v_a_1816_);
lean_dec_ref_known(v___x_1815_, 1);
v___x_1817_ = lean_unbox(v_a_1816_);
lean_dec(v_a_1816_);
if (v___x_1817_ == 0)
{
lean_object* v___x_1818_; 
v___x_1818_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateIntModuleIneq(v_e_1745_, v___x_1797_, v___x_1801_, v___y_1812_, v_eqTrue_1746_, v___y_1803_, v___y_1809_, v___y_1807_, v___y_1813_, v___y_1808_, v___y_1810_, v___y_1814_, v___y_1806_, v___y_1811_, v___y_1804_, v___y_1805_);
lean_dec(v___y_1803_);
return v___x_1818_;
}
else
{
lean_object* v___x_1819_; 
v___x_1819_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr_0__Lean_Meta_Grind_Arith_Linear_propagateCommRingIneq(v_e_1745_, v___x_1797_, v___x_1801_, v___y_1812_, v_eqTrue_1746_, v___y_1803_, v___y_1809_, v___y_1807_, v___y_1813_, v___y_1808_, v___y_1810_, v___y_1814_, v___y_1806_, v___y_1811_, v___y_1804_, v___y_1805_);
lean_dec(v___y_1803_);
return v___x_1819_;
}
}
else
{
lean_object* v_a_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1827_; 
lean_dec(v___y_1803_);
lean_dec_ref(v___x_1801_);
lean_dec_ref(v___x_1797_);
lean_dec_ref(v_e_1745_);
v_a_1820_ = lean_ctor_get(v___x_1815_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1815_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1822_ = v___x_1815_;
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_a_1820_);
lean_dec(v___x_1815_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1825_; 
if (v_isShared_1823_ == 0)
{
v___x_1825_ = v___x_1822_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_a_1820_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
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
lean_object* v_a_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1986_; 
lean_dec_ref(v_e_1745_);
v_a_1979_ = lean_ctor_get(v___x_1772_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1772_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1981_ = v___x_1772_;
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_a_1979_);
lean_dec(v___x_1772_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1984_; 
if (v_isShared_1982_ == 0)
{
v___x_1984_ = v___x_1981_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v_a_1979_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
v___jp_1758_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; 
v___x_1761_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_1762_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1761_, v___y_1759_, v___y_1760_);
if (lean_ptr_tag(v___x_1762_) == 0)
{
lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1770_; 
v_isSharedCheck_1770_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1770_ == 0)
{
lean_object* v_unused_1771_; 
v_unused_1771_ = lean_ctor_get(v___x_1762_, 0);
lean_dec(v_unused_1771_);
v___x_1764_ = v___x_1762_;
v_isShared_1765_ = v_isSharedCheck_1770_;
goto v_resetjp_1763_;
}
else
{
lean_dec(v___x_1762_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1770_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v___x_1766_; lean_object* v___x_1768_; 
v___x_1766_ = lean_box(0);
if (v_isShared_1765_ == 0)
{
lean_ctor_set(v___x_1764_, 0, v___x_1766_);
v___x_1768_ = v___x_1764_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v___x_1766_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
}
else
{
return v___x_1762_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_propagateIneq___boxed(lean_object* v_e_1987_, lean_object* v_eqTrue_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_){
_start:
{
uint8_t v_eqTrue_boxed_2000_; lean_object* v_res_2001_; 
v_eqTrue_boxed_2000_ = lean_unbox(v_eqTrue_1988_);
v_res_2001_ = l_Lean_Meta_Grind_Arith_Linear_propagateIneq(v_e_1987_, v_eqTrue_boxed_2000_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_);
lean_dec(v_a_1998_);
lean_dec_ref(v_a_1997_);
lean_dec(v_a_1996_);
lean_dec_ref(v_a_1995_);
lean_dec(v_a_1994_);
lean_dec_ref(v_a_1993_);
lean_dec(v_a_1992_);
lean_dec_ref(v_a_1991_);
lean_dec(v_a_1990_);
lean_dec(v_a_1989_);
return v_res_2001_;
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
