// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.Search
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.SearchM import Lean.Meta.Tactic.Grind.Arith.Linear.IneqCnstr import Lean.Meta.Tactic.Grind.Arith.Linear.Proof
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_instInhabitedCase_default;
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Grind_Linarith_Poly_eval_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* l_Rat_neg(lean_object*);
lean_object* l_Rat_div(lean_object*, lean_object*);
uint8_t l_Rat_blt(lean_object*, lean_object*);
uint8_t l_instDecidableEqRat_decEq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* lean_int_neg(lean_object*);
uint64_t l_Lean_Meta_Grind_Arith_Linear_instHashablePoly__lean_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_quoteIfArithTerm(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_coeff(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_pop___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_UnsatProof_toExprProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_UnsatProof_collectDecVars(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_PersistentArray_toList___redArg(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArray_default___redArg();
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Rat_add(lean_object*, lean_object*);
lean_object* l_Rat_floor(lean_object*);
lean_object* l_Rat_sub(lean_object*, lean_object*);
lean_object* l_Rat_ceil(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_mkCase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_combine(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_leadCoeff(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`grind linarith` internal error, structure is not an ordered module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind linarith` internal error, structure is not an ordered int module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "`grind linarith` internal error, unexpected"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "`grind linarith` internal error, assigning variable out of order"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "linarith"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "search"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assign"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 101, 68, 215, 12, 32, 3, 85)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 173, 66, 15, 213, 143, 53, 172)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__4_value),LEAN_SCALAR_PTR_LITERAL(15, 219, 209, 154, 141, 10, 194, 145)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__8;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Grind_Arith_Linear_getDiseqValues___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getDiseqValues___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getDiseqValues___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getDiseqValues(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getDiseqValues___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findDiseq_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findDiseq_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Linear_inDiseqValues(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inDiseqValues___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Linear_geAvoiding_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_geAvoiding(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_geAvoiding___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Lean_Meta_Grind_Arith_Linear_geAvoiding_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_leAvoiding(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_leAvoiding___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "conflict"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 101, 68, 215, 12, 32, 3, 85)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 173, 66, 15, 213, 143, 53, 172)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 96, 199, 219, 74, 81, 53, 61)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__2;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findInt_x3f(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findInt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_findRat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_findRat___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findRat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findRat___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "split"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 101, 68, 215, 12, 32, 3, 85)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 173, 66, 15, 213, 143, 53, 172)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 40, 205, 216, 38, 159, 186, 145)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ", reusing "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ", diseqs: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 101, 68, 215, 12, 32, 3, 85)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 173, 66, 15, 213, 143, 53, 172)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "v: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", upper: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = ", lower, upper: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = ", **ignore diseq**, diseqs: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__12;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_processVar___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", lower: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__13_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_processVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "backtrack"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 101, 68, 215, 12, 32, 3, 85)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 173, 66, 15, 213, 143, 53, 172)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value_aux_3),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 181, 179, 222, 180, 216, 89, 61)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "skipping "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__3_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`grind linarith` internal cases, cases stack is empty"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__1_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Meta.Tactic.Grind.Arith.Linear.Search"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 92, .m_capacity = 92, .m_length = 91, .m_data = "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Search.0.Lean.Meta.Grind.Arith.Linear.findCase"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__5(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "resolved diseq split: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "backtracking "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__3;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__4;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__5;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__6;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "dec vars: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__8;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "resolve conflict, decision stack: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveConflict(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "`grind` internal error, eliminated variable must have equation associated with it"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "next var: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__0_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__1;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "found assignment"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__0_value;
static const lean_closure_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__0___boxed, .m_arity = 15, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3_value)} };
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "main loop"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_check___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_check___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_check___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "grind linarith"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_check___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_check___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Linear_check___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_Linear_check___lam__0___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_check___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_check___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_7_ = lean_st_ref_get(v___y_5_);
v_env_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_env_8_);
lean_dec(v___x_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__0));
v___x_46_ = l_Lean_stringToMessageData(v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3(lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v___y_59_; uint8_t v___y_60_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_);
v___y_59_ = _res.v0;
v___y_60_ = _res.v1;
}
if (v___y_60_ == 0)
{
lean_object* v_ltFn_x3f_61_; 
v_ltFn_x3f_61_ = lean_ctor_get(v___y_59_, 21);
lean_inc(v_ltFn_x3f_61_);
lean_dec(v___y_59_);
if (lean_obj_tag(v_ltFn_x3f_61_) == 1)
{
lean_object* v_val_62_; uint8_t v_tag_63_; 
v_val_62_ = lean_ctor_get(v_ltFn_x3f_61_, 0);
lean_inc(v_val_62_);
lean_dec_ref_known(v_ltFn_x3f_61_, 1);
v_tag_63_ = 0;
struct lean_results_1 _res = {v_val_62_, v_tag_63_};
return _res;
}
else
{
lean_object* v___x_64_; 
lean_dec(v_ltFn_x3f_61_);
v___x_64_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v___x_64_, v___y_54_, v___y_55_, v___y_56_, v___y_57_);
}
}
else
{
uint8_t v_tag_67_; 
v_tag_67_ = 1;
struct lean_results_1 _res = {v___y_59_, v_tag_67_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___boxed(lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3(v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
lean_dec(v___y_70_);
lean_dec(v___y_69_);
lean_dec(v___y_68_);
return v_res_80_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_81_ = lean_unsigned_to_nat(1u);
v___x_82_ = lean_nat_to_int(v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5(lean_object* v_k_83_, lean_object* v_x_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_97_ = l_Lean_instInhabitedExpr;
v___x_98_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0);
v___x_99_ = lean_int_dec_eq(v_k_83_, v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___y_100_; uint8_t v___y_101_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v___y_100_ = _res.v0;
v___y_101_ = _res.v1;
}
if (v___y_101_ == 0)
{
lean_object* v___y_102_; uint8_t v___y_103_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v___y_102_ = _res.v0;
v___y_103_ = _res.v1;
}
if (v___y_103_ == 0)
{
lean_object* v_vars_104_; lean_object* v_zsmulFn_105_; lean_object* v_size_106_; lean_object* v___x_107_; lean_object* v___y_109_; uint8_t v___x_112_; 
v_vars_104_ = lean_ctor_get(v___y_102_, 30);
lean_inc_ref(v_vars_104_);
lean_dec(v___y_102_);
v_zsmulFn_105_ = lean_ctor_get(v___y_100_, 23);
lean_inc_ref(v_zsmulFn_105_);
lean_dec(v___y_100_);
v_size_106_ = lean_ctor_get(v_vars_104_, 2);
v___x_107_ = l_Lean_mkIntLit(v_k_83_);
v___x_112_ = lean_nat_dec_lt(v_x_84_, v_size_106_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; 
lean_dec_ref(v_vars_104_);
v___x_113_ = l_outOfBounds___redArg(v___x_97_);
v___y_109_ = v___x_113_;
goto v___jp_108_;
}
else
{
lean_object* v___x_114_; 
v___x_114_ = l_Lean_PersistentArray_get_x21___redArg(v___x_97_, v_vars_104_, v_x_84_);
lean_dec_ref(v_vars_104_);
v___y_109_ = v___x_114_;
goto v___jp_108_;
}
v___jp_108_:
{
lean_object* v___x_110_; uint8_t v_tag_111_; 
v___x_110_ = l_Lean_mkAppB(v_zsmulFn_105_, v___x_107_, v___y_109_);
v_tag_111_ = 0;
struct lean_results_1 _res = {v___x_110_, v_tag_111_};
return _res;
}
}
else
{
uint8_t v_tag_115_; 
lean_dec(v___y_100_);
v_tag_115_ = 1;
struct lean_results_1 _res = {v___y_102_, v_tag_115_};
return _res;
}
}
else
{
uint8_t v_tag_116_; 
v_tag_116_ = 1;
struct lean_results_1 _res = {v___y_100_, v_tag_116_};
return _res;
}
}
else
{
lean_object* v___y_117_; uint8_t v___y_118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
lean_object* v_vars_119_; lean_object* v_size_120_; uint8_t v___x_121_; 
v_vars_119_ = lean_ctor_get(v___y_117_, 30);
lean_inc_ref(v_vars_119_);
lean_dec(v___y_117_);
v_size_120_ = lean_ctor_get(v_vars_119_, 2);
v___x_121_ = lean_nat_dec_lt(v_x_84_, v_size_120_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; uint8_t v_tag_123_; 
lean_dec_ref(v_vars_119_);
v___x_122_ = l_outOfBounds___redArg(v___x_97_);
v_tag_123_ = 0;
struct lean_results_1 _res = {v___x_122_, v_tag_123_};
return _res;
}
else
{
lean_object* v___x_124_; uint8_t v_tag_125_; 
v___x_124_ = l_Lean_PersistentArray_get_x21___redArg(v___x_97_, v_vars_119_, v_x_84_);
lean_dec_ref(v_vars_119_);
v_tag_125_ = 0;
struct lean_results_1 _res = {v___x_124_, v_tag_125_};
return _res;
}
}
else
{
uint8_t v_tag_126_; 
v_tag_126_ = 1;
struct lean_results_1 _res = {v___y_117_, v_tag_126_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_k_127_, lean_object* v_x_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5(v_k_127_, v_x_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec(v___y_130_);
lean_dec(v___y_129_);
lean_dec(v_x_128_);
lean_dec(v_k_127_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__6(lean_object* v_p_142_, lean_object* v_acc_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
if (!lean_is_scalar(v_p_142_))
{
lean_object* v_k_157_; lean_object* v_v_158_; lean_object* v_p_159_; lean_object* v___y_160_; uint8_t v___y_161_; 
v_k_157_ = lean_ctor_get(v_p_142_, 0);
v_v_158_ = lean_ctor_get(v_p_142_, 1);
v_p_159_ = lean_ctor_get(v_p_142_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (v___y_161_ == 0)
{
lean_object* v___y_162_; uint8_t v___y_163_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5(v_k_157_, v_v_158_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
if (v___y_163_ == 0)
{
lean_object* v_addFn_164_; lean_object* v___x_165_; 
v_addFn_164_ = lean_ctor_get(v___y_160_, 22);
lean_inc_ref(v_addFn_164_);
lean_dec(v___y_160_);
v___x_165_ = l_Lean_mkAppB(v_addFn_164_, v_acc_143_, v___y_162_);
v_p_142_ = v_p_159_;
v_acc_143_ = v___x_165_;
goto _start;
}
else
{
lean_dec(v___y_160_);
lean_dec_ref(v_acc_143_);
struct lean_results_1 _res = {v___y_162_, v___y_163_};
return _res;
}
}
else
{
uint8_t v_tag_168_; 
lean_dec_ref(v_acc_143_);
v_tag_168_ = 1;
struct lean_results_1 _res = {v___y_160_, v_tag_168_};
return _res;
}
}
else
{
uint8_t v_tag_156_; 
v_tag_156_ = 0;
struct lean_results_1 _res = {v_acc_143_, v_tag_156_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_p_169_, lean_object* v_acc_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__6(v_p_169_, v_acc_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec(v___y_173_);
lean_dec(v___y_172_);
lean_dec(v___y_171_);
lean_dec(v_p_169_);
return v_res_183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2(lean_object* v_p_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
if (!lean_is_scalar(v_p_184_))
{
lean_object* v_k_202_; lean_object* v_v_203_; lean_object* v_p_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
v_k_202_ = lean_ctor_get(v_p_184_, 0);
v_v_203_ = lean_ctor_get(v_p_184_, 1);
v_p_204_ = lean_ctor_get(v_p_184_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5(v_k_202_, v_v_203_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__6(v_p_204_, v___y_205_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
}
else
{
struct lean_results_1 _res = {v___y_205_, v___y_206_};
return _res;
}
}
else
{
lean_object* v___y_197_; uint8_t v___y_198_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
v___y_197_ = _res.v0;
v___y_198_ = _res.v1;
}
if (v___y_198_ == 0)
{
lean_object* v_zero_199_; uint8_t v_tag_200_; 
v_zero_199_ = lean_ctor_get(v___y_197_, 17);
lean_inc_ref(v_zero_199_);
lean_dec(v___y_197_);
v_tag_200_ = 0;
struct lean_results_1 _res = {v_zero_199_, v_tag_200_};
return _res;
}
else
{
uint8_t v_tag_201_; 
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_197_, v_tag_201_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2___boxed(lean_object* v_p_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2(v_p_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_);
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
lean_dec(v_p_209_);
return v_res_222_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__0));
v___x_225_ = l_Lean_stringToMessageData(v___x_224_);
return v___x_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1(lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v___y_238_; uint8_t v___y_239_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v_leFn_x3f_240_; 
v_leFn_x3f_240_ = lean_ctor_get(v___y_238_, 20);
lean_inc(v_leFn_x3f_240_);
lean_dec(v___y_238_);
if (lean_obj_tag(v_leFn_x3f_240_) == 1)
{
lean_object* v_val_241_; uint8_t v_tag_242_; 
v_val_241_ = lean_ctor_get(v_leFn_x3f_240_, 0);
lean_inc(v_val_241_);
lean_dec_ref_known(v_leFn_x3f_240_, 1);
v_tag_242_ = 0;
struct lean_results_1 _res = {v_val_241_, v_tag_242_};
return _res;
}
else
{
lean_object* v___x_243_; 
lean_dec(v_leFn_x3f_240_);
v___x_243_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v___x_243_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
}
}
else
{
uint8_t v_tag_246_; 
v_tag_246_ = 1;
struct lean_results_1 _res = {v___y_238_, v_tag_246_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___boxed(lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_){
_start:
{
lean_object* v_res_259_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1(v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
v_res_259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_259_, 0, _res.v0);
}
lean_dec(v___y_257_);
lean_dec_ref(v___y_256_);
lean_dec(v___y_255_);
lean_dec_ref(v___y_254_);
lean_dec(v___y_253_);
lean_dec_ref(v___y_252_);
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
lean_dec(v___y_249_);
lean_dec(v___y_248_);
lean_dec(v___y_247_);
return v_res_259_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0(lean_object* v_p_260_, uint8_t v_strict_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
if (v_strict_261_ == 0)
{
lean_object* v___y_274_; uint8_t v___y_275_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1(v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
lean_object* v___y_276_; uint8_t v___y_277_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2(v_p_260_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v___y_276_ = _res.v0;
v___y_277_ = _res.v1;
}
if (v___y_277_ == 0)
{
lean_object* v___y_278_; uint8_t v___y_279_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v___y_278_ = _res.v0;
v___y_279_ = _res.v1;
}
if (v___y_279_ == 0)
{
lean_object* v_ofNatZero_280_; lean_object* v___x_281_; uint8_t v_tag_282_; 
v_ofNatZero_280_ = lean_ctor_get(v___y_278_, 18);
lean_inc_ref(v_ofNatZero_280_);
lean_dec(v___y_278_);
v___x_281_ = l_Lean_mkAppB(v___y_274_, v___y_276_, v_ofNatZero_280_);
v_tag_282_ = 0;
struct lean_results_1 _res = {v___x_281_, v_tag_282_};
return _res;
}
else
{
uint8_t v_tag_283_; 
lean_dec(v___y_276_);
lean_dec(v___y_274_);
v_tag_283_ = 1;
struct lean_results_1 _res = {v___y_278_, v_tag_283_};
return _res;
}
}
else
{
lean_dec(v___y_274_);
struct lean_results_1 _res = {v___y_276_, v___y_277_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_274_, v___y_275_};
return _res;
}
}
else
{
lean_object* v___y_284_; uint8_t v___y_285_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3(v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
if (v___y_285_ == 0)
{
lean_object* v___y_286_; uint8_t v___y_287_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2(v_p_260_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (v___y_287_ == 0)
{
lean_object* v___y_288_; uint8_t v___y_289_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
lean_object* v_ofNatZero_290_; lean_object* v___x_291_; uint8_t v_tag_292_; 
v_ofNatZero_290_ = lean_ctor_get(v___y_288_, 18);
lean_inc_ref(v_ofNatZero_290_);
lean_dec(v___y_288_);
v___x_291_ = l_Lean_mkAppB(v___y_284_, v___y_286_, v_ofNatZero_290_);
v_tag_292_ = 0;
struct lean_results_1 _res = {v___x_291_, v_tag_292_};
return _res;
}
else
{
uint8_t v_tag_293_; 
lean_dec(v___y_286_);
lean_dec(v___y_284_);
v_tag_293_ = 1;
struct lean_results_1 _res = {v___y_288_, v_tag_293_};
return _res;
}
}
else
{
lean_dec(v___y_284_);
struct lean_results_1 _res = {v___y_286_, v___y_287_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_284_, v___y_285_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0___boxed(lean_object* v_p_294_, lean_object* v_strict_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
uint8_t v_strict_boxed_308_; lean_object* v_res_309_; 
v_strict_boxed_308_ = lean_unbox(v_strict_295_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0(v_p_294_, v_strict_boxed_308_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v___y_302_);
lean_dec_ref(v___y_301_);
lean_dec(v___y_300_);
lean_dec_ref(v___y_299_);
lean_dec(v___y_298_);
lean_dec(v___y_297_);
lean_dec(v___y_296_);
lean_dec(v_p_294_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0(lean_object* v_c_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
lean_object* v_p_323_; uint8_t v_strict_324_; 
v_p_323_ = lean_ctor_get(v_c_310_, 0);
v_strict_324_ = lean_ctor_get_uint8(v_c_310_, sizeof(void*)*2);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0(v_p_323_, v_strict_324_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0___boxed(lean_object* v_c_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0(v_c_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v_c_327_);
return v_res_340_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1(void){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__0));
v___x_343_ = l_Lean_stringToMessageData(v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(lean_object* v_c_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v___y_357_; uint8_t v___y_358_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0(v_c_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
if (v___y_358_ == 0)
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_359_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1);
v___x_360_ = l_Lean_MessageData_ofExpr(v___y_357_);
v___x_361_ = l_Lean_indentD(v___x_360_);
v___x_362_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_359_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v___x_362_, v_a_352_, v_a_353_, v_a_354_, v_a_355_);
}
else
{
uint8_t v_tag_365_; 
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_357_, v_tag_365_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___boxed(lean_object* v_c_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_c_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
lean_dec(v_a_373_);
lean_dec_ref(v_a_372_);
lean_dec(v_a_371_);
lean_dec_ref(v_a_370_);
lean_dec(v_a_369_);
lean_dec(v_a_368_);
lean_dec(v_a_367_);
lean_dec_ref(v_c_366_);
return v_res_379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected(lean_object* v_00_u03b1_380_, lean_object* v_c_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_c_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___boxed(lean_object* v_00_u03b1_396_, lean_object* v_c_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected(v_00_u03b1_396_, v_c_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec(v_a_408_);
lean_dec_ref(v_a_407_);
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
lean_dec(v_a_400_);
lean_dec(v_a_399_);
lean_dec(v_a_398_);
lean_dec_ref(v_c_397_);
return v_res_410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1(lean_object* v_00_u03b1_411_, lean_object* v_msg_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v_msg_412_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___boxed(lean_object* v_00_u03b1_427_, lean_object* v_msg_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
lean_object* v_res_441_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1(v_00_u03b1_427_, v_msg_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v___y_439_);
lean_dec_ref(v___y_438_);
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec(v___y_430_);
lean_dec(v___y_429_);
return v_res_441_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0(lean_object* v_a_445_, lean_object* v_b_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v___y_459_; uint8_t v___y_460_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
lean_object* v_type_461_; lean_object* v_u_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v_tag_469_; 
v_type_461_ = lean_ctor_get(v___y_459_, 2);
lean_inc_ref(v_type_461_);
v_u_462_ = lean_ctor_get(v___y_459_, 3);
lean_inc(v_u_462_);
lean_dec(v___y_459_);
v___x_463_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__1));
v___x_464_ = l_Lean_Level_succ___override(v_u_462_);
v___x_465_ = lean_box(0);
v___x_466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_466_, 0, v___x_464_);
lean_ctor_set(v___x_466_, 1, v___x_465_);
v___x_467_ = l_Lean_mkConst(v___x_463_, v___x_466_);
v___x_468_ = l_Lean_mkApp3(v___x_467_, v_type_461_, v_a_445_, v_b_446_);
v_tag_469_ = 0;
struct lean_results_1 _res = {v___x_468_, v_tag_469_};
return _res;
}
else
{
uint8_t v_tag_470_; 
lean_dec_ref(v_b_446_);
lean_dec_ref(v_a_445_);
v_tag_470_ = 1;
struct lean_results_1 _res = {v___y_459_, v_tag_470_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___boxed(lean_object* v_a_471_, lean_object* v_b_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_res_485_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0(v_a_471_, v_b_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v_res_485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_485_, 0, _res.v0);
}
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec(v___y_474_);
lean_dec(v___y_473_);
return v_res_485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0(lean_object* v_c_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v_p_499_; lean_object* v___y_500_; uint8_t v___y_501_; 
v_p_499_ = lean_ctor_get(v_c_486_, 0);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2(v_p_499_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_object* v___y_502_; uint8_t v___y_503_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v_ofNatZero_504_; lean_object* v___y_505_; uint8_t v___y_506_; 
v_ofNatZero_504_ = lean_ctor_get(v___y_502_, 18);
lean_inc_ref(v_ofNatZero_504_);
lean_dec(v___y_502_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0(v___y_500_, v_ofNatZero_504_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (v___y_506_ == 0)
{
lean_object* v___x_507_; uint8_t v_tag_508_; 
v___x_507_ = l_Lean_mkNot(v___y_505_);
v_tag_508_ = 0;
struct lean_results_1 _res = {v___x_507_, v_tag_508_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_505_, v___y_506_};
return _res;
}
}
else
{
uint8_t v_tag_509_; 
lean_dec(v___y_500_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_502_, v_tag_509_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_500_, v___y_501_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0___boxed(lean_object* v_c_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
lean_object* v_res_523_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0(v_c_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
lean_dec(v___y_521_);
lean_dec_ref(v___y_520_);
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v_c_510_);
return v_res_523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(lean_object* v_c_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
lean_object* v___y_537_; uint8_t v___y_538_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0(v_c_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_539_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1);
v___x_540_ = l_Lean_MessageData_ofExpr(v___y_537_);
v___x_541_ = l_Lean_indentD(v___x_540_);
v___x_542_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_542_, 0, v___x_539_);
lean_ctor_set(v___x_542_, 1, v___x_541_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v___x_542_, v_a_532_, v_a_533_, v_a_534_, v_a_535_);
}
else
{
uint8_t v_tag_545_; 
v_tag_545_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_545_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg___boxed(lean_object* v_c_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v_res_559_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_c_546_, v_a_547_, v_a_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_);
v_res_559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_559_, 0, _res.v0);
}
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec(v_a_551_);
lean_dec_ref(v_a_550_);
lean_dec(v_a_549_);
lean_dec(v_a_548_);
lean_dec(v_a_547_);
lean_dec_ref(v_c_546_);
return v_res_559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected(lean_object* v_00_u03b1_560_, lean_object* v_c_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_c_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___boxed(lean_object* v_00_u03b1_576_, lean_object* v_c_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
lean_object* v_res_590_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected(v_00_u03b1_576_, v_c_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v_a_588_);
lean_dec_ref(v_a_587_);
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
lean_dec(v_a_584_);
lean_dec_ref(v_a_583_);
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
lean_dec(v_a_580_);
lean_dec(v_a_579_);
lean_dec(v_a_578_);
lean_dec_ref(v_c_577_);
return v_res_590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected_spec__0(lean_object* v_c_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_p_604_; lean_object* v___y_605_; uint8_t v___y_606_; 
v_p_604_ = lean_ctor_get(v_c_591_, 0);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2(v_p_604_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v___y_607_; uint8_t v___y_608_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_607_ = _res.v0;
v___y_608_ = _res.v1;
}
if (v___y_608_ == 0)
{
lean_object* v_ofNatZero_609_; 
v_ofNatZero_609_ = lean_ctor_get(v___y_607_, 18);
lean_inc_ref(v_ofNatZero_609_);
lean_dec(v___y_607_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0(v___y_605_, v_ofNatZero_609_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
}
else
{
uint8_t v_tag_612_; 
lean_dec(v___y_605_);
v_tag_612_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_612_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_605_, v___y_606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected_spec__0___boxed(lean_object* v_c_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected_spec__0(v_c_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
lean_dec(v___y_616_);
lean_dec(v___y_615_);
lean_dec(v___y_614_);
lean_dec_ref(v_c_613_);
return v_res_626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg(lean_object* v_c_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_){
_start:
{
lean_object* v___y_640_; uint8_t v___y_641_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected_spec__0(v_c_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_);
v___y_640_ = _res.v0;
v___y_641_ = _res.v1;
}
if (v___y_641_ == 0)
{
lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_642_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg___closed__1);
v___x_643_ = l_Lean_MessageData_ofExpr(v___y_640_);
v___x_644_ = l_Lean_indentD(v___x_643_);
v___x_645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_642_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v___x_645_, v_a_635_, v_a_636_, v_a_637_, v_a_638_);
}
else
{
uint8_t v_tag_648_; 
v_tag_648_ = 1;
struct lean_results_1 _res = {v___y_640_, v_tag_648_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg___boxed(lean_object* v_c_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_){
_start:
{
lean_object* v_res_662_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg(v_c_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_);
v_res_662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_662_, 0, _res.v0);
}
lean_dec(v_a_660_);
lean_dec_ref(v_a_659_);
lean_dec(v_a_658_);
lean_dec_ref(v_a_657_);
lean_dec(v_a_656_);
lean_dec_ref(v_a_655_);
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
lean_dec(v_a_651_);
lean_dec(v_a_650_);
lean_dec_ref(v_c_649_);
return v_res_662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected(lean_object* v_00_u03b1_663_, lean_object* v_c_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg(v_c_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___boxed(lean_object* v_00_u03b1_679_, lean_object* v_c_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_){
_start:
{
lean_object* v_res_693_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected(v_00_u03b1_679_, v_c_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_);
v_res_693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_693_, 0, _res.v0);
}
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
lean_dec(v_a_689_);
lean_dec_ref(v_a_688_);
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
lean_dec(v_a_683_);
lean_dec(v_a_682_);
lean_dec(v_a_681_);
lean_dec_ref(v_c_680_);
return v_res_693_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__1(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_695_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__0));
v___x_696_ = l_Lean_stringToMessageData(v___x_695_);
return v___x_696_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar(lean_object* v_x_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v___y_710_; uint8_t v___y_711_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v_a_708_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_object* v_assignment_712_; lean_object* v_size_713_; uint8_t v___x_714_; 
v_assignment_712_ = lean_ctor_get(v___y_710_, 35);
lean_inc_ref(v_assignment_712_);
lean_dec(v___y_710_);
v_size_713_ = lean_ctor_get(v_assignment_712_, 2);
lean_inc(v_size_713_);
lean_dec_ref(v_assignment_712_);
v___x_714_ = lean_nat_dec_eq(v_x_697_, v_size_713_);
lean_dec(v_size_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; 
v___x_715_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1___redArg(v___x_715_, v_a_705_, v_a_706_, v_a_707_, v_a_708_);
}
else
{
lean_object* v___x_718_; uint8_t v_tag_719_; 
v___x_718_ = lean_box(0);
v_tag_719_ = 0;
struct lean_results_1 _res = {v___x_718_, v_tag_719_};
return _res;
}
}
else
{
uint8_t v_tag_720_; 
v_tag_720_ = 1;
struct lean_results_1 _res = {v___y_710_, v_tag_720_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar___boxed(lean_object* v_x_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar(v_x_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
lean_dec(v_a_730_);
lean_dec_ref(v_a_729_);
lean_dec(v_a_728_);
lean_dec_ref(v_a_727_);
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec(v_a_723_);
lean_dec(v_a_722_);
lean_dec(v_x_721_);
return v_res_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg(lean_object* v_cls_738_, lean_object* v_msg_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
lean_object* v_ref_745_; lean_object* v___y_746_; uint8_t v___y_747_; lean_object* v___x_748_; lean_object* v_traceState_749_; lean_object* v_env_750_; lean_object* v_nextMacroScope_751_; lean_object* v_ngen_752_; lean_object* v_auxDeclNGen_753_; lean_object* v_cache_754_; lean_object* v_recordedDeps_755_; lean_object* v_messages_756_; lean_object* v_infoState_757_; lean_object* v_snapshotTasks_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_786_; 
v_ref_745_ = lean_ctor_get(v___y_742_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2(v_msg_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_);
v___y_746_ = _res.v0;
v___y_747_ = _res.v1;
}
v___x_748_ = lean_st_ref_take(v___y_743_);
v_traceState_749_ = lean_ctor_get(v___x_748_, 4);
v_env_750_ = lean_ctor_get(v___x_748_, 0);
v_nextMacroScope_751_ = lean_ctor_get(v___x_748_, 1);
v_ngen_752_ = lean_ctor_get(v___x_748_, 2);
v_auxDeclNGen_753_ = lean_ctor_get(v___x_748_, 3);
v_cache_754_ = lean_ctor_get(v___x_748_, 5);
v_recordedDeps_755_ = lean_ctor_get(v___x_748_, 6);
v_messages_756_ = lean_ctor_get(v___x_748_, 7);
v_infoState_757_ = lean_ctor_get(v___x_748_, 8);
v_snapshotTasks_758_ = lean_ctor_get(v___x_748_, 9);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_786_ == 0)
{
v___x_760_ = v___x_748_;
v_isShared_761_ = v_isSharedCheck_786_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_snapshotTasks_758_);
lean_inc(v_infoState_757_);
lean_inc(v_messages_756_);
lean_inc(v_recordedDeps_755_);
lean_inc(v_cache_754_);
lean_inc(v_traceState_749_);
lean_inc(v_auxDeclNGen_753_);
lean_inc(v_ngen_752_);
lean_inc(v_nextMacroScope_751_);
lean_inc(v_env_750_);
lean_dec(v___x_748_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_786_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
uint64_t v_tid_762_; lean_object* v_traces_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_785_; 
v_tid_762_ = lean_ctor_get_uint64(v_traceState_749_, sizeof(void*)*1);
v_traces_763_ = lean_ctor_get(v_traceState_749_, 0);
v_isSharedCheck_785_ = !lean_is_exclusive(v_traceState_749_);
if (v_isSharedCheck_785_ == 0)
{
v___x_765_ = v_traceState_749_;
v_isShared_766_ = v_isSharedCheck_785_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_traces_763_);
lean_dec(v_traceState_749_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_785_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; lean_object* v___x_768_; double v___x_769_; uint8_t v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_778_; 
v___x_767_ = lean_box(0);
v___x_768_ = lean_box(0);
v___x_769_ = lean_float_of_bits(0ULL);
v___x_770_ = 0;
v___x_771_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__0));
v___x_772_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_772_, 0, v_cls_738_);
lean_ctor_set(v___x_772_, 1, v___x_768_);
lean_ctor_set(v___x_772_, 2, v___x_771_);
lean_ctor_set_float(v___x_772_, sizeof(void*)*3, v___x_769_);
lean_ctor_set_float(v___x_772_, sizeof(void*)*3 + 8, v___x_769_);
lean_ctor_set_uint8(v___x_772_, sizeof(void*)*3 + 16, v___x_770_);
v___x_773_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__1));
v___x_774_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_774_, 0, v___x_772_);
lean_ctor_set(v___x_774_, 1, v___y_746_);
lean_ctor_set(v___x_774_, 2, v___x_773_);
lean_inc(v_ref_745_);
v___x_775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_775_, 0, v_ref_745_);
lean_ctor_set(v___x_775_, 1, v___x_774_);
v___x_776_ = l_Lean_PersistentArray_push___redArg(v_traces_763_, v___x_775_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v___x_776_);
v___x_778_ = v___x_765_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_776_);
lean_ctor_set_uint64(v_reuseFailAlloc_784_, sizeof(void*)*1, v_tid_762_);
v___x_778_ = v_reuseFailAlloc_784_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
lean_object* v___x_780_; 
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 4, v___x_778_);
v___x_780_ = v___x_760_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_env_750_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_nextMacroScope_751_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_ngen_752_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v_auxDeclNGen_753_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_783_, 5, v_cache_754_);
lean_ctor_set(v_reuseFailAlloc_783_, 6, v_recordedDeps_755_);
lean_ctor_set(v_reuseFailAlloc_783_, 7, v_messages_756_);
lean_ctor_set(v_reuseFailAlloc_783_, 8, v_infoState_757_);
lean_ctor_set(v_reuseFailAlloc_783_, 9, v_snapshotTasks_758_);
v___x_780_ = v_reuseFailAlloc_783_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_781_; uint8_t v_tag_782_; 
v___x_781_ = lean_st_ref_put(v___y_743_, v___x_780_);
v_tag_782_ = 0;
struct lean_results_1 _res = {v___x_767_, v_tag_782_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___boxed(lean_object* v_cls_787_, lean_object* v_msg_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
lean_object* v_res_794_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg(v_cls_787_, v_msg_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
v_res_794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_794_, 0, _res.v0);
}
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
return v_res_794_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__8(void){
_start:
{
lean_object* v_cls_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v_cls_809_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5));
v___x_810_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
v___x_811_ = l_Lean_Name_append(v___x_810_, v_cls_809_);
return v___x_811_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__10(void){
_start:
{
lean_object* v___x_813_; lean_object* v___x_814_; 
v___x_813_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__9));
v___x_814_ = l_Lean_stringToMessageData(v___x_813_);
return v___x_814_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment(lean_object* v_x_816_, lean_object* v_v_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_){
_start:
{
lean_object* v_toCold_833_; lean_object* v_options_834_; uint8_t v_hasTrace_835_; 
v_toCold_833_ = lean_ctor_get(v_a_827_, 0);
v_options_834_ = lean_ctor_get(v_toCold_833_, 2);
v_hasTrace_835_ = lean_ctor_get_uint8(v_options_834_, sizeof(void*)*1);
if (v_hasTrace_835_ == 0)
{
lean_dec_ref(v_v_817_);
goto v___jp_830_;
}
else
{
lean_object* v_inheritedTraceOptions_836_; lean_object* v_cls_837_; lean_object* v___x_838_; uint8_t v___x_839_; 
v_inheritedTraceOptions_836_ = lean_ctor_get(v_toCold_833_, 11);
v_cls_837_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__5));
v___x_838_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__8, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__8);
v___x_839_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_836_, v_options_834_, v___x_838_);
if (v___x_839_ == 0)
{
lean_dec_ref(v_v_817_);
goto v___jp_830_;
}
else
{
lean_object* v___y_840_; uint8_t v___y_841_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_816_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v___y_841_ == 0)
{
lean_object* v_num_842_; lean_object* v_den_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_867_; 
v_num_842_ = lean_ctor_get(v_v_817_, 0);
v_den_843_ = lean_ctor_get(v_v_817_, 1);
v_isSharedCheck_867_ = !lean_is_exclusive(v_v_817_);
if (v_isSharedCheck_867_ == 0)
{
v___x_845_ = v_v_817_;
v_isShared_846_ = v_isSharedCheck_867_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_den_843_);
lean_inc(v_num_842_);
lean_dec(v_v_817_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_867_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_850_; 
v___x_847_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_840_);
v___x_848_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__10, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__10);
if (v_isShared_846_ == 0)
{
lean_ctor_set_tag(v___x_845_, 8);
lean_ctor_set(v___x_845_, 1, v___x_848_);
lean_ctor_set(v___x_845_, 0, v___x_847_);
v___x_850_ = v___x_845_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v___x_847_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v___x_848_);
v___x_850_ = v_reuseFailAlloc_866_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___y_852_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_858_ = lean_unsigned_to_nat(1u);
v___x_859_ = lean_nat_dec_eq(v_den_843_, v___x_858_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_860_ = l_Int_repr(v_num_842_);
lean_dec(v_num_842_);
v___x_861_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_862_ = lean_string_append(v___x_860_, v___x_861_);
v___x_863_ = l_Nat_reprFast(v_den_843_);
lean_dec(v_den_843_);
v___x_864_ = lean_string_append(v___x_862_, v___x_863_);
lean_dec_ref(v___x_863_);
v___y_852_ = v___x_864_;
goto v___jp_851_;
}
else
{
lean_object* v___x_865_; 
lean_dec(v_den_843_);
v___x_865_ = l_Int_repr(v_num_842_);
lean_dec(v_num_842_);
v___y_852_ = v___x_865_;
goto v___jp_851_;
}
v___jp_851_:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_853_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_853_, 0, v___y_852_);
v___x_854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_854_, 0, v___x_853_);
v___x_855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_850_);
lean_ctor_set(v___x_855_, 1, v___x_854_);
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg(v_cls_837_, v___x_855_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
}
}
}
}
else
{
uint8_t v_tag_868_; 
lean_dec_ref(v_v_817_);
v_tag_868_ = 1;
struct lean_results_1 _res = {v___y_840_, v_tag_868_};
return _res;
}
}
}
v___jp_830_:
{
lean_object* v___x_831_; uint8_t v_tag_832_; 
v___x_831_ = lean_box(0);
v_tag_832_ = 0;
struct lean_results_1 _res = {v___x_831_, v_tag_832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___boxed(lean_object* v_x_869_, lean_object* v_v_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v_res_883_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment(v_x_869_, v_v_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_);
v_res_883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_883_, 0, _res.v0);
}
lean_dec(v_a_881_);
lean_dec_ref(v_a_880_);
lean_dec(v_a_879_);
lean_dec_ref(v_a_878_);
lean_dec(v_a_877_);
lean_dec_ref(v_a_876_);
lean_dec(v_a_875_);
lean_dec_ref(v_a_874_);
lean_dec(v_a_873_);
lean_dec(v_a_872_);
lean_dec(v_a_871_);
lean_dec(v_x_869_);
return v_res_883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0(lean_object* v_cls_884_, lean_object* v_msg_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg(v_cls_884_, v_msg_885_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___boxed(lean_object* v_cls_900_, lean_object* v_msg_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
lean_object* v_res_914_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0(v_cls_900_, v_msg_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_);
v_res_914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_914_, 0, _res.v0);
}
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec(v___y_903_);
lean_dec(v___y_902_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___lam__0(lean_object* v_a_915_, lean_object* v_v_916_, lean_object* v_s_917_){
_start:
{
lean_object* v_structs_918_; lean_object* v_typeIdOf_919_; lean_object* v_exprToStructId_920_; lean_object* v_exprToStructIdEntries_921_; lean_object* v_forbiddenNatModules_922_; lean_object* v_natStructs_923_; lean_object* v_natTypeIdOf_924_; lean_object* v_exprToNatStructId_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v_structs_918_ = lean_ctor_get(v_s_917_, 0);
v_typeIdOf_919_ = lean_ctor_get(v_s_917_, 1);
v_exprToStructId_920_ = lean_ctor_get(v_s_917_, 2);
v_exprToStructIdEntries_921_ = lean_ctor_get(v_s_917_, 3);
v_forbiddenNatModules_922_ = lean_ctor_get(v_s_917_, 4);
v_natStructs_923_ = lean_ctor_get(v_s_917_, 5);
v_natTypeIdOf_924_ = lean_ctor_get(v_s_917_, 6);
v_exprToNatStructId_925_ = lean_ctor_get(v_s_917_, 7);
v___x_926_ = lean_array_get_size(v_structs_918_);
v___x_927_ = lean_nat_dec_lt(v_a_915_, v___x_926_);
if (v___x_927_ == 0)
{
lean_dec_ref(v_v_916_);
return v_s_917_;
}
else
{
lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_989_; 
lean_inc_ref(v_exprToNatStructId_925_);
lean_inc_ref(v_natTypeIdOf_924_);
lean_inc_ref(v_natStructs_923_);
lean_inc_ref(v_forbiddenNatModules_922_);
lean_inc_ref(v_exprToStructIdEntries_921_);
lean_inc_ref(v_exprToStructId_920_);
lean_inc_ref(v_typeIdOf_919_);
lean_inc_ref(v_structs_918_);
v_isSharedCheck_989_ = !lean_is_exclusive(v_s_917_);
if (v_isSharedCheck_989_ == 0)
{
lean_object* v_unused_990_; lean_object* v_unused_991_; lean_object* v_unused_992_; lean_object* v_unused_993_; lean_object* v_unused_994_; lean_object* v_unused_995_; lean_object* v_unused_996_; lean_object* v_unused_997_; 
v_unused_990_ = lean_ctor_get(v_s_917_, 7);
lean_dec(v_unused_990_);
v_unused_991_ = lean_ctor_get(v_s_917_, 6);
lean_dec(v_unused_991_);
v_unused_992_ = lean_ctor_get(v_s_917_, 5);
lean_dec(v_unused_992_);
v_unused_993_ = lean_ctor_get(v_s_917_, 4);
lean_dec(v_unused_993_);
v_unused_994_ = lean_ctor_get(v_s_917_, 3);
lean_dec(v_unused_994_);
v_unused_995_ = lean_ctor_get(v_s_917_, 2);
lean_dec(v_unused_995_);
v_unused_996_ = lean_ctor_get(v_s_917_, 1);
lean_dec(v_unused_996_);
v_unused_997_ = lean_ctor_get(v_s_917_, 0);
lean_dec(v_unused_997_);
v___x_929_ = v_s_917_;
v_isShared_930_ = v_isSharedCheck_989_;
goto v_resetjp_928_;
}
else
{
lean_dec(v_s_917_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_989_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
lean_object* v_v_931_; lean_object* v_id_932_; lean_object* v_ringId_x3f_933_; lean_object* v_type_934_; lean_object* v_u_935_; lean_object* v_intModuleInst_936_; lean_object* v_leInst_x3f_937_; lean_object* v_ltInst_x3f_938_; lean_object* v_lawfulOrderLTInst_x3f_939_; lean_object* v_isPreorderInst_x3f_940_; lean_object* v_orderedAddInst_x3f_941_; lean_object* v_isLinearInst_x3f_942_; lean_object* v_noNatDivInst_x3f_943_; lean_object* v_ringInst_x3f_944_; lean_object* v_commRingInst_x3f_945_; lean_object* v_orderedRingInst_x3f_946_; lean_object* v_fieldInst_x3f_947_; lean_object* v_charInst_x3f_948_; lean_object* v_zero_949_; lean_object* v_ofNatZero_950_; lean_object* v_one_x3f_951_; lean_object* v_leFn_x3f_952_; lean_object* v_ltFn_x3f_953_; lean_object* v_addFn_954_; lean_object* v_zsmulFn_955_; lean_object* v_nsmulFn_956_; lean_object* v_zsmulFn_x3f_957_; lean_object* v_nsmulFn_x3f_958_; lean_object* v_homomulFn_x3f_959_; lean_object* v_subFn_960_; lean_object* v_negFn_961_; lean_object* v_vars_962_; lean_object* v_varMap_963_; lean_object* v_lowers_964_; lean_object* v_uppers_965_; lean_object* v_diseqs_966_; lean_object* v_assignment_967_; uint8_t v_caseSplits_968_; lean_object* v_conflict_x3f_969_; lean_object* v_diseqSplits_970_; lean_object* v_elimEqs_971_; lean_object* v_elimStack_972_; lean_object* v_occurs_973_; lean_object* v_ignored_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_988_; 
v_v_931_ = lean_array_fget(v_structs_918_, v_a_915_);
v_id_932_ = lean_ctor_get(v_v_931_, 0);
v_ringId_x3f_933_ = lean_ctor_get(v_v_931_, 1);
v_type_934_ = lean_ctor_get(v_v_931_, 2);
v_u_935_ = lean_ctor_get(v_v_931_, 3);
v_intModuleInst_936_ = lean_ctor_get(v_v_931_, 4);
v_leInst_x3f_937_ = lean_ctor_get(v_v_931_, 5);
v_ltInst_x3f_938_ = lean_ctor_get(v_v_931_, 6);
v_lawfulOrderLTInst_x3f_939_ = lean_ctor_get(v_v_931_, 7);
v_isPreorderInst_x3f_940_ = lean_ctor_get(v_v_931_, 8);
v_orderedAddInst_x3f_941_ = lean_ctor_get(v_v_931_, 9);
v_isLinearInst_x3f_942_ = lean_ctor_get(v_v_931_, 10);
v_noNatDivInst_x3f_943_ = lean_ctor_get(v_v_931_, 11);
v_ringInst_x3f_944_ = lean_ctor_get(v_v_931_, 12);
v_commRingInst_x3f_945_ = lean_ctor_get(v_v_931_, 13);
v_orderedRingInst_x3f_946_ = lean_ctor_get(v_v_931_, 14);
v_fieldInst_x3f_947_ = lean_ctor_get(v_v_931_, 15);
v_charInst_x3f_948_ = lean_ctor_get(v_v_931_, 16);
v_zero_949_ = lean_ctor_get(v_v_931_, 17);
v_ofNatZero_950_ = lean_ctor_get(v_v_931_, 18);
v_one_x3f_951_ = lean_ctor_get(v_v_931_, 19);
v_leFn_x3f_952_ = lean_ctor_get(v_v_931_, 20);
v_ltFn_x3f_953_ = lean_ctor_get(v_v_931_, 21);
v_addFn_954_ = lean_ctor_get(v_v_931_, 22);
v_zsmulFn_955_ = lean_ctor_get(v_v_931_, 23);
v_nsmulFn_956_ = lean_ctor_get(v_v_931_, 24);
v_zsmulFn_x3f_957_ = lean_ctor_get(v_v_931_, 25);
v_nsmulFn_x3f_958_ = lean_ctor_get(v_v_931_, 26);
v_homomulFn_x3f_959_ = lean_ctor_get(v_v_931_, 27);
v_subFn_960_ = lean_ctor_get(v_v_931_, 28);
v_negFn_961_ = lean_ctor_get(v_v_931_, 29);
v_vars_962_ = lean_ctor_get(v_v_931_, 30);
v_varMap_963_ = lean_ctor_get(v_v_931_, 31);
v_lowers_964_ = lean_ctor_get(v_v_931_, 32);
v_uppers_965_ = lean_ctor_get(v_v_931_, 33);
v_diseqs_966_ = lean_ctor_get(v_v_931_, 34);
v_assignment_967_ = lean_ctor_get(v_v_931_, 35);
v_caseSplits_968_ = lean_ctor_get_uint8(v_v_931_, sizeof(void*)*42);
v_conflict_x3f_969_ = lean_ctor_get(v_v_931_, 36);
v_diseqSplits_970_ = lean_ctor_get(v_v_931_, 37);
v_elimEqs_971_ = lean_ctor_get(v_v_931_, 38);
v_elimStack_972_ = lean_ctor_get(v_v_931_, 39);
v_occurs_973_ = lean_ctor_get(v_v_931_, 40);
v_ignored_974_ = lean_ctor_get(v_v_931_, 41);
v_isSharedCheck_988_ = !lean_is_exclusive(v_v_931_);
if (v_isSharedCheck_988_ == 0)
{
v___x_976_ = v_v_931_;
v_isShared_977_ = v_isSharedCheck_988_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_ignored_974_);
lean_inc(v_occurs_973_);
lean_inc(v_elimStack_972_);
lean_inc(v_elimEqs_971_);
lean_inc(v_diseqSplits_970_);
lean_inc(v_conflict_x3f_969_);
lean_inc(v_assignment_967_);
lean_inc(v_diseqs_966_);
lean_inc(v_uppers_965_);
lean_inc(v_lowers_964_);
lean_inc(v_varMap_963_);
lean_inc(v_vars_962_);
lean_inc(v_negFn_961_);
lean_inc(v_subFn_960_);
lean_inc(v_homomulFn_x3f_959_);
lean_inc(v_nsmulFn_x3f_958_);
lean_inc(v_zsmulFn_x3f_957_);
lean_inc(v_nsmulFn_956_);
lean_inc(v_zsmulFn_955_);
lean_inc(v_addFn_954_);
lean_inc(v_ltFn_x3f_953_);
lean_inc(v_leFn_x3f_952_);
lean_inc(v_one_x3f_951_);
lean_inc(v_ofNatZero_950_);
lean_inc(v_zero_949_);
lean_inc(v_charInst_x3f_948_);
lean_inc(v_fieldInst_x3f_947_);
lean_inc(v_orderedRingInst_x3f_946_);
lean_inc(v_commRingInst_x3f_945_);
lean_inc(v_ringInst_x3f_944_);
lean_inc(v_noNatDivInst_x3f_943_);
lean_inc(v_isLinearInst_x3f_942_);
lean_inc(v_orderedAddInst_x3f_941_);
lean_inc(v_isPreorderInst_x3f_940_);
lean_inc(v_lawfulOrderLTInst_x3f_939_);
lean_inc(v_ltInst_x3f_938_);
lean_inc(v_leInst_x3f_937_);
lean_inc(v_intModuleInst_936_);
lean_inc(v_u_935_);
lean_inc(v_type_934_);
lean_inc(v_ringId_x3f_933_);
lean_inc(v_id_932_);
lean_dec(v_v_931_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_988_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v___x_978_; lean_object* v_xs_x27_979_; lean_object* v___x_980_; lean_object* v___x_982_; 
v___x_978_ = lean_box(0);
v_xs_x27_979_ = lean_array_fset(v_structs_918_, v_a_915_, v___x_978_);
v___x_980_ = l_Lean_PersistentArray_push___redArg(v_assignment_967_, v_v_916_);
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 35, v___x_980_);
v___x_982_ = v___x_976_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_id_932_);
lean_ctor_set(v_reuseFailAlloc_987_, 1, v_ringId_x3f_933_);
lean_ctor_set(v_reuseFailAlloc_987_, 2, v_type_934_);
lean_ctor_set(v_reuseFailAlloc_987_, 3, v_u_935_);
lean_ctor_set(v_reuseFailAlloc_987_, 4, v_intModuleInst_936_);
lean_ctor_set(v_reuseFailAlloc_987_, 5, v_leInst_x3f_937_);
lean_ctor_set(v_reuseFailAlloc_987_, 6, v_ltInst_x3f_938_);
lean_ctor_set(v_reuseFailAlloc_987_, 7, v_lawfulOrderLTInst_x3f_939_);
lean_ctor_set(v_reuseFailAlloc_987_, 8, v_isPreorderInst_x3f_940_);
lean_ctor_set(v_reuseFailAlloc_987_, 9, v_orderedAddInst_x3f_941_);
lean_ctor_set(v_reuseFailAlloc_987_, 10, v_isLinearInst_x3f_942_);
lean_ctor_set(v_reuseFailAlloc_987_, 11, v_noNatDivInst_x3f_943_);
lean_ctor_set(v_reuseFailAlloc_987_, 12, v_ringInst_x3f_944_);
lean_ctor_set(v_reuseFailAlloc_987_, 13, v_commRingInst_x3f_945_);
lean_ctor_set(v_reuseFailAlloc_987_, 14, v_orderedRingInst_x3f_946_);
lean_ctor_set(v_reuseFailAlloc_987_, 15, v_fieldInst_x3f_947_);
lean_ctor_set(v_reuseFailAlloc_987_, 16, v_charInst_x3f_948_);
lean_ctor_set(v_reuseFailAlloc_987_, 17, v_zero_949_);
lean_ctor_set(v_reuseFailAlloc_987_, 18, v_ofNatZero_950_);
lean_ctor_set(v_reuseFailAlloc_987_, 19, v_one_x3f_951_);
lean_ctor_set(v_reuseFailAlloc_987_, 20, v_leFn_x3f_952_);
lean_ctor_set(v_reuseFailAlloc_987_, 21, v_ltFn_x3f_953_);
lean_ctor_set(v_reuseFailAlloc_987_, 22, v_addFn_954_);
lean_ctor_set(v_reuseFailAlloc_987_, 23, v_zsmulFn_955_);
lean_ctor_set(v_reuseFailAlloc_987_, 24, v_nsmulFn_956_);
lean_ctor_set(v_reuseFailAlloc_987_, 25, v_zsmulFn_x3f_957_);
lean_ctor_set(v_reuseFailAlloc_987_, 26, v_nsmulFn_x3f_958_);
lean_ctor_set(v_reuseFailAlloc_987_, 27, v_homomulFn_x3f_959_);
lean_ctor_set(v_reuseFailAlloc_987_, 28, v_subFn_960_);
lean_ctor_set(v_reuseFailAlloc_987_, 29, v_negFn_961_);
lean_ctor_set(v_reuseFailAlloc_987_, 30, v_vars_962_);
lean_ctor_set(v_reuseFailAlloc_987_, 31, v_varMap_963_);
lean_ctor_set(v_reuseFailAlloc_987_, 32, v_lowers_964_);
lean_ctor_set(v_reuseFailAlloc_987_, 33, v_uppers_965_);
lean_ctor_set(v_reuseFailAlloc_987_, 34, v_diseqs_966_);
lean_ctor_set(v_reuseFailAlloc_987_, 35, v___x_980_);
lean_ctor_set(v_reuseFailAlloc_987_, 36, v_conflict_x3f_969_);
lean_ctor_set(v_reuseFailAlloc_987_, 37, v_diseqSplits_970_);
lean_ctor_set(v_reuseFailAlloc_987_, 38, v_elimEqs_971_);
lean_ctor_set(v_reuseFailAlloc_987_, 39, v_elimStack_972_);
lean_ctor_set(v_reuseFailAlloc_987_, 40, v_occurs_973_);
lean_ctor_set(v_reuseFailAlloc_987_, 41, v_ignored_974_);
lean_ctor_set_uint8(v_reuseFailAlloc_987_, sizeof(void*)*42, v_caseSplits_968_);
v___x_982_ = v_reuseFailAlloc_987_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_983_ = lean_array_fset(v_xs_x27_979_, v_a_915_, v___x_982_);
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 0, v___x_983_);
v___x_985_ = v___x_929_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v_typeIdOf_919_);
lean_ctor_set(v_reuseFailAlloc_986_, 2, v_exprToStructId_920_);
lean_ctor_set(v_reuseFailAlloc_986_, 3, v_exprToStructIdEntries_921_);
lean_ctor_set(v_reuseFailAlloc_986_, 4, v_forbiddenNatModules_922_);
lean_ctor_set(v_reuseFailAlloc_986_, 5, v_natStructs_923_);
lean_ctor_set(v_reuseFailAlloc_986_, 6, v_natTypeIdOf_924_);
lean_ctor_set(v_reuseFailAlloc_986_, 7, v_exprToNatStructId_925_);
v___x_985_ = v_reuseFailAlloc_986_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
return v___x_985_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___lam__0___boxed(lean_object* v_a_998_, lean_object* v_v_999_, lean_object* v_s_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___lam__0(v_a_998_, v_v_999_, v_s_1000_);
lean_dec(v_a_998_);
return v_res_1001_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(lean_object* v_x_1002_, lean_object* v_v_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v___f_1016_; lean_object* v___y_1017_; uint8_t v___y_1018_; 
lean_inc_ref(v_v_1003_);
lean_inc(v_a_1004_);
v___f_1016_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1016_, 0, v_a_1004_);
lean_closure_set(v___f_1016_, 1, v_v_1003_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_checkIsNextVar(v_x_1002_, v_a_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1017_ = _res.v0;
v___y_1018_ = _res.v1;
}
if (v___y_1018_ == 0)
{
lean_object* v___y_1019_; uint8_t v___y_1020_; 
lean_dec(v___y_1017_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment(v_x_1002_, v_v_1003_, v_a_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
if (v___y_1020_ == 0)
{
lean_object* v___x_1021_; 
lean_dec(v___y_1019_);
v___x_1021_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1021_, v___f_1016_, v_a_1005_);
}
else
{
lean_dec_ref(v___f_1016_);
struct lean_results_1 _res = {v___y_1019_, v___y_1020_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1016_);
lean_dec_ref(v_v_1003_);
struct lean_results_1 _res = {v___y_1017_, v___y_1018_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment___boxed(lean_object* v_x_1024_, lean_object* v_v_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_1024_, v_v_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
lean_dec(v_a_1034_);
lean_dec_ref(v_a_1033_);
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
lean_dec(v_a_1030_);
lean_dec_ref(v_a_1029_);
lean_dec(v_a_1028_);
lean_dec(v_a_1027_);
lean_dec(v_a_1026_);
lean_dec(v_x_1024_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__0(lean_object* v_a_1039_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Rat_ofInt(v_a_1039_);
return v___x_1040_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2_spec__5(lean_object* v_as_1041_, size_t v_sz_1042_, size_t v_i_1043_, lean_object* v_b_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
uint8_t v___x_1057_; 
v___x_1057_ = lean_usize_dec_lt(v_i_1043_, v_sz_1042_);
if (v___x_1057_ == 0)
{
uint8_t v_tag_1058_; 
v_tag_1058_ = 0;
struct lean_results_1 _res = {v_b_1044_, v_tag_1058_};
return _res;
}
else
{
lean_object* v_snd_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1108_; 
v_snd_1059_ = lean_ctor_get(v_b_1044_, 1);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_b_1044_);
if (v_isSharedCheck_1108_ == 0)
{
lean_object* v_unused_1109_; 
v_unused_1109_ = lean_ctor_get(v_b_1044_, 0);
lean_dec(v_unused_1109_);
v___x_1061_ = v_b_1044_;
v_isShared_1062_ = v_isSharedCheck_1108_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_snd_1059_);
lean_dec(v_b_1044_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1108_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v_a_1063_; lean_object* v_p_1064_; uint8_t v_strict_1065_; lean_object* v___x_1066_; lean_object* v_a_1068_; 
v_a_1063_ = lean_array_uget_borrowed(v_as_1041_, v_i_1043_);
v_p_1064_ = lean_ctor_get(v_a_1063_, 0);
v_strict_1065_ = lean_ctor_get_uint8(v_a_1063_, sizeof(void*)*2);
v___x_1066_ = lean_box(0);
if (lean_obj_tag(v_p_1064_) == 1)
{
lean_object* v_k_1076_; lean_object* v_p_1077_; lean_object* v___y_1078_; uint8_t v___y_1079_; 
v_k_1076_ = lean_ctor_get(v_p_1064_, 0);
v_p_1077_ = lean_ctor_get(v_p_1064_, 2);
lean_inc(v_p_1077_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1077_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_);
v___y_1078_ = _res.v0;
v___y_1079_ = _res.v1;
}
if (v___y_1079_ == 0)
{
if (lean_obj_tag(v___y_1078_) == 1)
{
lean_object* v_val_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1100_; 
v_val_1080_ = lean_ctor_get(v___y_1078_, 0);
v_isSharedCheck_1100_ = !lean_is_exclusive(v___y_1078_);
if (v_isSharedCheck_1100_ == 0)
{
v___x_1082_ = v___y_1078_;
v_isShared_1083_ = v_isSharedCheck_1100_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_val_1080_);
lean_dec(v___y_1078_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1100_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
lean_inc(v_k_1076_);
v___x_1084_ = l_Rat_ofInt(v_k_1076_);
v___x_1085_ = l_Rat_neg(v___x_1084_);
v___x_1086_ = l_Rat_div(v_val_1080_, v___x_1085_);
lean_dec(v_val_1080_);
if (lean_obj_tag(v_snd_1059_) == 1)
{
lean_object* v_val_1092_; lean_object* v_fst_1093_; lean_object* v_snd_1094_; uint8_t v___x_1095_; 
v_val_1092_ = lean_ctor_get(v_snd_1059_, 0);
v_fst_1093_ = lean_ctor_get(v_val_1092_, 0);
v_snd_1094_ = lean_ctor_get(v_val_1092_, 1);
lean_inc_ref(v___x_1086_);
lean_inc(v_fst_1093_);
v___x_1095_ = l_Rat_blt(v_fst_1093_, v___x_1086_);
if (v___x_1095_ == 0)
{
uint8_t v___x_1096_; 
v___x_1096_ = l_instDecidableEqRat_decEq(v___x_1086_, v_fst_1093_);
if (v___x_1096_ == 0)
{
lean_dec_ref(v___x_1086_);
lean_del_object(v___x_1082_);
v_a_1068_ = v_snd_1059_;
goto v___jp_1067_;
}
else
{
if (v_strict_1065_ == 0)
{
lean_dec_ref(v___x_1086_);
lean_del_object(v___x_1082_);
v_a_1068_ = v_snd_1059_;
goto v___jp_1067_;
}
else
{
uint8_t v_strict_1097_; 
v_strict_1097_ = lean_ctor_get_uint8(v_snd_1094_, sizeof(void*)*2);
if (v_strict_1097_ == 0)
{
lean_dec_ref_known(v_snd_1059_, 1);
goto v___jp_1087_;
}
else
{
lean_dec_ref(v___x_1086_);
lean_del_object(v___x_1082_);
v_a_1068_ = v_snd_1059_;
goto v___jp_1067_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_1059_, 1);
goto v___jp_1087_;
}
}
else
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
lean_del_object(v___x_1082_);
lean_dec(v_snd_1059_);
lean_inc(v_a_1063_);
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1086_);
lean_ctor_set(v___x_1098_, 1, v_a_1063_);
v___x_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
v_a_1068_ = v___x_1099_;
goto v___jp_1067_;
}
v___jp_1087_:
{
lean_object* v___x_1088_; lean_object* v___x_1090_; 
lean_inc(v_a_1063_);
v___x_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1086_);
lean_ctor_set(v___x_1088_, 1, v_a_1063_);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 0, v___x_1088_);
v___x_1090_ = v___x_1082_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v___x_1088_);
v___x_1090_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
v_a_1068_ = v___x_1090_;
goto v___jp_1067_;
}
}
}
}
else
{
lean_object* v___y_1101_; uint8_t v___y_1102_; 
lean_dec(v___y_1078_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1063_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_);
v___y_1101_ = _res.v0;
v___y_1102_ = _res.v1;
}
if (v___y_1102_ == 0)
{
lean_dec(v___y_1101_);
v_a_1068_ = v_snd_1059_;
goto v___jp_1067_;
}
else
{
uint8_t v_tag_1103_; 
lean_del_object(v___x_1061_);
lean_dec(v_snd_1059_);
v_tag_1103_ = 1;
struct lean_results_1 _res = {v___y_1101_, v_tag_1103_};
return _res;
}
}
}
else
{
uint8_t v_tag_1104_; 
lean_del_object(v___x_1061_);
lean_dec(v_snd_1059_);
v_tag_1104_ = 1;
struct lean_results_1 _res = {v___y_1078_, v_tag_1104_};
return _res;
}
}
else
{
lean_object* v___y_1105_; uint8_t v___y_1106_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1063_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_dec(v___y_1105_);
v_a_1068_ = v_snd_1059_;
goto v___jp_1067_;
}
else
{
uint8_t v_tag_1107_; 
lean_del_object(v___x_1061_);
lean_dec(v_snd_1059_);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___y_1105_, v_tag_1107_};
return _res;
}
}
v___jp_1067_:
{
lean_object* v___x_1070_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 1, v_a_1068_);
lean_ctor_set(v___x_1061_, 0, v___x_1066_);
v___x_1070_ = v___x_1061_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v_a_1068_);
v___x_1070_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
size_t v___x_1071_; size_t v___x_1072_; 
v___x_1071_ = ((size_t)1ULL);
v___x_1072_ = lean_usize_add(v_i_1043_, v___x_1071_);
v_i_1043_ = v___x_1072_;
v_b_1044_ = v___x_1070_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_as_1110_, lean_object* v_sz_1111_, lean_object* v_i_1112_, lean_object* v_b_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
size_t v_sz_boxed_1126_; size_t v_i_boxed_1127_; lean_object* v_res_1128_; 
v_sz_boxed_1126_ = lean_unbox_usize(v_sz_1111_);
lean_dec(v_sz_1111_);
v_i_boxed_1127_ = lean_unbox_usize(v_i_1112_);
lean_dec(v_i_1112_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2_spec__5(v_as_1110_, v_sz_boxed_1126_, v_i_boxed_1127_, v_b_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
v_res_1128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1128_, 0, _res.v0);
}
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
lean_dec(v___y_1118_);
lean_dec_ref(v___y_1117_);
lean_dec(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec(v___y_1114_);
lean_dec_ref(v_as_1110_);
return v_res_1128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2(lean_object* v_as_1129_, size_t v_sz_1130_, size_t v_i_1131_, lean_object* v_b_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
uint8_t v___x_1145_; 
v___x_1145_ = lean_usize_dec_lt(v_i_1131_, v_sz_1130_);
if (v___x_1145_ == 0)
{
uint8_t v_tag_1146_; 
v_tag_1146_ = 0;
struct lean_results_1 _res = {v_b_1132_, v_tag_1146_};
return _res;
}
else
{
lean_object* v_snd_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1196_; 
v_snd_1147_ = lean_ctor_get(v_b_1132_, 1);
v_isSharedCheck_1196_ = !lean_is_exclusive(v_b_1132_);
if (v_isSharedCheck_1196_ == 0)
{
lean_object* v_unused_1197_; 
v_unused_1197_ = lean_ctor_get(v_b_1132_, 0);
lean_dec(v_unused_1197_);
v___x_1149_ = v_b_1132_;
v_isShared_1150_ = v_isSharedCheck_1196_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_snd_1147_);
lean_dec(v_b_1132_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1196_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v_a_1151_; lean_object* v_p_1152_; uint8_t v_strict_1153_; lean_object* v___x_1154_; lean_object* v_a_1156_; 
v_a_1151_ = lean_array_uget_borrowed(v_as_1129_, v_i_1131_);
v_p_1152_ = lean_ctor_get(v_a_1151_, 0);
v_strict_1153_ = lean_ctor_get_uint8(v_a_1151_, sizeof(void*)*2);
v___x_1154_ = lean_box(0);
if (lean_obj_tag(v_p_1152_) == 1)
{
lean_object* v_k_1164_; lean_object* v_p_1165_; lean_object* v___y_1166_; uint8_t v___y_1167_; 
v_k_1164_ = lean_ctor_get(v_p_1152_, 0);
v_p_1165_ = lean_ctor_get(v_p_1152_, 2);
lean_inc(v_p_1165_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1165_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
v___y_1166_ = _res.v0;
v___y_1167_ = _res.v1;
}
if (v___y_1167_ == 0)
{
if (lean_obj_tag(v___y_1166_) == 1)
{
lean_object* v_val_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1188_; 
v_val_1168_ = lean_ctor_get(v___y_1166_, 0);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___y_1166_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1170_ = v___y_1166_;
v_isShared_1171_ = v_isSharedCheck_1188_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_val_1168_);
lean_dec(v___y_1166_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1188_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; 
lean_inc(v_k_1164_);
v___x_1172_ = l_Rat_ofInt(v_k_1164_);
v___x_1173_ = l_Rat_neg(v___x_1172_);
v___x_1174_ = l_Rat_div(v_val_1168_, v___x_1173_);
lean_dec(v_val_1168_);
if (lean_obj_tag(v_snd_1147_) == 1)
{
lean_object* v_val_1180_; lean_object* v_fst_1181_; lean_object* v_snd_1182_; uint8_t v___x_1183_; 
v_val_1180_ = lean_ctor_get(v_snd_1147_, 0);
v_fst_1181_ = lean_ctor_get(v_val_1180_, 0);
v_snd_1182_ = lean_ctor_get(v_val_1180_, 1);
lean_inc_ref(v___x_1174_);
lean_inc(v_fst_1181_);
v___x_1183_ = l_Rat_blt(v_fst_1181_, v___x_1174_);
if (v___x_1183_ == 0)
{
uint8_t v___x_1184_; 
v___x_1184_ = l_instDecidableEqRat_decEq(v___x_1174_, v_fst_1181_);
if (v___x_1184_ == 0)
{
lean_dec_ref(v___x_1174_);
lean_del_object(v___x_1170_);
v_a_1156_ = v_snd_1147_;
goto v___jp_1155_;
}
else
{
if (v_strict_1153_ == 0)
{
lean_dec_ref(v___x_1174_);
lean_del_object(v___x_1170_);
v_a_1156_ = v_snd_1147_;
goto v___jp_1155_;
}
else
{
uint8_t v_strict_1185_; 
v_strict_1185_ = lean_ctor_get_uint8(v_snd_1182_, sizeof(void*)*2);
if (v_strict_1185_ == 0)
{
lean_dec_ref_known(v_snd_1147_, 1);
goto v___jp_1175_;
}
else
{
lean_dec_ref(v___x_1174_);
lean_del_object(v___x_1170_);
v_a_1156_ = v_snd_1147_;
goto v___jp_1155_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_1147_, 1);
goto v___jp_1175_;
}
}
else
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
lean_del_object(v___x_1170_);
lean_dec(v_snd_1147_);
lean_inc(v_a_1151_);
v___x_1186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1174_);
lean_ctor_set(v___x_1186_, 1, v_a_1151_);
v___x_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
v_a_1156_ = v___x_1187_;
goto v___jp_1155_;
}
v___jp_1175_:
{
lean_object* v___x_1176_; lean_object* v___x_1178_; 
lean_inc(v_a_1151_);
v___x_1176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1174_);
lean_ctor_set(v___x_1176_, 1, v_a_1151_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 0, v___x_1176_);
v___x_1178_ = v___x_1170_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
v_a_1156_ = v___x_1178_;
goto v___jp_1155_;
}
}
}
}
else
{
lean_object* v___y_1189_; uint8_t v___y_1190_; 
lean_dec(v___y_1166_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1151_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
if (v___y_1190_ == 0)
{
lean_dec(v___y_1189_);
v_a_1156_ = v_snd_1147_;
goto v___jp_1155_;
}
else
{
uint8_t v_tag_1191_; 
lean_del_object(v___x_1149_);
lean_dec(v_snd_1147_);
v_tag_1191_ = 1;
struct lean_results_1 _res = {v___y_1189_, v_tag_1191_};
return _res;
}
}
}
else
{
uint8_t v_tag_1192_; 
lean_del_object(v___x_1149_);
lean_dec(v_snd_1147_);
v_tag_1192_ = 1;
struct lean_results_1 _res = {v___y_1166_, v_tag_1192_};
return _res;
}
}
else
{
lean_object* v___y_1193_; uint8_t v___y_1194_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1151_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
if (v___y_1194_ == 0)
{
lean_dec(v___y_1193_);
v_a_1156_ = v_snd_1147_;
goto v___jp_1155_;
}
else
{
uint8_t v_tag_1195_; 
lean_del_object(v___x_1149_);
lean_dec(v_snd_1147_);
v_tag_1195_ = 1;
struct lean_results_1 _res = {v___y_1193_, v_tag_1195_};
return _res;
}
}
v___jp_1155_:
{
lean_object* v___x_1158_; 
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 1, v_a_1156_);
lean_ctor_set(v___x_1149_, 0, v___x_1154_);
v___x_1158_ = v___x_1149_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v___x_1154_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_a_1156_);
v___x_1158_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
size_t v___x_1159_; size_t v___x_1160_; 
v___x_1159_ = ((size_t)1ULL);
v___x_1160_ = lean_usize_add(v_i_1131_, v___x_1159_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2_spec__5(v_as_1129_, v_sz_1130_, v___x_1160_, v___x_1158_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2___boxed(lean_object* v_as_1198_, lean_object* v_sz_1199_, lean_object* v_i_1200_, lean_object* v_b_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
size_t v_sz_boxed_1214_; size_t v_i_boxed_1215_; lean_object* v_res_1216_; 
v_sz_boxed_1214_ = lean_unbox_usize(v_sz_1199_);
lean_dec(v_sz_1199_);
v_i_boxed_1215_ = lean_unbox_usize(v_i_1200_);
lean_dec(v_i_1200_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2(v_as_1198_, v_sz_boxed_1214_, v_i_boxed_1215_, v_b_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
v_res_1216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1216_, 0, _res.v0);
}
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v_as_1198_);
return v_res_1216_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_1217_, size_t v_sz_1218_, size_t v_i_1219_, lean_object* v_b_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_){
_start:
{
uint8_t v___x_1233_; 
v___x_1233_ = lean_usize_dec_lt(v_i_1219_, v_sz_1218_);
if (v___x_1233_ == 0)
{
uint8_t v_tag_1234_; 
v_tag_1234_ = 0;
struct lean_results_1 _res = {v_b_1220_, v_tag_1234_};
return _res;
}
else
{
lean_object* v_snd_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1284_; 
v_snd_1235_ = lean_ctor_get(v_b_1220_, 1);
v_isSharedCheck_1284_ = !lean_is_exclusive(v_b_1220_);
if (v_isSharedCheck_1284_ == 0)
{
lean_object* v_unused_1285_; 
v_unused_1285_ = lean_ctor_get(v_b_1220_, 0);
lean_dec(v_unused_1285_);
v___x_1237_ = v_b_1220_;
v_isShared_1238_ = v_isSharedCheck_1284_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_snd_1235_);
lean_dec(v_b_1220_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1284_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v_a_1239_; lean_object* v_p_1240_; uint8_t v_strict_1241_; lean_object* v___x_1242_; lean_object* v_a_1244_; 
v_a_1239_ = lean_array_uget_borrowed(v_as_1217_, v_i_1219_);
v_p_1240_ = lean_ctor_get(v_a_1239_, 0);
v_strict_1241_ = lean_ctor_get_uint8(v_a_1239_, sizeof(void*)*2);
v___x_1242_ = lean_box(0);
if (lean_obj_tag(v_p_1240_) == 1)
{
lean_object* v_k_1252_; lean_object* v_p_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
v_k_1252_ = lean_ctor_get(v_p_1240_, 0);
v_p_1253_ = lean_ctor_get(v_p_1240_, 2);
lean_inc(v_p_1253_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1253_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
if (lean_obj_tag(v___y_1254_) == 1)
{
lean_object* v_val_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1276_; 
v_val_1256_ = lean_ctor_get(v___y_1254_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___y_1254_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1258_ = v___y_1254_;
v_isShared_1259_ = v_isSharedCheck_1276_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_val_1256_);
lean_dec(v___y_1254_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1276_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
lean_inc(v_k_1252_);
v___x_1260_ = l_Rat_ofInt(v_k_1252_);
v___x_1261_ = l_Rat_neg(v___x_1260_);
v___x_1262_ = l_Rat_div(v_val_1256_, v___x_1261_);
lean_dec(v_val_1256_);
if (lean_obj_tag(v_snd_1235_) == 1)
{
lean_object* v_val_1268_; lean_object* v_fst_1269_; lean_object* v_snd_1270_; uint8_t v___x_1271_; 
v_val_1268_ = lean_ctor_get(v_snd_1235_, 0);
v_fst_1269_ = lean_ctor_get(v_val_1268_, 0);
v_snd_1270_ = lean_ctor_get(v_val_1268_, 1);
lean_inc_ref(v___x_1262_);
lean_inc(v_fst_1269_);
v___x_1271_ = l_Rat_blt(v_fst_1269_, v___x_1262_);
if (v___x_1271_ == 0)
{
uint8_t v___x_1272_; 
v___x_1272_ = l_instDecidableEqRat_decEq(v___x_1262_, v_fst_1269_);
if (v___x_1272_ == 0)
{
lean_dec_ref(v___x_1262_);
lean_del_object(v___x_1258_);
v_a_1244_ = v_snd_1235_;
goto v___jp_1243_;
}
else
{
if (v_strict_1241_ == 0)
{
lean_dec_ref(v___x_1262_);
lean_del_object(v___x_1258_);
v_a_1244_ = v_snd_1235_;
goto v___jp_1243_;
}
else
{
uint8_t v_strict_1273_; 
v_strict_1273_ = lean_ctor_get_uint8(v_snd_1270_, sizeof(void*)*2);
if (v_strict_1273_ == 0)
{
lean_dec_ref_known(v_snd_1235_, 1);
goto v___jp_1263_;
}
else
{
lean_dec_ref(v___x_1262_);
lean_del_object(v___x_1258_);
v_a_1244_ = v_snd_1235_;
goto v___jp_1243_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_1235_, 1);
goto v___jp_1263_;
}
}
else
{
lean_object* v___x_1274_; lean_object* v___x_1275_; 
lean_del_object(v___x_1258_);
lean_dec(v_snd_1235_);
lean_inc(v_a_1239_);
v___x_1274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1262_);
lean_ctor_set(v___x_1274_, 1, v_a_1239_);
v___x_1275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1274_);
v_a_1244_ = v___x_1275_;
goto v___jp_1243_;
}
v___jp_1263_:
{
lean_object* v___x_1264_; lean_object* v___x_1266_; 
lean_inc(v_a_1239_);
v___x_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1262_);
lean_ctor_set(v___x_1264_, 1, v_a_1239_);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 0, v___x_1264_);
v___x_1266_ = v___x_1258_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v___x_1264_);
v___x_1266_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
v_a_1244_ = v___x_1266_;
goto v___jp_1243_;
}
}
}
}
else
{
lean_object* v___y_1277_; uint8_t v___y_1278_; 
lean_dec(v___y_1254_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1239_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
if (v___y_1278_ == 0)
{
lean_dec(v___y_1277_);
v_a_1244_ = v_snd_1235_;
goto v___jp_1243_;
}
else
{
uint8_t v_tag_1279_; 
lean_del_object(v___x_1237_);
lean_dec(v_snd_1235_);
v_tag_1279_ = 1;
struct lean_results_1 _res = {v___y_1277_, v_tag_1279_};
return _res;
}
}
}
else
{
uint8_t v_tag_1280_; 
lean_del_object(v___x_1237_);
lean_dec(v_snd_1235_);
v_tag_1280_ = 1;
struct lean_results_1 _res = {v___y_1254_, v_tag_1280_};
return _res;
}
}
else
{
lean_object* v___y_1281_; uint8_t v___y_1282_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1239_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
if (v___y_1282_ == 0)
{
lean_dec(v___y_1281_);
v_a_1244_ = v_snd_1235_;
goto v___jp_1243_;
}
else
{
uint8_t v_tag_1283_; 
lean_del_object(v___x_1237_);
lean_dec(v_snd_1235_);
v_tag_1283_ = 1;
struct lean_results_1 _res = {v___y_1281_, v_tag_1283_};
return _res;
}
}
v___jp_1243_:
{
lean_object* v___x_1246_; 
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 1, v_a_1244_);
lean_ctor_set(v___x_1237_, 0, v___x_1242_);
v___x_1246_ = v___x_1237_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v___x_1242_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v_a_1244_);
v___x_1246_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
size_t v___x_1247_; size_t v___x_1248_; 
v___x_1247_ = ((size_t)1ULL);
v___x_1248_ = lean_usize_add(v_i_1219_, v___x_1247_);
v_i_1219_ = v___x_1248_;
v_b_1220_ = v___x_1246_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_1286_, lean_object* v_sz_1287_, lean_object* v_i_1288_, lean_object* v_b_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
size_t v_sz_boxed_1302_; size_t v_i_boxed_1303_; lean_object* v_res_1304_; 
v_sz_boxed_1302_ = lean_unbox_usize(v_sz_1287_);
lean_dec(v_sz_1287_);
v_i_boxed_1303_ = lean_unbox_usize(v_i_1288_);
lean_dec(v_i_1288_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3_spec__4(v_as_1286_, v_sz_boxed_1302_, v_i_boxed_1303_, v_b_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
v_res_1304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1304_, 0, _res.v0);
}
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
lean_dec(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec(v___y_1290_);
lean_dec_ref(v_as_1286_);
return v_res_1304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3(lean_object* v_as_1305_, size_t v_sz_1306_, size_t v_i_1307_, lean_object* v_b_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
uint8_t v___x_1321_; 
v___x_1321_ = lean_usize_dec_lt(v_i_1307_, v_sz_1306_);
if (v___x_1321_ == 0)
{
uint8_t v_tag_1322_; 
v_tag_1322_ = 0;
struct lean_results_1 _res = {v_b_1308_, v_tag_1322_};
return _res;
}
else
{
lean_object* v_snd_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1372_; 
v_snd_1323_ = lean_ctor_get(v_b_1308_, 1);
v_isSharedCheck_1372_ = !lean_is_exclusive(v_b_1308_);
if (v_isSharedCheck_1372_ == 0)
{
lean_object* v_unused_1373_; 
v_unused_1373_ = lean_ctor_get(v_b_1308_, 0);
lean_dec(v_unused_1373_);
v___x_1325_ = v_b_1308_;
v_isShared_1326_ = v_isSharedCheck_1372_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_snd_1323_);
lean_dec(v_b_1308_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1372_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v_a_1327_; lean_object* v_p_1328_; uint8_t v_strict_1329_; lean_object* v___x_1330_; lean_object* v_a_1332_; 
v_a_1327_ = lean_array_uget_borrowed(v_as_1305_, v_i_1307_);
v_p_1328_ = lean_ctor_get(v_a_1327_, 0);
v_strict_1329_ = lean_ctor_get_uint8(v_a_1327_, sizeof(void*)*2);
v___x_1330_ = lean_box(0);
if (lean_obj_tag(v_p_1328_) == 1)
{
lean_object* v_k_1340_; lean_object* v_p_1341_; lean_object* v___y_1342_; uint8_t v___y_1343_; 
v_k_1340_ = lean_ctor_get(v_p_1328_, 0);
v_p_1341_ = lean_ctor_get(v_p_1328_, 2);
lean_inc(v_p_1341_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1341_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
v___y_1342_ = _res.v0;
v___y_1343_ = _res.v1;
}
if (v___y_1343_ == 0)
{
if (lean_obj_tag(v___y_1342_) == 1)
{
lean_object* v_val_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1364_; 
v_val_1344_ = lean_ctor_get(v___y_1342_, 0);
v_isSharedCheck_1364_ = !lean_is_exclusive(v___y_1342_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1346_ = v___y_1342_;
v_isShared_1347_ = v_isSharedCheck_1364_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_val_1344_);
lean_dec(v___y_1342_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1364_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
lean_inc(v_k_1340_);
v___x_1348_ = l_Rat_ofInt(v_k_1340_);
v___x_1349_ = l_Rat_neg(v___x_1348_);
v___x_1350_ = l_Rat_div(v_val_1344_, v___x_1349_);
lean_dec(v_val_1344_);
if (lean_obj_tag(v_snd_1323_) == 1)
{
lean_object* v_val_1356_; lean_object* v_fst_1357_; lean_object* v_snd_1358_; uint8_t v___x_1359_; 
v_val_1356_ = lean_ctor_get(v_snd_1323_, 0);
v_fst_1357_ = lean_ctor_get(v_val_1356_, 0);
v_snd_1358_ = lean_ctor_get(v_val_1356_, 1);
lean_inc_ref(v___x_1350_);
lean_inc(v_fst_1357_);
v___x_1359_ = l_Rat_blt(v_fst_1357_, v___x_1350_);
if (v___x_1359_ == 0)
{
uint8_t v___x_1360_; 
v___x_1360_ = l_instDecidableEqRat_decEq(v___x_1350_, v_fst_1357_);
if (v___x_1360_ == 0)
{
lean_dec_ref(v___x_1350_);
lean_del_object(v___x_1346_);
v_a_1332_ = v_snd_1323_;
goto v___jp_1331_;
}
else
{
if (v_strict_1329_ == 0)
{
lean_dec_ref(v___x_1350_);
lean_del_object(v___x_1346_);
v_a_1332_ = v_snd_1323_;
goto v___jp_1331_;
}
else
{
uint8_t v_strict_1361_; 
v_strict_1361_ = lean_ctor_get_uint8(v_snd_1358_, sizeof(void*)*2);
if (v_strict_1361_ == 0)
{
lean_dec_ref_known(v_snd_1323_, 1);
goto v___jp_1351_;
}
else
{
lean_dec_ref(v___x_1350_);
lean_del_object(v___x_1346_);
v_a_1332_ = v_snd_1323_;
goto v___jp_1331_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_1323_, 1);
goto v___jp_1351_;
}
}
else
{
lean_object* v___x_1362_; lean_object* v___x_1363_; 
lean_del_object(v___x_1346_);
lean_dec(v_snd_1323_);
lean_inc(v_a_1327_);
v___x_1362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1362_, 0, v___x_1350_);
lean_ctor_set(v___x_1362_, 1, v_a_1327_);
v___x_1363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1362_);
v_a_1332_ = v___x_1363_;
goto v___jp_1331_;
}
v___jp_1351_:
{
lean_object* v___x_1352_; lean_object* v___x_1354_; 
lean_inc(v_a_1327_);
v___x_1352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
lean_ctor_set(v___x_1352_, 1, v_a_1327_);
if (v_isShared_1347_ == 0)
{
lean_ctor_set(v___x_1346_, 0, v___x_1352_);
v___x_1354_ = v___x_1346_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1352_);
v___x_1354_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
v_a_1332_ = v___x_1354_;
goto v___jp_1331_;
}
}
}
}
else
{
lean_object* v___y_1365_; uint8_t v___y_1366_; 
lean_dec(v___y_1342_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1327_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
lean_dec(v___y_1365_);
v_a_1332_ = v_snd_1323_;
goto v___jp_1331_;
}
else
{
uint8_t v_tag_1367_; 
lean_del_object(v___x_1325_);
lean_dec(v_snd_1323_);
v_tag_1367_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1367_};
return _res;
}
}
}
else
{
uint8_t v_tag_1368_; 
lean_del_object(v___x_1325_);
lean_dec(v_snd_1323_);
v_tag_1368_ = 1;
struct lean_results_1 _res = {v___y_1342_, v_tag_1368_};
return _res;
}
}
else
{
lean_object* v___y_1369_; uint8_t v___y_1370_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1327_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
v___y_1369_ = _res.v0;
v___y_1370_ = _res.v1;
}
if (v___y_1370_ == 0)
{
lean_dec(v___y_1369_);
v_a_1332_ = v_snd_1323_;
goto v___jp_1331_;
}
else
{
uint8_t v_tag_1371_; 
lean_del_object(v___x_1325_);
lean_dec(v_snd_1323_);
v_tag_1371_ = 1;
struct lean_results_1 _res = {v___y_1369_, v_tag_1371_};
return _res;
}
}
v___jp_1331_:
{
lean_object* v___x_1334_; 
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 1, v_a_1332_);
lean_ctor_set(v___x_1325_, 0, v___x_1330_);
v___x_1334_ = v___x_1325_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1330_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v_a_1332_);
v___x_1334_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
size_t v___x_1335_; size_t v___x_1336_; 
v___x_1335_ = ((size_t)1ULL);
v___x_1336_ = lean_usize_add(v_i_1307_, v___x_1335_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3_spec__4(v_as_1305_, v_sz_1306_, v___x_1336_, v___x_1334_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1374_, lean_object* v_sz_1375_, lean_object* v_i_1376_, lean_object* v_b_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
size_t v_sz_boxed_1390_; size_t v_i_boxed_1391_; lean_object* v_res_1392_; 
v_sz_boxed_1390_ = lean_unbox_usize(v_sz_1375_);
lean_dec(v_sz_1375_);
v_i_boxed_1391_ = lean_unbox_usize(v_i_1376_);
lean_dec(v_i_1376_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3(v_as_1374_, v_sz_boxed_1390_, v_i_boxed_1391_, v_b_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec(v___y_1380_);
lean_dec(v___y_1379_);
lean_dec(v___y_1378_);
lean_dec_ref(v_as_1374_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1(lean_object* v_init_1393_, lean_object* v_n_1394_, lean_object* v_b_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_){
_start:
{
if (lean_ptr_tag(v_n_1394_) == 0)
{
lean_object* v_cs_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; size_t v_sz_1411_; size_t v___x_1412_; lean_object* v___y_1413_; uint8_t v___y_1414_; 
v_cs_1408_ = lean_ctor_get(v_n_1394_, 0);
v___x_1409_ = lean_box(0);
v___x_1410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1409_);
lean_ctor_set(v___x_1410_, 1, v_b_1395_);
v_sz_1411_ = lean_array_size(v_cs_1408_);
v___x_1412_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__2(v_init_1393_, v_cs_1408_, v_sz_1411_, v___x_1412_, v___x_1410_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
v___y_1413_ = _res.v0;
v___y_1414_ = _res.v1;
}
if (v___y_1414_ == 0)
{
lean_object* v_fst_1415_; 
v_fst_1415_ = lean_ctor_get(v___y_1413_, 0);
if (!lean_is_scalar(v_fst_1415_))
{
lean_object* v_val_1419_; uint8_t v_tag_1420_; 
lean_inc_ref(v_fst_1415_);
lean_dec(v___y_1413_);
v_val_1419_ = lean_ctor_get(v_fst_1415_, 0);
lean_inc(v_val_1419_);
lean_dec_ref_known(v_fst_1415_, 1);
v_tag_1420_ = 0;
struct lean_results_1 _res = {v_val_1419_, v_tag_1420_};
return _res;
}
else
{
lean_object* v_snd_1416_; lean_object* v___x_1417_; uint8_t v_tag_1418_; 
v_snd_1416_ = lean_ctor_get(v___y_1413_, 1);
lean_inc(v_snd_1416_);
lean_dec(v___y_1413_);
v___x_1417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1417_, 0, v_snd_1416_);
v_tag_1418_ = 0;
struct lean_results_1 _res = {v___x_1417_, v_tag_1418_};
return _res;
}
}
else
{
uint8_t v_tag_1421_; 
v_tag_1421_ = 1;
struct lean_results_1 _res = {v___y_1413_, v_tag_1421_};
return _res;
}
}
else
{
lean_object* v_vs_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; size_t v_sz_1425_; size_t v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; 
v_vs_1422_ = lean_ctor_get(v_n_1394_, 0);
v___x_1423_ = lean_box(0);
v___x_1424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
lean_ctor_set(v___x_1424_, 1, v_b_1395_);
v_sz_1425_ = lean_array_size(v_vs_1422_);
v___x_1426_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__3(v_vs_1422_, v_sz_1425_, v___x_1426_, v___x_1424_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
if (v___y_1428_ == 0)
{
lean_object* v_fst_1429_; 
v_fst_1429_ = lean_ctor_get(v___y_1427_, 0);
if (!lean_is_scalar(v_fst_1429_))
{
lean_object* v_val_1433_; uint8_t v_tag_1434_; 
lean_inc_ref(v_fst_1429_);
lean_dec(v___y_1427_);
v_val_1433_ = lean_ctor_get(v_fst_1429_, 0);
lean_inc(v_val_1433_);
lean_dec_ref_known(v_fst_1429_, 1);
v_tag_1434_ = 0;
struct lean_results_1 _res = {v_val_1433_, v_tag_1434_};
return _res;
}
else
{
lean_object* v_snd_1430_; lean_object* v___x_1431_; uint8_t v_tag_1432_; 
v_snd_1430_ = lean_ctor_get(v___y_1427_, 1);
lean_inc(v_snd_1430_);
lean_dec(v___y_1427_);
v___x_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1431_, 0, v_snd_1430_);
v_tag_1432_ = 0;
struct lean_results_1 _res = {v___x_1431_, v_tag_1432_};
return _res;
}
}
else
{
uint8_t v_tag_1435_; 
v_tag_1435_ = 1;
struct lean_results_1 _res = {v___y_1427_, v_tag_1435_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__2(lean_object* v_init_1436_, lean_object* v_as_1437_, size_t v_sz_1438_, size_t v_i_1439_, lean_object* v_b_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
uint8_t v___x_1453_; 
v___x_1453_ = lean_usize_dec_lt(v_i_1439_, v_sz_1438_);
if (v___x_1453_ == 0)
{
uint8_t v_tag_1454_; 
v_tag_1454_ = 0;
struct lean_results_1 _res = {v_b_1440_, v_tag_1454_};
return _res;
}
else
{
lean_object* v_snd_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1477_; 
v_snd_1455_ = lean_ctor_get(v_b_1440_, 1);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_b_1440_);
if (v_isSharedCheck_1477_ == 0)
{
lean_object* v_unused_1478_; 
v_unused_1478_ = lean_ctor_get(v_b_1440_, 0);
lean_dec(v_unused_1478_);
v___x_1457_ = v_b_1440_;
v_isShared_1458_ = v_isSharedCheck_1477_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_snd_1455_);
lean_dec(v_b_1440_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1477_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v___x_1459_; lean_object* v_a_1460_; lean_object* v___y_1461_; uint8_t v___y_1462_; 
v___x_1459_ = lean_box(0);
v_a_1460_ = lean_array_uget_borrowed(v_as_1437_, v_i_1439_);
lean_inc(v_snd_1455_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1(v_init_1436_, v_a_1460_, v_snd_1455_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v___y_1461_ = _res.v0;
v___y_1462_ = _res.v1;
}
if (v___y_1462_ == 0)
{
if (lean_obj_tag(v___y_1461_) == 0)
{
lean_object* v___x_1463_; lean_object* v___x_1465_; 
v___x_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1463_, 0, v___y_1461_);
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 0, v___x_1463_);
v___x_1465_ = v___x_1457_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v___x_1463_);
lean_ctor_set(v_reuseFailAlloc_1467_, 1, v_snd_1455_);
v___x_1465_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
uint8_t v_tag_1466_; 
v_tag_1466_ = 0;
struct lean_results_1 _res = {v___x_1465_, v_tag_1466_};
return _res;
}
}
else
{
lean_object* v_a_1468_; lean_object* v___x_1470_; 
lean_dec(v_snd_1455_);
v_a_1468_ = lean_ctor_get(v___y_1461_, 0);
lean_inc(v_a_1468_);
lean_dec_ref_known(v___y_1461_, 1);
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 1, v_a_1468_);
lean_ctor_set(v___x_1457_, 0, v___x_1459_);
v___x_1470_ = v___x_1457_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1475_, 1, v_a_1468_);
v___x_1470_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
size_t v___x_1471_; size_t v___x_1472_; 
v___x_1471_ = ((size_t)1ULL);
v___x_1472_ = lean_usize_add(v_i_1439_, v___x_1471_);
v_i_1439_ = v___x_1472_;
v_b_1440_ = v___x_1470_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1476_; 
lean_del_object(v___x_1457_);
lean_dec(v_snd_1455_);
v_tag_1476_ = 1;
struct lean_results_1 _res = {v___y_1461_, v_tag_1476_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_init_1479_ = _args[0];
lean_object* v_as_1480_ = _args[1];
lean_object* v_sz_1481_ = _args[2];
lean_object* v_i_1482_ = _args[3];
lean_object* v_b_1483_ = _args[4];
lean_object* v___y_1484_ = _args[5];
lean_object* v___y_1485_ = _args[6];
lean_object* v___y_1486_ = _args[7];
lean_object* v___y_1487_ = _args[8];
lean_object* v___y_1488_ = _args[9];
lean_object* v___y_1489_ = _args[10];
lean_object* v___y_1490_ = _args[11];
lean_object* v___y_1491_ = _args[12];
lean_object* v___y_1492_ = _args[13];
lean_object* v___y_1493_ = _args[14];
lean_object* v___y_1494_ = _args[15];
lean_object* v___y_1495_ = _args[16];
_start:
{
size_t v_sz_boxed_1496_; size_t v_i_boxed_1497_; lean_object* v_res_1498_; 
v_sz_boxed_1496_ = lean_unbox_usize(v_sz_1481_);
lean_dec(v_sz_1481_);
v_i_boxed_1497_ = lean_unbox_usize(v_i_1482_);
lean_dec(v_i_1482_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1_spec__2(v_init_1479_, v_as_1480_, v_sz_boxed_1496_, v_i_boxed_1497_, v_b_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_);
v_res_1498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1498_, 0, _res.v0);
}
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
lean_dec(v___y_1488_);
lean_dec_ref(v___y_1487_);
lean_dec(v___y_1486_);
lean_dec(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v_as_1480_);
lean_dec(v_init_1479_);
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1___boxed(lean_object* v_init_1499_, lean_object* v_n_1500_, lean_object* v_b_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v_res_1514_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1(v_init_1499_, v_n_1500_, v_b_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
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
lean_dec_ref(v_n_1500_);
lean_dec(v_init_1499_);
return v_res_1514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1(lean_object* v_t_1515_, lean_object* v_init_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v_root_1529_; lean_object* v_tail_1530_; lean_object* v___y_1531_; uint8_t v___y_1532_; 
v_root_1529_ = lean_ctor_get(v_t_1515_, 0);
v_tail_1530_ = lean_ctor_get(v_t_1515_, 1);
lean_inc(v_init_1516_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__1(v_init_1516_, v_root_1529_, v_init_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v___y_1531_ = _res.v0;
v___y_1532_ = _res.v1;
}
lean_dec(v_init_1516_);
if (v___y_1532_ == 0)
{
if (lean_obj_tag(v___y_1531_) == 0)
{
lean_object* v_a_1533_; uint8_t v_tag_1534_; 
v_a_1533_ = lean_ctor_get(v___y_1531_, 0);
lean_inc(v_a_1533_);
lean_dec_ref_known(v___y_1531_, 1);
v_tag_1534_ = 0;
struct lean_results_1 _res = {v_a_1533_, v_tag_1534_};
return _res;
}
else
{
lean_object* v_a_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; size_t v_sz_1538_; size_t v___x_1539_; lean_object* v___y_1540_; uint8_t v___y_1541_; 
v_a_1535_ = lean_ctor_get(v___y_1531_, 0);
lean_inc(v_a_1535_);
lean_dec_ref_known(v___y_1531_, 1);
v___x_1536_ = lean_box(0);
v___x_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1536_);
lean_ctor_set(v___x_1537_, 1, v_a_1535_);
v_sz_1538_ = lean_array_size(v_tail_1530_);
v___x_1539_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1_spec__2(v_tail_1530_, v_sz_1538_, v___x_1539_, v___x_1537_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
lean_object* v_fst_1542_; 
v_fst_1542_ = lean_ctor_get(v___y_1540_, 0);
if (!lean_is_scalar(v_fst_1542_))
{
lean_object* v_val_1545_; uint8_t v_tag_1546_; 
lean_inc_ref(v_fst_1542_);
lean_dec(v___y_1540_);
v_val_1545_ = lean_ctor_get(v_fst_1542_, 0);
lean_inc(v_val_1545_);
lean_dec_ref_known(v_fst_1542_, 1);
v_tag_1546_ = 0;
struct lean_results_1 _res = {v_val_1545_, v_tag_1546_};
return _res;
}
else
{
lean_object* v_snd_1543_; uint8_t v_tag_1544_; 
v_snd_1543_ = lean_ctor_get(v___y_1540_, 1);
lean_inc(v_snd_1543_);
lean_dec(v___y_1540_);
v_tag_1544_ = 0;
struct lean_results_1 _res = {v_snd_1543_, v_tag_1544_};
return _res;
}
}
else
{
uint8_t v_tag_1547_; 
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1547_};
return _res;
}
}
}
else
{
uint8_t v_tag_1548_; 
v_tag_1548_ = 1;
struct lean_results_1 _res = {v___y_1531_, v_tag_1548_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1___boxed(lean_object* v_t_1549_, lean_object* v_init_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
lean_object* v_res_1563_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1(v_t_1549_, v_init_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
v_res_1563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1563_, 0, _res.v0);
}
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec_ref(v_t_1549_);
return v_res_1563_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0(void){
_start:
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_1564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f(lean_object* v_x_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v___x_1578_; lean_object* v___y_1579_; uint8_t v___y_1580_; 
v___x_1578_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0, &l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_);
v___y_1579_ = _res.v0;
v___y_1580_ = _res.v1;
}
if (v___y_1580_ == 0)
{
lean_object* v_lowers_1581_; lean_object* v_size_1582_; lean_object* v___x_1583_; uint8_t v___x_1584_; 
v_lowers_1581_ = lean_ctor_get(v___y_1579_, 32);
lean_inc_ref(v_lowers_1581_);
lean_dec(v___y_1579_);
v_size_1582_ = lean_ctor_get(v_lowers_1581_, 2);
v___x_1583_ = lean_box(0);
v___x_1584_ = lean_nat_dec_lt(v_x_1565_, v_size_1582_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1585_; lean_object* v___y_1586_; uint8_t v___y_1587_; 
lean_dec_ref(v_lowers_1581_);
v___x_1585_ = l_outOfBounds___redArg(v___x_1578_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1(v___x_1585_, v___x_1583_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_);
v___y_1586_ = _res.v0;
v___y_1587_ = _res.v1;
}
lean_dec(v___x_1585_);
struct lean_results_1 _res = {v___y_1586_, v___y_1587_};
return _res;
}
else
{
lean_object* v___x_1588_; lean_object* v___y_1589_; uint8_t v___y_1590_; 
v___x_1588_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1578_, v_lowers_1581_, v_x_1565_);
lean_dec_ref(v_lowers_1581_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestLower_x3f_spec__1(v___x_1588_, v___x_1583_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
lean_dec(v___x_1588_);
struct lean_results_1 _res = {v___y_1589_, v___y_1590_};
return _res;
}
}
else
{
uint8_t v_tag_1591_; 
v_tag_1591_ = 1;
struct lean_results_1 _res = {v___y_1579_, v_tag_1591_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___boxed(lean_object* v_x_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f(v_x_1592_, v_a_1593_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_);
v_res_1605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1605_, 0, _res.v0);
}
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
lean_dec(v_x_1592_);
return v_res_1605_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_as_1606_, size_t v_sz_1607_, size_t v_i_1608_, lean_object* v_b_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_){
_start:
{
uint8_t v___x_1622_; 
v___x_1622_ = lean_usize_dec_lt(v_i_1608_, v_sz_1607_);
if (v___x_1622_ == 0)
{
uint8_t v_tag_1623_; 
v_tag_1623_ = 0;
struct lean_results_1 _res = {v_b_1609_, v_tag_1623_};
return _res;
}
else
{
lean_object* v_snd_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1673_; 
v_snd_1624_ = lean_ctor_get(v_b_1609_, 1);
v_isSharedCheck_1673_ = !lean_is_exclusive(v_b_1609_);
if (v_isSharedCheck_1673_ == 0)
{
lean_object* v_unused_1674_; 
v_unused_1674_ = lean_ctor_get(v_b_1609_, 0);
lean_dec(v_unused_1674_);
v___x_1626_ = v_b_1609_;
v_isShared_1627_ = v_isSharedCheck_1673_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_snd_1624_);
lean_dec(v_b_1609_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1673_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v_a_1628_; lean_object* v_p_1629_; uint8_t v_strict_1630_; lean_object* v___x_1631_; lean_object* v_a_1633_; 
v_a_1628_ = lean_array_uget_borrowed(v_as_1606_, v_i_1608_);
v_p_1629_ = lean_ctor_get(v_a_1628_, 0);
v_strict_1630_ = lean_ctor_get_uint8(v_a_1628_, sizeof(void*)*2);
v___x_1631_ = lean_box(0);
if (lean_obj_tag(v_p_1629_) == 1)
{
lean_object* v_k_1641_; lean_object* v_p_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; 
v_k_1641_ = lean_ctor_get(v_p_1629_, 0);
v_p_1642_ = lean_ctor_get(v_p_1629_, 2);
lean_inc(v_p_1642_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1642_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
if (v___y_1644_ == 0)
{
if (lean_obj_tag(v___y_1643_) == 1)
{
lean_object* v_val_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1665_; 
v_val_1645_ = lean_ctor_get(v___y_1643_, 0);
v_isSharedCheck_1665_ = !lean_is_exclusive(v___y_1643_);
if (v_isSharedCheck_1665_ == 0)
{
v___x_1647_ = v___y_1643_;
v_isShared_1648_ = v_isSharedCheck_1665_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_val_1645_);
lean_dec(v___y_1643_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1665_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1649_ = l_Rat_neg(v_val_1645_);
lean_inc(v_k_1641_);
v___x_1650_ = l_Rat_ofInt(v_k_1641_);
v___x_1651_ = l_Rat_div(v___x_1649_, v___x_1650_);
lean_dec_ref(v___x_1649_);
if (lean_obj_tag(v_snd_1624_) == 1)
{
lean_object* v_val_1657_; lean_object* v_fst_1658_; lean_object* v_snd_1659_; uint8_t v___x_1660_; 
v_val_1657_ = lean_ctor_get(v_snd_1624_, 0);
v_fst_1658_ = lean_ctor_get(v_val_1657_, 0);
v_snd_1659_ = lean_ctor_get(v_val_1657_, 1);
lean_inc(v_fst_1658_);
lean_inc_ref(v___x_1651_);
v___x_1660_ = l_Rat_blt(v___x_1651_, v_fst_1658_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; 
v___x_1661_ = l_instDecidableEqRat_decEq(v___x_1651_, v_fst_1658_);
if (v___x_1661_ == 0)
{
lean_dec_ref(v___x_1651_);
lean_del_object(v___x_1647_);
v_a_1633_ = v_snd_1624_;
goto v___jp_1632_;
}
else
{
if (v_strict_1630_ == 0)
{
lean_dec_ref(v___x_1651_);
lean_del_object(v___x_1647_);
v_a_1633_ = v_snd_1624_;
goto v___jp_1632_;
}
else
{
uint8_t v_strict_1662_; 
v_strict_1662_ = lean_ctor_get_uint8(v_snd_1659_, sizeof(void*)*2);
if (v_strict_1662_ == 0)
{
lean_dec_ref_known(v_snd_1624_, 1);
goto v___jp_1652_;
}
else
{
lean_dec_ref(v___x_1651_);
lean_del_object(v___x_1647_);
v_a_1633_ = v_snd_1624_;
goto v___jp_1632_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_1624_, 1);
goto v___jp_1652_;
}
}
else
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
lean_del_object(v___x_1647_);
lean_dec(v_snd_1624_);
lean_inc(v_a_1628_);
v___x_1663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1651_);
lean_ctor_set(v___x_1663_, 1, v_a_1628_);
v___x_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
v_a_1633_ = v___x_1664_;
goto v___jp_1632_;
}
v___jp_1652_:
{
lean_object* v___x_1653_; lean_object* v___x_1655_; 
lean_inc(v_a_1628_);
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1651_);
lean_ctor_set(v___x_1653_, 1, v_a_1628_);
if (v_isShared_1648_ == 0)
{
lean_ctor_set(v___x_1647_, 0, v___x_1653_);
v___x_1655_ = v___x_1647_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
v_a_1633_ = v___x_1655_;
goto v___jp_1632_;
}
}
}
}
else
{
lean_object* v___y_1666_; uint8_t v___y_1667_; 
lean_dec(v___y_1643_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1628_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
if (v___y_1667_ == 0)
{
lean_dec(v___y_1666_);
v_a_1633_ = v_snd_1624_;
goto v___jp_1632_;
}
else
{
uint8_t v_tag_1668_; 
lean_del_object(v___x_1626_);
lean_dec(v_snd_1624_);
v_tag_1668_ = 1;
struct lean_results_1 _res = {v___y_1666_, v_tag_1668_};
return _res;
}
}
}
else
{
uint8_t v_tag_1669_; 
lean_del_object(v___x_1626_);
lean_dec(v_snd_1624_);
v_tag_1669_ = 1;
struct lean_results_1 _res = {v___y_1643_, v_tag_1669_};
return _res;
}
}
else
{
lean_object* v___y_1670_; uint8_t v___y_1671_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1628_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_);
v___y_1670_ = _res.v0;
v___y_1671_ = _res.v1;
}
if (v___y_1671_ == 0)
{
lean_dec(v___y_1670_);
v_a_1633_ = v_snd_1624_;
goto v___jp_1632_;
}
else
{
uint8_t v_tag_1672_; 
lean_del_object(v___x_1626_);
lean_dec(v_snd_1624_);
v_tag_1672_ = 1;
struct lean_results_1 _res = {v___y_1670_, v_tag_1672_};
return _res;
}
}
v___jp_1632_:
{
lean_object* v___x_1635_; 
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 1, v_a_1633_);
lean_ctor_set(v___x_1626_, 0, v___x_1631_);
v___x_1635_ = v___x_1626_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_a_1633_);
v___x_1635_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
size_t v___x_1636_; size_t v___x_1637_; 
v___x_1636_ = ((size_t)1ULL);
v___x_1637_ = lean_usize_add(v_i_1608_, v___x_1636_);
v_i_1608_ = v___x_1637_;
v_b_1609_ = v___x_1635_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_as_1675_, lean_object* v_sz_1676_, lean_object* v_i_1677_, lean_object* v_b_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_){
_start:
{
size_t v_sz_boxed_1691_; size_t v_i_boxed_1692_; lean_object* v_res_1693_; 
v_sz_boxed_1691_ = lean_unbox_usize(v_sz_1676_);
lean_dec(v_sz_1676_);
v_i_boxed_1692_ = lean_unbox_usize(v_i_1677_);
lean_dec(v_i_1677_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2_spec__3(v_as_1675_, v_sz_boxed_1691_, v_i_boxed_1692_, v_b_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_);
v_res_1693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1693_, 0, _res.v0);
}
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
lean_dec(v___y_1687_);
lean_dec_ref(v___y_1686_);
lean_dec(v___y_1685_);
lean_dec_ref(v___y_1684_);
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v_as_1675_);
return v_res_1693_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2(lean_object* v_as_1694_, size_t v_sz_1695_, size_t v_i_1696_, lean_object* v_b_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_){
_start:
{
uint8_t v___x_1710_; 
v___x_1710_ = lean_usize_dec_lt(v_i_1696_, v_sz_1695_);
if (v___x_1710_ == 0)
{
uint8_t v_tag_1711_; 
v_tag_1711_ = 0;
struct lean_results_1 _res = {v_b_1697_, v_tag_1711_};
return _res;
}
else
{
lean_object* v_snd_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1761_; 
v_snd_1712_ = lean_ctor_get(v_b_1697_, 1);
v_isSharedCheck_1761_ = !lean_is_exclusive(v_b_1697_);
if (v_isSharedCheck_1761_ == 0)
{
lean_object* v_unused_1762_; 
v_unused_1762_ = lean_ctor_get(v_b_1697_, 0);
lean_dec(v_unused_1762_);
v___x_1714_ = v_b_1697_;
v_isShared_1715_ = v_isSharedCheck_1761_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_snd_1712_);
lean_dec(v_b_1697_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1761_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v_a_1716_; lean_object* v_p_1717_; uint8_t v_strict_1718_; lean_object* v___x_1719_; lean_object* v_a_1721_; 
v_a_1716_ = lean_array_uget_borrowed(v_as_1694_, v_i_1696_);
v_p_1717_ = lean_ctor_get(v_a_1716_, 0);
v_strict_1718_ = lean_ctor_get_uint8(v_a_1716_, sizeof(void*)*2);
v___x_1719_ = lean_box(0);
if (lean_obj_tag(v_p_1717_) == 1)
{
lean_object* v_k_1729_; lean_object* v_p_1730_; lean_object* v___y_1731_; uint8_t v___y_1732_; 
v_k_1729_ = lean_ctor_get(v_p_1717_, 0);
v_p_1730_ = lean_ctor_get(v_p_1717_, 2);
lean_inc(v_p_1730_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1730_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v___y_1731_ = _res.v0;
v___y_1732_ = _res.v1;
}
if (v___y_1732_ == 0)
{
if (lean_obj_tag(v___y_1731_) == 1)
{
lean_object* v_val_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1753_; 
v_val_1733_ = lean_ctor_get(v___y_1731_, 0);
v_isSharedCheck_1753_ = !lean_is_exclusive(v___y_1731_);
if (v_isSharedCheck_1753_ == 0)
{
v___x_1735_ = v___y_1731_;
v_isShared_1736_ = v_isSharedCheck_1753_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_val_1733_);
lean_dec(v___y_1731_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1753_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1737_ = l_Rat_neg(v_val_1733_);
lean_inc(v_k_1729_);
v___x_1738_ = l_Rat_ofInt(v_k_1729_);
v___x_1739_ = l_Rat_div(v___x_1737_, v___x_1738_);
lean_dec_ref(v___x_1737_);
if (lean_obj_tag(v_snd_1712_) == 1)
{
lean_object* v_val_1745_; lean_object* v_fst_1746_; lean_object* v_snd_1747_; uint8_t v___x_1748_; 
v_val_1745_ = lean_ctor_get(v_snd_1712_, 0);
v_fst_1746_ = lean_ctor_get(v_val_1745_, 0);
v_snd_1747_ = lean_ctor_get(v_val_1745_, 1);
lean_inc(v_fst_1746_);
lean_inc_ref(v___x_1739_);
v___x_1748_ = l_Rat_blt(v___x_1739_, v_fst_1746_);
if (v___x_1748_ == 0)
{
uint8_t v___x_1749_; 
v___x_1749_ = l_instDecidableEqRat_decEq(v___x_1739_, v_fst_1746_);
if (v___x_1749_ == 0)
{
lean_dec_ref(v___x_1739_);
lean_del_object(v___x_1735_);
v_a_1721_ = v_snd_1712_;
goto v___jp_1720_;
}
else
{
if (v_strict_1718_ == 0)
{
lean_dec_ref(v___x_1739_);
lean_del_object(v___x_1735_);
v_a_1721_ = v_snd_1712_;
goto v___jp_1720_;
}
else
{
uint8_t v_strict_1750_; 
v_strict_1750_ = lean_ctor_get_uint8(v_snd_1747_, sizeof(void*)*2);
if (v_strict_1750_ == 0)
{
lean_dec_ref_known(v_snd_1712_, 1);
goto v___jp_1740_;
}
else
{
lean_dec_ref(v___x_1739_);
lean_del_object(v___x_1735_);
v_a_1721_ = v_snd_1712_;
goto v___jp_1720_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_1712_, 1);
goto v___jp_1740_;
}
}
else
{
lean_object* v___x_1751_; lean_object* v___x_1752_; 
lean_del_object(v___x_1735_);
lean_dec(v_snd_1712_);
lean_inc(v_a_1716_);
v___x_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1739_);
lean_ctor_set(v___x_1751_, 1, v_a_1716_);
v___x_1752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1751_);
v_a_1721_ = v___x_1752_;
goto v___jp_1720_;
}
v___jp_1740_:
{
lean_object* v___x_1741_; lean_object* v___x_1743_; 
lean_inc(v_a_1716_);
v___x_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1739_);
lean_ctor_set(v___x_1741_, 1, v_a_1716_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 0, v___x_1741_);
v___x_1743_ = v___x_1735_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1741_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
v_a_1721_ = v___x_1743_;
goto v___jp_1720_;
}
}
}
}
else
{
lean_object* v___y_1754_; uint8_t v___y_1755_; 
lean_dec(v___y_1731_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1716_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
if (v___y_1755_ == 0)
{
lean_dec(v___y_1754_);
v_a_1721_ = v_snd_1712_;
goto v___jp_1720_;
}
else
{
uint8_t v_tag_1756_; 
lean_del_object(v___x_1714_);
lean_dec(v_snd_1712_);
v_tag_1756_ = 1;
struct lean_results_1 _res = {v___y_1754_, v_tag_1756_};
return _res;
}
}
}
else
{
uint8_t v_tag_1757_; 
lean_del_object(v___x_1714_);
lean_dec(v_snd_1712_);
v_tag_1757_ = 1;
struct lean_results_1 _res = {v___y_1731_, v_tag_1757_};
return _res;
}
}
else
{
lean_object* v___y_1758_; uint8_t v___y_1759_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1716_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v___y_1758_ = _res.v0;
v___y_1759_ = _res.v1;
}
if (v___y_1759_ == 0)
{
lean_dec(v___y_1758_);
v_a_1721_ = v_snd_1712_;
goto v___jp_1720_;
}
else
{
uint8_t v_tag_1760_; 
lean_del_object(v___x_1714_);
lean_dec(v_snd_1712_);
v_tag_1760_ = 1;
struct lean_results_1 _res = {v___y_1758_, v_tag_1760_};
return _res;
}
}
v___jp_1720_:
{
lean_object* v___x_1723_; 
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 1, v_a_1721_);
lean_ctor_set(v___x_1714_, 0, v___x_1719_);
v___x_1723_ = v___x_1714_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v___x_1719_);
lean_ctor_set(v_reuseFailAlloc_1728_, 1, v_a_1721_);
v___x_1723_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
size_t v___x_1724_; size_t v___x_1725_; 
v___x_1724_ = ((size_t)1ULL);
v___x_1725_ = lean_usize_add(v_i_1696_, v___x_1724_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2_spec__3(v_as_1694_, v_sz_1695_, v___x_1725_, v___x_1723_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_as_1763_, lean_object* v_sz_1764_, lean_object* v_i_1765_, lean_object* v_b_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
size_t v_sz_boxed_1779_; size_t v_i_boxed_1780_; lean_object* v_res_1781_; 
v_sz_boxed_1779_ = lean_unbox_usize(v_sz_1764_);
lean_dec(v_sz_1764_);
v_i_boxed_1780_ = lean_unbox_usize(v_i_1765_);
lean_dec(v_i_1765_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2(v_as_1763_, v_sz_boxed_1779_, v_i_boxed_1780_, v_b_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
v_res_1781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1781_, 0, _res.v0);
}
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v_as_1763_);
return v_res_1781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0(lean_object* v_init_1782_, lean_object* v_n_1783_, lean_object* v_b_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_){
_start:
{
if (lean_ptr_tag(v_n_1783_) == 0)
{
lean_object* v_cs_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; size_t v_sz_1800_; size_t v___x_1801_; lean_object* v___y_1802_; uint8_t v___y_1803_; 
v_cs_1797_ = lean_ctor_get(v_n_1783_, 0);
v___x_1798_ = lean_box(0);
v___x_1799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1798_);
lean_ctor_set(v___x_1799_, 1, v_b_1784_);
v_sz_1800_ = lean_array_size(v_cs_1797_);
v___x_1801_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__1(v_init_1782_, v_cs_1797_, v_sz_1800_, v___x_1801_, v___x_1799_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
v___y_1802_ = _res.v0;
v___y_1803_ = _res.v1;
}
if (v___y_1803_ == 0)
{
lean_object* v_fst_1804_; 
v_fst_1804_ = lean_ctor_get(v___y_1802_, 0);
if (!lean_is_scalar(v_fst_1804_))
{
lean_object* v_val_1808_; uint8_t v_tag_1809_; 
lean_inc_ref(v_fst_1804_);
lean_dec(v___y_1802_);
v_val_1808_ = lean_ctor_get(v_fst_1804_, 0);
lean_inc(v_val_1808_);
lean_dec_ref_known(v_fst_1804_, 1);
v_tag_1809_ = 0;
struct lean_results_1 _res = {v_val_1808_, v_tag_1809_};
return _res;
}
else
{
lean_object* v_snd_1805_; lean_object* v___x_1806_; uint8_t v_tag_1807_; 
v_snd_1805_ = lean_ctor_get(v___y_1802_, 1);
lean_inc(v_snd_1805_);
lean_dec(v___y_1802_);
v___x_1806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1806_, 0, v_snd_1805_);
v_tag_1807_ = 0;
struct lean_results_1 _res = {v___x_1806_, v_tag_1807_};
return _res;
}
}
else
{
uint8_t v_tag_1810_; 
v_tag_1810_ = 1;
struct lean_results_1 _res = {v___y_1802_, v_tag_1810_};
return _res;
}
}
else
{
lean_object* v_vs_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; size_t v_sz_1814_; size_t v___x_1815_; lean_object* v___y_1816_; uint8_t v___y_1817_; 
v_vs_1811_ = lean_ctor_get(v_n_1783_, 0);
v___x_1812_ = lean_box(0);
v___x_1813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1812_);
lean_ctor_set(v___x_1813_, 1, v_b_1784_);
v_sz_1814_ = lean_array_size(v_vs_1811_);
v___x_1815_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__2(v_vs_1811_, v_sz_1814_, v___x_1815_, v___x_1813_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
v___y_1816_ = _res.v0;
v___y_1817_ = _res.v1;
}
if (v___y_1817_ == 0)
{
lean_object* v_fst_1818_; 
v_fst_1818_ = lean_ctor_get(v___y_1816_, 0);
if (!lean_is_scalar(v_fst_1818_))
{
lean_object* v_val_1822_; uint8_t v_tag_1823_; 
lean_inc_ref(v_fst_1818_);
lean_dec(v___y_1816_);
v_val_1822_ = lean_ctor_get(v_fst_1818_, 0);
lean_inc(v_val_1822_);
lean_dec_ref_known(v_fst_1818_, 1);
v_tag_1823_ = 0;
struct lean_results_1 _res = {v_val_1822_, v_tag_1823_};
return _res;
}
else
{
lean_object* v_snd_1819_; lean_object* v___x_1820_; uint8_t v_tag_1821_; 
v_snd_1819_ = lean_ctor_get(v___y_1816_, 1);
lean_inc(v_snd_1819_);
lean_dec(v___y_1816_);
v___x_1820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1820_, 0, v_snd_1819_);
v_tag_1821_ = 0;
struct lean_results_1 _res = {v___x_1820_, v_tag_1821_};
return _res;
}
}
else
{
uint8_t v_tag_1824_; 
v_tag_1824_ = 1;
struct lean_results_1 _res = {v___y_1816_, v_tag_1824_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__1(lean_object* v_init_1825_, lean_object* v_as_1826_, size_t v_sz_1827_, size_t v_i_1828_, lean_object* v_b_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
uint8_t v___x_1842_; 
v___x_1842_ = lean_usize_dec_lt(v_i_1828_, v_sz_1827_);
if (v___x_1842_ == 0)
{
uint8_t v_tag_1843_; 
v_tag_1843_ = 0;
struct lean_results_1 _res = {v_b_1829_, v_tag_1843_};
return _res;
}
else
{
lean_object* v_snd_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1866_; 
v_snd_1844_ = lean_ctor_get(v_b_1829_, 1);
v_isSharedCheck_1866_ = !lean_is_exclusive(v_b_1829_);
if (v_isSharedCheck_1866_ == 0)
{
lean_object* v_unused_1867_; 
v_unused_1867_ = lean_ctor_get(v_b_1829_, 0);
lean_dec(v_unused_1867_);
v___x_1846_ = v_b_1829_;
v_isShared_1847_ = v_isSharedCheck_1866_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_snd_1844_);
lean_dec(v_b_1829_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1866_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___x_1848_; lean_object* v_a_1849_; lean_object* v___y_1850_; uint8_t v___y_1851_; 
v___x_1848_ = lean_box(0);
v_a_1849_ = lean_array_uget_borrowed(v_as_1826_, v_i_1828_);
lean_inc(v_snd_1844_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0(v_init_1825_, v_a_1849_, v_snd_1844_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 0)
{
if (lean_obj_tag(v___y_1850_) == 0)
{
lean_object* v___x_1852_; lean_object* v___x_1854_; 
v___x_1852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1852_, 0, v___y_1850_);
if (v_isShared_1847_ == 0)
{
lean_ctor_set(v___x_1846_, 0, v___x_1852_);
v___x_1854_ = v___x_1846_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v___x_1852_);
lean_ctor_set(v_reuseFailAlloc_1856_, 1, v_snd_1844_);
v___x_1854_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
uint8_t v_tag_1855_; 
v_tag_1855_ = 0;
struct lean_results_1 _res = {v___x_1854_, v_tag_1855_};
return _res;
}
}
else
{
lean_object* v_a_1857_; lean_object* v___x_1859_; 
lean_dec(v_snd_1844_);
v_a_1857_ = lean_ctor_get(v___y_1850_, 0);
lean_inc(v_a_1857_);
lean_dec_ref_known(v___y_1850_, 1);
if (v_isShared_1847_ == 0)
{
lean_ctor_set(v___x_1846_, 1, v_a_1857_);
lean_ctor_set(v___x_1846_, 0, v___x_1848_);
v___x_1859_ = v___x_1846_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v___x_1848_);
lean_ctor_set(v_reuseFailAlloc_1864_, 1, v_a_1857_);
v___x_1859_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
size_t v___x_1860_; size_t v___x_1861_; 
v___x_1860_ = ((size_t)1ULL);
v___x_1861_ = lean_usize_add(v_i_1828_, v___x_1860_);
v_i_1828_ = v___x_1861_;
v_b_1829_ = v___x_1859_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1865_; 
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
v_tag_1865_ = 1;
struct lean_results_1 _res = {v___y_1850_, v_tag_1865_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_init_1868_ = _args[0];
lean_object* v_as_1869_ = _args[1];
lean_object* v_sz_1870_ = _args[2];
lean_object* v_i_1871_ = _args[3];
lean_object* v_b_1872_ = _args[4];
lean_object* v___y_1873_ = _args[5];
lean_object* v___y_1874_ = _args[6];
lean_object* v___y_1875_ = _args[7];
lean_object* v___y_1876_ = _args[8];
lean_object* v___y_1877_ = _args[9];
lean_object* v___y_1878_ = _args[10];
lean_object* v___y_1879_ = _args[11];
lean_object* v___y_1880_ = _args[12];
lean_object* v___y_1881_ = _args[13];
lean_object* v___y_1882_ = _args[14];
lean_object* v___y_1883_ = _args[15];
lean_object* v___y_1884_ = _args[16];
_start:
{
size_t v_sz_boxed_1885_; size_t v_i_boxed_1886_; lean_object* v_res_1887_; 
v_sz_boxed_1885_ = lean_unbox_usize(v_sz_1870_);
lean_dec(v_sz_1870_);
v_i_boxed_1886_ = lean_unbox_usize(v_i_1871_);
lean_dec(v_i_1871_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0_spec__1(v_init_1868_, v_as_1869_, v_sz_boxed_1885_, v_i_boxed_1886_, v_b_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_);
v_res_1887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1887_, 0, _res.v0);
}
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec(v___y_1879_);
lean_dec_ref(v___y_1878_);
lean_dec(v___y_1877_);
lean_dec_ref(v___y_1876_);
lean_dec(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec(v___y_1873_);
lean_dec_ref(v_as_1869_);
lean_dec(v_init_1868_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0___boxed(lean_object* v_init_1888_, lean_object* v_n_1889_, lean_object* v_b_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0(v_init_1888_, v_n_1889_, v_b_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_);
v_res_1903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1903_, 0, _res.v0);
}
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
lean_dec(v___y_1897_);
lean_dec_ref(v___y_1896_);
lean_dec(v___y_1895_);
lean_dec_ref(v___y_1894_);
lean_dec(v___y_1893_);
lean_dec(v___y_1892_);
lean_dec(v___y_1891_);
lean_dec_ref(v_n_1889_);
lean_dec(v_init_1888_);
return v_res_1903_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1_spec__4(lean_object* v_as_1904_, size_t v_sz_1905_, size_t v_i_1906_, lean_object* v_b_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_){
_start:
{
uint8_t v___x_1920_; 
v___x_1920_ = lean_usize_dec_lt(v_i_1906_, v_sz_1905_);
if (v___x_1920_ == 0)
{
uint8_t v_tag_1921_; 
v_tag_1921_ = 0;
struct lean_results_1 _res = {v_b_1907_, v_tag_1921_};
return _res;
}
else
{
lean_object* v_snd_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1971_; 
v_snd_1922_ = lean_ctor_get(v_b_1907_, 1);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_b_1907_);
if (v_isSharedCheck_1971_ == 0)
{
lean_object* v_unused_1972_; 
v_unused_1972_ = lean_ctor_get(v_b_1907_, 0);
lean_dec(v_unused_1972_);
v___x_1924_ = v_b_1907_;
v_isShared_1925_ = v_isSharedCheck_1971_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_snd_1922_);
lean_dec(v_b_1907_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1971_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v_a_1926_; lean_object* v_p_1927_; uint8_t v_strict_1928_; lean_object* v___x_1929_; lean_object* v_a_1931_; 
v_a_1926_ = lean_array_uget_borrowed(v_as_1904_, v_i_1906_);
v_p_1927_ = lean_ctor_get(v_a_1926_, 0);
v_strict_1928_ = lean_ctor_get_uint8(v_a_1926_, sizeof(void*)*2);
v___x_1929_ = lean_box(0);
if (lean_obj_tag(v_p_1927_) == 1)
{
lean_object* v_k_1939_; lean_object* v_p_1940_; lean_object* v___y_1941_; uint8_t v___y_1942_; 
v_k_1939_ = lean_ctor_get(v_p_1927_, 0);
v_p_1940_ = lean_ctor_get(v_p_1927_, 2);
lean_inc(v_p_1940_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1940_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
v___y_1941_ = _res.v0;
v___y_1942_ = _res.v1;
}
if (v___y_1942_ == 0)
{
if (lean_obj_tag(v___y_1941_) == 1)
{
lean_object* v_val_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1963_; 
v_val_1943_ = lean_ctor_get(v___y_1941_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___y_1941_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1945_ = v___y_1941_;
v_isShared_1946_ = v_isSharedCheck_1963_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_val_1943_);
lean_dec(v___y_1941_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1963_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1947_ = l_Rat_neg(v_val_1943_);
lean_inc(v_k_1939_);
v___x_1948_ = l_Rat_ofInt(v_k_1939_);
v___x_1949_ = l_Rat_div(v___x_1947_, v___x_1948_);
lean_dec_ref(v___x_1947_);
if (lean_obj_tag(v_snd_1922_) == 1)
{
lean_object* v_val_1955_; lean_object* v_fst_1956_; lean_object* v_snd_1957_; uint8_t v___x_1958_; 
v_val_1955_ = lean_ctor_get(v_snd_1922_, 0);
v_fst_1956_ = lean_ctor_get(v_val_1955_, 0);
v_snd_1957_ = lean_ctor_get(v_val_1955_, 1);
lean_inc(v_fst_1956_);
lean_inc_ref(v___x_1949_);
v___x_1958_ = l_Rat_blt(v___x_1949_, v_fst_1956_);
if (v___x_1958_ == 0)
{
uint8_t v___x_1959_; 
v___x_1959_ = l_instDecidableEqRat_decEq(v___x_1949_, v_fst_1956_);
if (v___x_1959_ == 0)
{
lean_dec_ref(v___x_1949_);
lean_del_object(v___x_1945_);
v_a_1931_ = v_snd_1922_;
goto v___jp_1930_;
}
else
{
if (v_strict_1928_ == 0)
{
lean_dec_ref(v___x_1949_);
lean_del_object(v___x_1945_);
v_a_1931_ = v_snd_1922_;
goto v___jp_1930_;
}
else
{
uint8_t v_strict_1960_; 
v_strict_1960_ = lean_ctor_get_uint8(v_snd_1957_, sizeof(void*)*2);
if (v_strict_1960_ == 0)
{
lean_dec_ref_known(v_snd_1922_, 1);
goto v___jp_1950_;
}
else
{
lean_dec_ref(v___x_1949_);
lean_del_object(v___x_1945_);
v_a_1931_ = v_snd_1922_;
goto v___jp_1930_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_1922_, 1);
goto v___jp_1950_;
}
}
else
{
lean_object* v___x_1961_; lean_object* v___x_1962_; 
lean_del_object(v___x_1945_);
lean_dec(v_snd_1922_);
lean_inc(v_a_1926_);
v___x_1961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1949_);
lean_ctor_set(v___x_1961_, 1, v_a_1926_);
v___x_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1961_);
v_a_1931_ = v___x_1962_;
goto v___jp_1930_;
}
v___jp_1950_:
{
lean_object* v___x_1951_; lean_object* v___x_1953_; 
lean_inc(v_a_1926_);
v___x_1951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1949_);
lean_ctor_set(v___x_1951_, 1, v_a_1926_);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 0, v___x_1951_);
v___x_1953_ = v___x_1945_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
v_a_1931_ = v___x_1953_;
goto v___jp_1930_;
}
}
}
}
else
{
lean_object* v___y_1964_; uint8_t v___y_1965_; 
lean_dec(v___y_1941_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1926_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
v___y_1964_ = _res.v0;
v___y_1965_ = _res.v1;
}
if (v___y_1965_ == 0)
{
lean_dec(v___y_1964_);
v_a_1931_ = v_snd_1922_;
goto v___jp_1930_;
}
else
{
uint8_t v_tag_1966_; 
lean_del_object(v___x_1924_);
lean_dec(v_snd_1922_);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v___y_1964_, v_tag_1966_};
return _res;
}
}
}
else
{
uint8_t v_tag_1967_; 
lean_del_object(v___x_1924_);
lean_dec(v_snd_1922_);
v_tag_1967_ = 1;
struct lean_results_1 _res = {v___y_1941_, v_tag_1967_};
return _res;
}
}
else
{
lean_object* v___y_1968_; uint8_t v___y_1969_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_1926_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
v___y_1968_ = _res.v0;
v___y_1969_ = _res.v1;
}
if (v___y_1969_ == 0)
{
lean_dec(v___y_1968_);
v_a_1931_ = v_snd_1922_;
goto v___jp_1930_;
}
else
{
uint8_t v_tag_1970_; 
lean_del_object(v___x_1924_);
lean_dec(v_snd_1922_);
v_tag_1970_ = 1;
struct lean_results_1 _res = {v___y_1968_, v_tag_1970_};
return _res;
}
}
v___jp_1930_:
{
lean_object* v___x_1933_; 
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 1, v_a_1931_);
lean_ctor_set(v___x_1924_, 0, v___x_1929_);
v___x_1933_ = v___x_1924_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1938_, 1, v_a_1931_);
v___x_1933_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
size_t v___x_1934_; size_t v___x_1935_; 
v___x_1934_ = ((size_t)1ULL);
v___x_1935_ = lean_usize_add(v_i_1906_, v___x_1934_);
v_i_1906_ = v___x_1935_;
v_b_1907_ = v___x_1933_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1_spec__4___boxed(lean_object* v_as_1973_, lean_object* v_sz_1974_, lean_object* v_i_1975_, lean_object* v_b_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
size_t v_sz_boxed_1989_; size_t v_i_boxed_1990_; lean_object* v_res_1991_; 
v_sz_boxed_1989_ = lean_unbox_usize(v_sz_1974_);
lean_dec(v_sz_1974_);
v_i_boxed_1990_ = lean_unbox_usize(v_i_1975_);
lean_dec(v_i_1975_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1_spec__4(v_as_1973_, v_sz_boxed_1989_, v_i_boxed_1990_, v_b_1976_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
v_res_1991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1991_, 0, _res.v0);
}
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
lean_dec(v___y_1981_);
lean_dec_ref(v___y_1980_);
lean_dec(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec(v___y_1977_);
lean_dec_ref(v_as_1973_);
return v_res_1991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1(lean_object* v_as_1992_, size_t v_sz_1993_, size_t v_i_1994_, lean_object* v_b_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
uint8_t v___x_2008_; 
v___x_2008_ = lean_usize_dec_lt(v_i_1994_, v_sz_1993_);
if (v___x_2008_ == 0)
{
uint8_t v_tag_2009_; 
v_tag_2009_ = 0;
struct lean_results_1 _res = {v_b_1995_, v_tag_2009_};
return _res;
}
else
{
lean_object* v_snd_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2059_; 
v_snd_2010_ = lean_ctor_get(v_b_1995_, 1);
v_isSharedCheck_2059_ = !lean_is_exclusive(v_b_1995_);
if (v_isSharedCheck_2059_ == 0)
{
lean_object* v_unused_2060_; 
v_unused_2060_ = lean_ctor_get(v_b_1995_, 0);
lean_dec(v_unused_2060_);
v___x_2012_ = v_b_1995_;
v_isShared_2013_ = v_isSharedCheck_2059_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_snd_2010_);
lean_dec(v_b_1995_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2059_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v_a_2014_; lean_object* v_p_2015_; uint8_t v_strict_2016_; lean_object* v___x_2017_; lean_object* v_a_2019_; 
v_a_2014_ = lean_array_uget_borrowed(v_as_1992_, v_i_1994_);
v_p_2015_ = lean_ctor_get(v_a_2014_, 0);
v_strict_2016_ = lean_ctor_get_uint8(v_a_2014_, sizeof(void*)*2);
v___x_2017_ = lean_box(0);
if (lean_obj_tag(v_p_2015_) == 1)
{
lean_object* v_k_2027_; lean_object* v_p_2028_; lean_object* v___y_2029_; uint8_t v___y_2030_; 
v_k_2027_ = lean_ctor_get(v_p_2015_, 0);
v_p_2028_ = lean_ctor_get(v_p_2015_, 2);
lean_inc(v_p_2028_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_2028_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
if (lean_obj_tag(v___y_2029_) == 1)
{
lean_object* v_val_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2051_; 
v_val_2031_ = lean_ctor_get(v___y_2029_, 0);
v_isSharedCheck_2051_ = !lean_is_exclusive(v___y_2029_);
if (v_isSharedCheck_2051_ == 0)
{
v___x_2033_ = v___y_2029_;
v_isShared_2034_ = v_isSharedCheck_2051_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_val_2031_);
lean_dec(v___y_2029_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2051_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2035_ = l_Rat_neg(v_val_2031_);
lean_inc(v_k_2027_);
v___x_2036_ = l_Rat_ofInt(v_k_2027_);
v___x_2037_ = l_Rat_div(v___x_2035_, v___x_2036_);
lean_dec_ref(v___x_2035_);
if (lean_obj_tag(v_snd_2010_) == 1)
{
lean_object* v_val_2043_; lean_object* v_fst_2044_; lean_object* v_snd_2045_; uint8_t v___x_2046_; 
v_val_2043_ = lean_ctor_get(v_snd_2010_, 0);
v_fst_2044_ = lean_ctor_get(v_val_2043_, 0);
v_snd_2045_ = lean_ctor_get(v_val_2043_, 1);
lean_inc(v_fst_2044_);
lean_inc_ref(v___x_2037_);
v___x_2046_ = l_Rat_blt(v___x_2037_, v_fst_2044_);
if (v___x_2046_ == 0)
{
uint8_t v___x_2047_; 
v___x_2047_ = l_instDecidableEqRat_decEq(v___x_2037_, v_fst_2044_);
if (v___x_2047_ == 0)
{
lean_dec_ref(v___x_2037_);
lean_del_object(v___x_2033_);
v_a_2019_ = v_snd_2010_;
goto v___jp_2018_;
}
else
{
if (v_strict_2016_ == 0)
{
lean_dec_ref(v___x_2037_);
lean_del_object(v___x_2033_);
v_a_2019_ = v_snd_2010_;
goto v___jp_2018_;
}
else
{
uint8_t v_strict_2048_; 
v_strict_2048_ = lean_ctor_get_uint8(v_snd_2045_, sizeof(void*)*2);
if (v_strict_2048_ == 0)
{
lean_dec_ref_known(v_snd_2010_, 1);
goto v___jp_2038_;
}
else
{
lean_dec_ref(v___x_2037_);
lean_del_object(v___x_2033_);
v_a_2019_ = v_snd_2010_;
goto v___jp_2018_;
}
}
}
}
else
{
lean_dec_ref_known(v_snd_2010_, 1);
goto v___jp_2038_;
}
}
else
{
lean_object* v___x_2049_; lean_object* v___x_2050_; 
lean_del_object(v___x_2033_);
lean_dec(v_snd_2010_);
lean_inc(v_a_2014_);
v___x_2049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2049_, 0, v___x_2037_);
lean_ctor_set(v___x_2049_, 1, v_a_2014_);
v___x_2050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2050_, 0, v___x_2049_);
v_a_2019_ = v___x_2050_;
goto v___jp_2018_;
}
v___jp_2038_:
{
lean_object* v___x_2039_; lean_object* v___x_2041_; 
lean_inc(v_a_2014_);
v___x_2039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___x_2037_);
lean_ctor_set(v___x_2039_, 1, v_a_2014_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 0, v___x_2039_);
v___x_2041_ = v___x_2033_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v___x_2039_);
v___x_2041_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
v_a_2019_ = v___x_2041_;
goto v___jp_2018_;
}
}
}
}
else
{
lean_object* v___y_2052_; uint8_t v___y_2053_; 
lean_dec(v___y_2029_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_2014_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
lean_dec(v___y_2052_);
v_a_2019_ = v_snd_2010_;
goto v___jp_2018_;
}
else
{
uint8_t v_tag_2054_; 
lean_del_object(v___x_2012_);
lean_dec(v_snd_2010_);
v_tag_2054_ = 1;
struct lean_results_1 _res = {v___y_2052_, v_tag_2054_};
return _res;
}
}
}
else
{
uint8_t v_tag_2055_; 
lean_del_object(v___x_2012_);
lean_dec(v_snd_2010_);
v_tag_2055_ = 1;
struct lean_results_1 _res = {v___y_2029_, v_tag_2055_};
return _res;
}
}
else
{
lean_object* v___y_2056_; uint8_t v___y_2057_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_a_2014_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
v___y_2056_ = _res.v0;
v___y_2057_ = _res.v1;
}
if (v___y_2057_ == 0)
{
lean_dec(v___y_2056_);
v_a_2019_ = v_snd_2010_;
goto v___jp_2018_;
}
else
{
uint8_t v_tag_2058_; 
lean_del_object(v___x_2012_);
lean_dec(v_snd_2010_);
v_tag_2058_ = 1;
struct lean_results_1 _res = {v___y_2056_, v_tag_2058_};
return _res;
}
}
v___jp_2018_:
{
lean_object* v___x_2021_; 
if (v_isShared_2013_ == 0)
{
lean_ctor_set(v___x_2012_, 1, v_a_2019_);
lean_ctor_set(v___x_2012_, 0, v___x_2017_);
v___x_2021_ = v___x_2012_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v___x_2017_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v_a_2019_);
v___x_2021_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
size_t v___x_2022_; size_t v___x_2023_; 
v___x_2022_ = ((size_t)1ULL);
v___x_2023_ = lean_usize_add(v_i_1994_, v___x_2022_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1_spec__4(v_as_1992_, v_sz_1993_, v___x_2023_, v___x_2021_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1___boxed(lean_object* v_as_2061_, lean_object* v_sz_2062_, lean_object* v_i_2063_, lean_object* v_b_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_){
_start:
{
size_t v_sz_boxed_2077_; size_t v_i_boxed_2078_; lean_object* v_res_2079_; 
v_sz_boxed_2077_ = lean_unbox_usize(v_sz_2062_);
lean_dec(v_sz_2062_);
v_i_boxed_2078_ = lean_unbox_usize(v_i_2063_);
lean_dec(v_i_2063_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1(v_as_2061_, v_sz_boxed_2077_, v_i_boxed_2078_, v_b_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v_res_2079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2079_, 0, _res.v0);
}
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec(v___y_2065_);
lean_dec_ref(v_as_2061_);
return v_res_2079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0(lean_object* v_t_2080_, lean_object* v_init_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v_root_2094_; lean_object* v_tail_2095_; lean_object* v___y_2096_; uint8_t v___y_2097_; 
v_root_2094_ = lean_ctor_get(v_t_2080_, 0);
v_tail_2095_ = lean_ctor_get(v_t_2080_, 1);
lean_inc(v_init_2081_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__0(v_init_2081_, v_root_2094_, v_init_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v___y_2096_ = _res.v0;
v___y_2097_ = _res.v1;
}
lean_dec(v_init_2081_);
if (v___y_2097_ == 0)
{
if (lean_obj_tag(v___y_2096_) == 0)
{
lean_object* v_a_2098_; uint8_t v_tag_2099_; 
v_a_2098_ = lean_ctor_get(v___y_2096_, 0);
lean_inc(v_a_2098_);
lean_dec_ref_known(v___y_2096_, 1);
v_tag_2099_ = 0;
struct lean_results_1 _res = {v_a_2098_, v_tag_2099_};
return _res;
}
else
{
lean_object* v_a_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; size_t v_sz_2103_; size_t v___x_2104_; lean_object* v___y_2105_; uint8_t v___y_2106_; 
v_a_2100_ = lean_ctor_get(v___y_2096_, 0);
lean_inc(v_a_2100_);
lean_dec_ref_known(v___y_2096_, 1);
v___x_2101_ = lean_box(0);
v___x_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
lean_ctor_set(v___x_2102_, 1, v_a_2100_);
v_sz_2103_ = lean_array_size(v_tail_2095_);
v___x_2104_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0_spec__1(v_tail_2095_, v_sz_2103_, v___x_2104_, v___x_2102_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v___y_2105_ = _res.v0;
v___y_2106_ = _res.v1;
}
if (v___y_2106_ == 0)
{
lean_object* v_fst_2107_; 
v_fst_2107_ = lean_ctor_get(v___y_2105_, 0);
if (!lean_is_scalar(v_fst_2107_))
{
lean_object* v_val_2110_; uint8_t v_tag_2111_; 
lean_inc_ref(v_fst_2107_);
lean_dec(v___y_2105_);
v_val_2110_ = lean_ctor_get(v_fst_2107_, 0);
lean_inc(v_val_2110_);
lean_dec_ref_known(v_fst_2107_, 1);
v_tag_2111_ = 0;
struct lean_results_1 _res = {v_val_2110_, v_tag_2111_};
return _res;
}
else
{
lean_object* v_snd_2108_; uint8_t v_tag_2109_; 
v_snd_2108_ = lean_ctor_get(v___y_2105_, 1);
lean_inc(v_snd_2108_);
lean_dec(v___y_2105_);
v_tag_2109_ = 0;
struct lean_results_1 _res = {v_snd_2108_, v_tag_2109_};
return _res;
}
}
else
{
uint8_t v_tag_2112_; 
v_tag_2112_ = 1;
struct lean_results_1 _res = {v___y_2105_, v_tag_2112_};
return _res;
}
}
}
else
{
uint8_t v_tag_2113_; 
v_tag_2113_ = 1;
struct lean_results_1 _res = {v___y_2096_, v_tag_2113_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0___boxed(lean_object* v_t_2114_, lean_object* v_init_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_){
_start:
{
lean_object* v_res_2128_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0(v_t_2114_, v_init_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_);
v_res_2128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2128_, 0, _res.v0);
}
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2125_);
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec(v___y_2122_);
lean_dec_ref(v___y_2121_);
lean_dec(v___y_2120_);
lean_dec_ref(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec(v___y_2116_);
lean_dec_ref(v_t_2114_);
return v_res_2128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f(lean_object* v_x_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_){
_start:
{
lean_object* v___x_2142_; lean_object* v___y_2143_; uint8_t v___y_2144_; 
v___x_2142_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0, &l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_);
v___y_2143_ = _res.v0;
v___y_2144_ = _res.v1;
}
if (v___y_2144_ == 0)
{
lean_object* v_uppers_2145_; lean_object* v_size_2146_; lean_object* v___x_2147_; uint8_t v___x_2148_; 
v_uppers_2145_ = lean_ctor_get(v___y_2143_, 33);
lean_inc_ref(v_uppers_2145_);
lean_dec(v___y_2143_);
v_size_2146_ = lean_ctor_get(v_uppers_2145_, 2);
v___x_2147_ = lean_box(0);
v___x_2148_ = lean_nat_dec_lt(v_x_2129_, v_size_2146_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2149_; lean_object* v___y_2150_; uint8_t v___y_2151_; 
lean_dec_ref(v_uppers_2145_);
v___x_2149_ = l_outOfBounds___redArg(v___x_2142_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0(v___x_2149_, v___x_2147_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_);
v___y_2150_ = _res.v0;
v___y_2151_ = _res.v1;
}
lean_dec(v___x_2149_);
struct lean_results_1 _res = {v___y_2150_, v___y_2151_};
return _res;
}
else
{
lean_object* v___x_2152_; lean_object* v___y_2153_; uint8_t v___y_2154_; 
v___x_2152_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2142_, v_uppers_2145_, v_x_2129_);
lean_dec_ref(v_uppers_2145_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f_spec__0(v___x_2152_, v___x_2147_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_);
v___y_2153_ = _res.v0;
v___y_2154_ = _res.v1;
}
lean_dec(v___x_2152_);
struct lean_results_1 _res = {v___y_2153_, v___y_2154_};
return _res;
}
}
else
{
uint8_t v_tag_2155_; 
v_tag_2155_ = 1;
struct lean_results_1 _res = {v___y_2143_, v_tag_2155_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f___boxed(lean_object* v_x_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_){
_start:
{
lean_object* v_res_2169_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f(v_x_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_, v_a_2166_, v_a_2167_);
v_res_2169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2169_, 0, _res.v0);
}
lean_dec(v_a_2167_);
lean_dec_ref(v_a_2166_);
lean_dec(v_a_2165_);
lean_dec_ref(v_a_2164_);
lean_dec(v_a_2163_);
lean_dec_ref(v_a_2162_);
lean_dec(v_a_2161_);
lean_dec_ref(v_a_2160_);
lean_dec(v_a_2159_);
lean_dec(v_a_2158_);
lean_dec(v_a_2157_);
lean_dec(v_x_2156_);
return v_res_2169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1_spec__4(lean_object* v_as_2170_, size_t v_sz_2171_, size_t v_i_2172_, lean_object* v_b_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_){
_start:
{
uint8_t v___x_2186_; 
v___x_2186_ = lean_usize_dec_lt(v_i_2172_, v_sz_2171_);
if (v___x_2186_ == 0)
{
uint8_t v_tag_2187_; 
v_tag_2187_ = 0;
struct lean_results_1 _res = {v_b_2173_, v_tag_2187_};
return _res;
}
else
{
lean_object* v_snd_2188_; lean_object* v___x_2190_; uint8_t v_isShared_2191_; uint8_t v_isSharedCheck_2221_; 
v_snd_2188_ = lean_ctor_get(v_b_2173_, 1);
v_isSharedCheck_2221_ = !lean_is_exclusive(v_b_2173_);
if (v_isSharedCheck_2221_ == 0)
{
lean_object* v_unused_2222_; 
v_unused_2222_ = lean_ctor_get(v_b_2173_, 0);
lean_dec(v_unused_2222_);
v___x_2190_ = v_b_2173_;
v_isShared_2191_ = v_isSharedCheck_2221_;
goto v_resetjp_2189_;
}
else
{
lean_inc(v_snd_2188_);
lean_dec(v_b_2173_);
v___x_2190_ = lean_box(0);
v_isShared_2191_ = v_isSharedCheck_2221_;
goto v_resetjp_2189_;
}
v_resetjp_2189_:
{
lean_object* v_a_2192_; lean_object* v_p_2193_; lean_object* v___x_2194_; lean_object* v_a_2196_; 
v_a_2192_ = lean_array_uget_borrowed(v_as_2170_, v_i_2172_);
v_p_2193_ = lean_ctor_get(v_a_2192_, 0);
v___x_2194_ = lean_box(0);
if (lean_obj_tag(v_p_2193_) == 1)
{
lean_object* v_k_2204_; lean_object* v_p_2205_; lean_object* v___y_2206_; uint8_t v___y_2207_; 
v_k_2204_ = lean_ctor_get(v_p_2193_, 0);
v_p_2205_ = lean_ctor_get(v_p_2193_, 2);
lean_inc(v_p_2205_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_2205_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
v___y_2206_ = _res.v0;
v___y_2207_ = _res.v1;
}
if (v___y_2207_ == 0)
{
if (lean_obj_tag(v___y_2206_) == 1)
{
lean_object* v_val_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v_val_2208_ = lean_ctor_get(v___y_2206_, 0);
lean_inc(v_val_2208_);
lean_dec_ref_known(v___y_2206_, 1);
v___x_2209_ = l_Rat_neg(v_val_2208_);
lean_inc(v_k_2204_);
v___x_2210_ = l_Rat_ofInt(v_k_2204_);
v___x_2211_ = l_Rat_div(v___x_2209_, v___x_2210_);
lean_dec_ref(v___x_2209_);
lean_inc(v_a_2192_);
v___x_2212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2211_);
lean_ctor_set(v___x_2212_, 1, v_a_2192_);
v___x_2213_ = lean_array_push(v_snd_2188_, v___x_2212_);
v_a_2196_ = v___x_2213_;
goto v___jp_2195_;
}
else
{
lean_object* v___y_2214_; uint8_t v___y_2215_; 
lean_dec(v___y_2206_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2192_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
v___y_2214_ = _res.v0;
v___y_2215_ = _res.v1;
}
if (v___y_2215_ == 0)
{
lean_dec(v___y_2214_);
v_a_2196_ = v_snd_2188_;
goto v___jp_2195_;
}
else
{
uint8_t v_tag_2216_; 
lean_del_object(v___x_2190_);
lean_dec(v_snd_2188_);
v_tag_2216_ = 1;
struct lean_results_1 _res = {v___y_2214_, v_tag_2216_};
return _res;
}
}
}
else
{
uint8_t v_tag_2217_; 
lean_del_object(v___x_2190_);
lean_dec(v_snd_2188_);
v_tag_2217_ = 1;
struct lean_results_1 _res = {v___y_2206_, v_tag_2217_};
return _res;
}
}
else
{
lean_object* v___y_2218_; uint8_t v___y_2219_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2192_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
v___y_2218_ = _res.v0;
v___y_2219_ = _res.v1;
}
if (v___y_2219_ == 0)
{
lean_dec(v___y_2218_);
v_a_2196_ = v_snd_2188_;
goto v___jp_2195_;
}
else
{
uint8_t v_tag_2220_; 
lean_del_object(v___x_2190_);
lean_dec(v_snd_2188_);
v_tag_2220_ = 1;
struct lean_results_1 _res = {v___y_2218_, v_tag_2220_};
return _res;
}
}
v___jp_2195_:
{
lean_object* v___x_2198_; 
if (v_isShared_2191_ == 0)
{
lean_ctor_set(v___x_2190_, 1, v_a_2196_);
lean_ctor_set(v___x_2190_, 0, v___x_2194_);
v___x_2198_ = v___x_2190_;
goto v_reusejp_2197_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2203_, 1, v_a_2196_);
v___x_2198_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2197_;
}
v_reusejp_2197_:
{
size_t v___x_2199_; size_t v___x_2200_; 
v___x_2199_ = ((size_t)1ULL);
v___x_2200_ = lean_usize_add(v_i_2172_, v___x_2199_);
v_i_2172_ = v___x_2200_;
v_b_2173_ = v___x_2198_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1_spec__4___boxed(lean_object* v_as_2223_, lean_object* v_sz_2224_, lean_object* v_i_2225_, lean_object* v_b_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
size_t v_sz_boxed_2239_; size_t v_i_boxed_2240_; lean_object* v_res_2241_; 
v_sz_boxed_2239_ = lean_unbox_usize(v_sz_2224_);
lean_dec(v_sz_2224_);
v_i_boxed_2240_ = lean_unbox_usize(v_i_2225_);
lean_dec(v_i_2225_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1_spec__4(v_as_2223_, v_sz_boxed_2239_, v_i_boxed_2240_, v_b_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_);
v_res_2241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2241_, 0, _res.v0);
}
lean_dec(v___y_2237_);
lean_dec_ref(v___y_2236_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec_ref(v_as_2223_);
return v_res_2241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1(lean_object* v_as_2242_, size_t v_sz_2243_, size_t v_i_2244_, lean_object* v_b_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
uint8_t v___x_2258_; 
v___x_2258_ = lean_usize_dec_lt(v_i_2244_, v_sz_2243_);
if (v___x_2258_ == 0)
{
uint8_t v_tag_2259_; 
v_tag_2259_ = 0;
struct lean_results_1 _res = {v_b_2245_, v_tag_2259_};
return _res;
}
else
{
lean_object* v_snd_2260_; lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2293_; 
v_snd_2260_ = lean_ctor_get(v_b_2245_, 1);
v_isSharedCheck_2293_ = !lean_is_exclusive(v_b_2245_);
if (v_isSharedCheck_2293_ == 0)
{
lean_object* v_unused_2294_; 
v_unused_2294_ = lean_ctor_get(v_b_2245_, 0);
lean_dec(v_unused_2294_);
v___x_2262_ = v_b_2245_;
v_isShared_2263_ = v_isSharedCheck_2293_;
goto v_resetjp_2261_;
}
else
{
lean_inc(v_snd_2260_);
lean_dec(v_b_2245_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2293_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v_a_2264_; lean_object* v_p_2265_; lean_object* v___x_2266_; lean_object* v_a_2268_; 
v_a_2264_ = lean_array_uget_borrowed(v_as_2242_, v_i_2244_);
v_p_2265_ = lean_ctor_get(v_a_2264_, 0);
v___x_2266_ = lean_box(0);
if (lean_obj_tag(v_p_2265_) == 1)
{
lean_object* v_k_2276_; lean_object* v_p_2277_; lean_object* v___y_2278_; uint8_t v___y_2279_; 
v_k_2276_ = lean_ctor_get(v_p_2265_, 0);
v_p_2277_ = lean_ctor_get(v_p_2265_, 2);
lean_inc(v_p_2277_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_2277_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
v___y_2278_ = _res.v0;
v___y_2279_ = _res.v1;
}
if (v___y_2279_ == 0)
{
if (lean_obj_tag(v___y_2278_) == 1)
{
lean_object* v_val_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; 
v_val_2280_ = lean_ctor_get(v___y_2278_, 0);
lean_inc(v_val_2280_);
lean_dec_ref_known(v___y_2278_, 1);
v___x_2281_ = l_Rat_neg(v_val_2280_);
lean_inc(v_k_2276_);
v___x_2282_ = l_Rat_ofInt(v_k_2276_);
v___x_2283_ = l_Rat_div(v___x_2281_, v___x_2282_);
lean_dec_ref(v___x_2281_);
lean_inc(v_a_2264_);
v___x_2284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2283_);
lean_ctor_set(v___x_2284_, 1, v_a_2264_);
v___x_2285_ = lean_array_push(v_snd_2260_, v___x_2284_);
v_a_2268_ = v___x_2285_;
goto v___jp_2267_;
}
else
{
lean_object* v___y_2286_; uint8_t v___y_2287_; 
lean_dec(v___y_2278_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2264_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
v___y_2286_ = _res.v0;
v___y_2287_ = _res.v1;
}
if (v___y_2287_ == 0)
{
lean_dec(v___y_2286_);
v_a_2268_ = v_snd_2260_;
goto v___jp_2267_;
}
else
{
uint8_t v_tag_2288_; 
lean_del_object(v___x_2262_);
lean_dec(v_snd_2260_);
v_tag_2288_ = 1;
struct lean_results_1 _res = {v___y_2286_, v_tag_2288_};
return _res;
}
}
}
else
{
uint8_t v_tag_2289_; 
lean_del_object(v___x_2262_);
lean_dec(v_snd_2260_);
v_tag_2289_ = 1;
struct lean_results_1 _res = {v___y_2278_, v_tag_2289_};
return _res;
}
}
else
{
lean_object* v___y_2290_; uint8_t v___y_2291_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2264_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
v___y_2290_ = _res.v0;
v___y_2291_ = _res.v1;
}
if (v___y_2291_ == 0)
{
lean_dec(v___y_2290_);
v_a_2268_ = v_snd_2260_;
goto v___jp_2267_;
}
else
{
uint8_t v_tag_2292_; 
lean_del_object(v___x_2262_);
lean_dec(v_snd_2260_);
v_tag_2292_ = 1;
struct lean_results_1 _res = {v___y_2290_, v_tag_2292_};
return _res;
}
}
v___jp_2267_:
{
lean_object* v___x_2270_; 
if (v_isShared_2263_ == 0)
{
lean_ctor_set(v___x_2262_, 1, v_a_2268_);
lean_ctor_set(v___x_2262_, 0, v___x_2266_);
v___x_2270_ = v___x_2262_;
goto v_reusejp_2269_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v___x_2266_);
lean_ctor_set(v_reuseFailAlloc_2275_, 1, v_a_2268_);
v___x_2270_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2269_;
}
v_reusejp_2269_:
{
size_t v___x_2271_; size_t v___x_2272_; 
v___x_2271_ = ((size_t)1ULL);
v___x_2272_ = lean_usize_add(v_i_2244_, v___x_2271_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1_spec__4(v_as_2242_, v_sz_2243_, v___x_2272_, v___x_2270_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1___boxed(lean_object* v_as_2295_, lean_object* v_sz_2296_, lean_object* v_i_2297_, lean_object* v_b_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
size_t v_sz_boxed_2311_; size_t v_i_boxed_2312_; lean_object* v_res_2313_; 
v_sz_boxed_2311_ = lean_unbox_usize(v_sz_2296_);
lean_dec(v_sz_2296_);
v_i_boxed_2312_ = lean_unbox_usize(v_i_2297_);
lean_dec(v_i_2297_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1(v_as_2295_, v_sz_boxed_2311_, v_i_boxed_2312_, v_b_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v_res_2313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2313_, 0, _res.v0);
}
lean_dec(v___y_2309_);
lean_dec_ref(v___y_2308_);
lean_dec(v___y_2307_);
lean_dec_ref(v___y_2306_);
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
lean_dec(v___y_2301_);
lean_dec(v___y_2300_);
lean_dec(v___y_2299_);
lean_dec_ref(v_as_2295_);
return v_res_2313_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2_spec__3(lean_object* v_as_2314_, size_t v_sz_2315_, size_t v_i_2316_, lean_object* v_b_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_){
_start:
{
uint8_t v___x_2330_; 
v___x_2330_ = lean_usize_dec_lt(v_i_2316_, v_sz_2315_);
if (v___x_2330_ == 0)
{
uint8_t v_tag_2331_; 
v_tag_2331_ = 0;
struct lean_results_1 _res = {v_b_2317_, v_tag_2331_};
return _res;
}
else
{
lean_object* v_snd_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2365_; 
v_snd_2332_ = lean_ctor_get(v_b_2317_, 1);
v_isSharedCheck_2365_ = !lean_is_exclusive(v_b_2317_);
if (v_isSharedCheck_2365_ == 0)
{
lean_object* v_unused_2366_; 
v_unused_2366_ = lean_ctor_get(v_b_2317_, 0);
lean_dec(v_unused_2366_);
v___x_2334_ = v_b_2317_;
v_isShared_2335_ = v_isSharedCheck_2365_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_snd_2332_);
lean_dec(v_b_2317_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2365_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v_a_2336_; lean_object* v_p_2337_; lean_object* v___x_2338_; lean_object* v_a_2340_; 
v_a_2336_ = lean_array_uget_borrowed(v_as_2314_, v_i_2316_);
v_p_2337_ = lean_ctor_get(v_a_2336_, 0);
v___x_2338_ = lean_box(0);
if (lean_obj_tag(v_p_2337_) == 1)
{
lean_object* v_k_2348_; lean_object* v_p_2349_; lean_object* v___y_2350_; uint8_t v___y_2351_; 
v_k_2348_ = lean_ctor_get(v_p_2337_, 0);
v_p_2349_ = lean_ctor_get(v_p_2337_, 2);
lean_inc(v_p_2349_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_2349_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
v___y_2350_ = _res.v0;
v___y_2351_ = _res.v1;
}
if (v___y_2351_ == 0)
{
if (lean_obj_tag(v___y_2350_) == 1)
{
lean_object* v_val_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; 
v_val_2352_ = lean_ctor_get(v___y_2350_, 0);
lean_inc(v_val_2352_);
lean_dec_ref_known(v___y_2350_, 1);
v___x_2353_ = l_Rat_neg(v_val_2352_);
lean_inc(v_k_2348_);
v___x_2354_ = l_Rat_ofInt(v_k_2348_);
v___x_2355_ = l_Rat_div(v___x_2353_, v___x_2354_);
lean_dec_ref(v___x_2353_);
lean_inc(v_a_2336_);
v___x_2356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2356_, 0, v___x_2355_);
lean_ctor_set(v___x_2356_, 1, v_a_2336_);
v___x_2357_ = lean_array_push(v_snd_2332_, v___x_2356_);
v_a_2340_ = v___x_2357_;
goto v___jp_2339_;
}
else
{
lean_object* v___y_2358_; uint8_t v___y_2359_; 
lean_dec(v___y_2350_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2336_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
v___y_2358_ = _res.v0;
v___y_2359_ = _res.v1;
}
if (v___y_2359_ == 0)
{
lean_dec(v___y_2358_);
v_a_2340_ = v_snd_2332_;
goto v___jp_2339_;
}
else
{
uint8_t v_tag_2360_; 
lean_del_object(v___x_2334_);
lean_dec(v_snd_2332_);
v_tag_2360_ = 1;
struct lean_results_1 _res = {v___y_2358_, v_tag_2360_};
return _res;
}
}
}
else
{
uint8_t v_tag_2361_; 
lean_del_object(v___x_2334_);
lean_dec(v_snd_2332_);
v_tag_2361_ = 1;
struct lean_results_1 _res = {v___y_2350_, v_tag_2361_};
return _res;
}
}
else
{
lean_object* v___y_2362_; uint8_t v___y_2363_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2336_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_dec(v___y_2362_);
v_a_2340_ = v_snd_2332_;
goto v___jp_2339_;
}
else
{
uint8_t v_tag_2364_; 
lean_del_object(v___x_2334_);
lean_dec(v_snd_2332_);
v_tag_2364_ = 1;
struct lean_results_1 _res = {v___y_2362_, v_tag_2364_};
return _res;
}
}
v___jp_2339_:
{
lean_object* v___x_2342_; 
if (v_isShared_2335_ == 0)
{
lean_ctor_set(v___x_2334_, 1, v_a_2340_);
lean_ctor_set(v___x_2334_, 0, v___x_2338_);
v___x_2342_ = v___x_2334_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2347_, 1, v_a_2340_);
v___x_2342_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
size_t v___x_2343_; size_t v___x_2344_; 
v___x_2343_ = ((size_t)1ULL);
v___x_2344_ = lean_usize_add(v_i_2316_, v___x_2343_);
v_i_2316_ = v___x_2344_;
v_b_2317_ = v___x_2342_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_as_2367_, lean_object* v_sz_2368_, lean_object* v_i_2369_, lean_object* v_b_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_){
_start:
{
size_t v_sz_boxed_2383_; size_t v_i_boxed_2384_; lean_object* v_res_2385_; 
v_sz_boxed_2383_ = lean_unbox_usize(v_sz_2368_);
lean_dec(v_sz_2368_);
v_i_boxed_2384_ = lean_unbox_usize(v_i_2369_);
lean_dec(v_i_2369_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2_spec__3(v_as_2367_, v_sz_boxed_2383_, v_i_boxed_2384_, v_b_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_);
v_res_2385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2385_, 0, _res.v0);
}
lean_dec(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec(v___y_2379_);
lean_dec_ref(v___y_2378_);
lean_dec(v___y_2377_);
lean_dec_ref(v___y_2376_);
lean_dec(v___y_2375_);
lean_dec_ref(v___y_2374_);
lean_dec(v___y_2373_);
lean_dec(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v_as_2367_);
return v_res_2385_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2(lean_object* v_as_2386_, size_t v_sz_2387_, size_t v_i_2388_, lean_object* v_b_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_){
_start:
{
uint8_t v___x_2402_; 
v___x_2402_ = lean_usize_dec_lt(v_i_2388_, v_sz_2387_);
if (v___x_2402_ == 0)
{
uint8_t v_tag_2403_; 
v_tag_2403_ = 0;
struct lean_results_1 _res = {v_b_2389_, v_tag_2403_};
return _res;
}
else
{
lean_object* v_snd_2404_; lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2437_; 
v_snd_2404_ = lean_ctor_get(v_b_2389_, 1);
v_isSharedCheck_2437_ = !lean_is_exclusive(v_b_2389_);
if (v_isSharedCheck_2437_ == 0)
{
lean_object* v_unused_2438_; 
v_unused_2438_ = lean_ctor_get(v_b_2389_, 0);
lean_dec(v_unused_2438_);
v___x_2406_ = v_b_2389_;
v_isShared_2407_ = v_isSharedCheck_2437_;
goto v_resetjp_2405_;
}
else
{
lean_inc(v_snd_2404_);
lean_dec(v_b_2389_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2437_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
lean_object* v_a_2408_; lean_object* v_p_2409_; lean_object* v___x_2410_; lean_object* v_a_2412_; 
v_a_2408_ = lean_array_uget_borrowed(v_as_2386_, v_i_2388_);
v_p_2409_ = lean_ctor_get(v_a_2408_, 0);
v___x_2410_ = lean_box(0);
if (lean_obj_tag(v_p_2409_) == 1)
{
lean_object* v_k_2420_; lean_object* v_p_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; 
v_k_2420_ = lean_ctor_get(v_p_2409_, 0);
v_p_2421_ = lean_ctor_get(v_p_2409_, 2);
lean_inc(v_p_2421_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_2421_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_);
v___y_2422_ = _res.v0;
v___y_2423_ = _res.v1;
}
if (v___y_2423_ == 0)
{
if (lean_obj_tag(v___y_2422_) == 1)
{
lean_object* v_val_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; 
v_val_2424_ = lean_ctor_get(v___y_2422_, 0);
lean_inc(v_val_2424_);
lean_dec_ref_known(v___y_2422_, 1);
v___x_2425_ = l_Rat_neg(v_val_2424_);
lean_inc(v_k_2420_);
v___x_2426_ = l_Rat_ofInt(v_k_2420_);
v___x_2427_ = l_Rat_div(v___x_2425_, v___x_2426_);
lean_dec_ref(v___x_2425_);
lean_inc(v_a_2408_);
v___x_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2428_, 0, v___x_2427_);
lean_ctor_set(v___x_2428_, 1, v_a_2408_);
v___x_2429_ = lean_array_push(v_snd_2404_, v___x_2428_);
v_a_2412_ = v___x_2429_;
goto v___jp_2411_;
}
else
{
lean_object* v___y_2430_; uint8_t v___y_2431_; 
lean_dec(v___y_2422_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2408_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_);
v___y_2430_ = _res.v0;
v___y_2431_ = _res.v1;
}
if (v___y_2431_ == 0)
{
lean_dec(v___y_2430_);
v_a_2412_ = v_snd_2404_;
goto v___jp_2411_;
}
else
{
uint8_t v_tag_2432_; 
lean_del_object(v___x_2406_);
lean_dec(v_snd_2404_);
v_tag_2432_ = 1;
struct lean_results_1 _res = {v___y_2430_, v_tag_2432_};
return _res;
}
}
}
else
{
uint8_t v_tag_2433_; 
lean_del_object(v___x_2406_);
lean_dec(v_snd_2404_);
v_tag_2433_ = 1;
struct lean_results_1 _res = {v___y_2422_, v_tag_2433_};
return _res;
}
}
else
{
lean_object* v___y_2434_; uint8_t v___y_2435_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected___redArg(v_a_2408_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_);
v___y_2434_ = _res.v0;
v___y_2435_ = _res.v1;
}
if (v___y_2435_ == 0)
{
lean_dec(v___y_2434_);
v_a_2412_ = v_snd_2404_;
goto v___jp_2411_;
}
else
{
uint8_t v_tag_2436_; 
lean_del_object(v___x_2406_);
lean_dec(v_snd_2404_);
v_tag_2436_ = 1;
struct lean_results_1 _res = {v___y_2434_, v_tag_2436_};
return _res;
}
}
v___jp_2411_:
{
lean_object* v___x_2414_; 
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 1, v_a_2412_);
lean_ctor_set(v___x_2406_, 0, v___x_2410_);
v___x_2414_ = v___x_2406_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2419_; 
v_reuseFailAlloc_2419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2419_, 0, v___x_2410_);
lean_ctor_set(v_reuseFailAlloc_2419_, 1, v_a_2412_);
v___x_2414_ = v_reuseFailAlloc_2419_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
size_t v___x_2415_; size_t v___x_2416_; 
v___x_2415_ = ((size_t)1ULL);
v___x_2416_ = lean_usize_add(v_i_2388_, v___x_2415_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2_spec__3(v_as_2386_, v_sz_2387_, v___x_2416_, v___x_2414_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2___boxed(lean_object* v_as_2439_, lean_object* v_sz_2440_, lean_object* v_i_2441_, lean_object* v_b_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_){
_start:
{
size_t v_sz_boxed_2455_; size_t v_i_boxed_2456_; lean_object* v_res_2457_; 
v_sz_boxed_2455_ = lean_unbox_usize(v_sz_2440_);
lean_dec(v_sz_2440_);
v_i_boxed_2456_ = lean_unbox_usize(v_i_2441_);
lean_dec(v_i_2441_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2(v_as_2439_, v_sz_boxed_2455_, v_i_boxed_2456_, v_b_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
v_res_2457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2457_, 0, _res.v0);
}
lean_dec(v___y_2453_);
lean_dec_ref(v___y_2452_);
lean_dec(v___y_2451_);
lean_dec_ref(v___y_2450_);
lean_dec(v___y_2449_);
lean_dec_ref(v___y_2448_);
lean_dec(v___y_2447_);
lean_dec_ref(v___y_2446_);
lean_dec(v___y_2445_);
lean_dec(v___y_2444_);
lean_dec(v___y_2443_);
lean_dec_ref(v_as_2439_);
return v_res_2457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0(lean_object* v_init_2458_, lean_object* v_n_2459_, lean_object* v_b_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_){
_start:
{
if (lean_ptr_tag(v_n_2459_) == 0)
{
lean_object* v_cs_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; size_t v_sz_2476_; size_t v___x_2477_; lean_object* v___y_2478_; uint8_t v___y_2479_; 
v_cs_2473_ = lean_ctor_get(v_n_2459_, 0);
v___x_2474_ = lean_box(0);
v___x_2475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2474_);
lean_ctor_set(v___x_2475_, 1, v_b_2460_);
v_sz_2476_ = lean_array_size(v_cs_2473_);
v___x_2477_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__1(v_init_2458_, v_cs_2473_, v_sz_2476_, v___x_2477_, v___x_2475_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
v___y_2478_ = _res.v0;
v___y_2479_ = _res.v1;
}
if (v___y_2479_ == 0)
{
lean_object* v_fst_2480_; 
v_fst_2480_ = lean_ctor_get(v___y_2478_, 0);
if (!lean_is_scalar(v_fst_2480_))
{
lean_object* v_val_2484_; uint8_t v_tag_2485_; 
lean_inc_ref(v_fst_2480_);
lean_dec(v___y_2478_);
v_val_2484_ = lean_ctor_get(v_fst_2480_, 0);
lean_inc(v_val_2484_);
lean_dec_ref_known(v_fst_2480_, 1);
v_tag_2485_ = 0;
struct lean_results_1 _res = {v_val_2484_, v_tag_2485_};
return _res;
}
else
{
lean_object* v_snd_2481_; lean_object* v___x_2482_; uint8_t v_tag_2483_; 
v_snd_2481_ = lean_ctor_get(v___y_2478_, 1);
lean_inc(v_snd_2481_);
lean_dec(v___y_2478_);
v___x_2482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2482_, 0, v_snd_2481_);
v_tag_2483_ = 0;
struct lean_results_1 _res = {v___x_2482_, v_tag_2483_};
return _res;
}
}
else
{
uint8_t v_tag_2486_; 
v_tag_2486_ = 1;
struct lean_results_1 _res = {v___y_2478_, v_tag_2486_};
return _res;
}
}
else
{
lean_object* v_vs_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; size_t v_sz_2490_; size_t v___x_2491_; lean_object* v___y_2492_; uint8_t v___y_2493_; 
v_vs_2487_ = lean_ctor_get(v_n_2459_, 0);
v___x_2488_ = lean_box(0);
v___x_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
lean_ctor_set(v___x_2489_, 1, v_b_2460_);
v_sz_2490_ = lean_array_size(v_vs_2487_);
v___x_2491_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__2(v_vs_2487_, v_sz_2490_, v___x_2491_, v___x_2489_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
v___y_2492_ = _res.v0;
v___y_2493_ = _res.v1;
}
if (v___y_2493_ == 0)
{
lean_object* v_fst_2494_; 
v_fst_2494_ = lean_ctor_get(v___y_2492_, 0);
if (!lean_is_scalar(v_fst_2494_))
{
lean_object* v_val_2498_; uint8_t v_tag_2499_; 
lean_inc_ref(v_fst_2494_);
lean_dec(v___y_2492_);
v_val_2498_ = lean_ctor_get(v_fst_2494_, 0);
lean_inc(v_val_2498_);
lean_dec_ref_known(v_fst_2494_, 1);
v_tag_2499_ = 0;
struct lean_results_1 _res = {v_val_2498_, v_tag_2499_};
return _res;
}
else
{
lean_object* v_snd_2495_; lean_object* v___x_2496_; uint8_t v_tag_2497_; 
v_snd_2495_ = lean_ctor_get(v___y_2492_, 1);
lean_inc(v_snd_2495_);
lean_dec(v___y_2492_);
v___x_2496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2496_, 0, v_snd_2495_);
v_tag_2497_ = 0;
struct lean_results_1 _res = {v___x_2496_, v_tag_2497_};
return _res;
}
}
else
{
uint8_t v_tag_2500_; 
v_tag_2500_ = 1;
struct lean_results_1 _res = {v___y_2492_, v_tag_2500_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__1(lean_object* v_init_2501_, lean_object* v_as_2502_, size_t v_sz_2503_, size_t v_i_2504_, lean_object* v_b_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
uint8_t v___x_2518_; 
v___x_2518_ = lean_usize_dec_lt(v_i_2504_, v_sz_2503_);
if (v___x_2518_ == 0)
{
uint8_t v_tag_2519_; 
v_tag_2519_ = 0;
struct lean_results_1 _res = {v_b_2505_, v_tag_2519_};
return _res;
}
else
{
lean_object* v_snd_2520_; lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2542_; 
v_snd_2520_ = lean_ctor_get(v_b_2505_, 1);
v_isSharedCheck_2542_ = !lean_is_exclusive(v_b_2505_);
if (v_isSharedCheck_2542_ == 0)
{
lean_object* v_unused_2543_; 
v_unused_2543_ = lean_ctor_get(v_b_2505_, 0);
lean_dec(v_unused_2543_);
v___x_2522_ = v_b_2505_;
v_isShared_2523_ = v_isSharedCheck_2542_;
goto v_resetjp_2521_;
}
else
{
lean_inc(v_snd_2520_);
lean_dec(v_b_2505_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2542_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v___x_2524_; lean_object* v_a_2525_; lean_object* v___y_2526_; uint8_t v___y_2527_; 
v___x_2524_ = lean_box(0);
v_a_2525_ = lean_array_uget_borrowed(v_as_2502_, v_i_2504_);
lean_inc(v_snd_2520_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0(v_init_2501_, v_a_2525_, v_snd_2520_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_);
v___y_2526_ = _res.v0;
v___y_2527_ = _res.v1;
}
if (v___y_2527_ == 0)
{
if (lean_obj_tag(v___y_2526_) == 0)
{
lean_object* v___x_2528_; lean_object* v___x_2530_; 
v___x_2528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2528_, 0, v___y_2526_);
if (v_isShared_2523_ == 0)
{
lean_ctor_set(v___x_2522_, 0, v___x_2528_);
v___x_2530_ = v___x_2522_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___x_2528_);
lean_ctor_set(v_reuseFailAlloc_2532_, 1, v_snd_2520_);
v___x_2530_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
uint8_t v_tag_2531_; 
v_tag_2531_ = 0;
struct lean_results_1 _res = {v___x_2530_, v_tag_2531_};
return _res;
}
}
else
{
lean_object* v_a_2533_; lean_object* v___x_2535_; 
lean_dec(v_snd_2520_);
v_a_2533_ = lean_ctor_get(v___y_2526_, 0);
lean_inc(v_a_2533_);
lean_dec_ref_known(v___y_2526_, 1);
if (v_isShared_2523_ == 0)
{
lean_ctor_set(v___x_2522_, 1, v_a_2533_);
lean_ctor_set(v___x_2522_, 0, v___x_2524_);
v___x_2535_ = v___x_2522_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v___x_2524_);
lean_ctor_set(v_reuseFailAlloc_2540_, 1, v_a_2533_);
v___x_2535_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
size_t v___x_2536_; size_t v___x_2537_; 
v___x_2536_ = ((size_t)1ULL);
v___x_2537_ = lean_usize_add(v_i_2504_, v___x_2536_);
v_i_2504_ = v___x_2537_;
v_b_2505_ = v___x_2535_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2541_; 
lean_del_object(v___x_2522_);
lean_dec(v_snd_2520_);
v_tag_2541_ = 1;
struct lean_results_1 _res = {v___y_2526_, v_tag_2541_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_init_2544_ = _args[0];
lean_object* v_as_2545_ = _args[1];
lean_object* v_sz_2546_ = _args[2];
lean_object* v_i_2547_ = _args[3];
lean_object* v_b_2548_ = _args[4];
lean_object* v___y_2549_ = _args[5];
lean_object* v___y_2550_ = _args[6];
lean_object* v___y_2551_ = _args[7];
lean_object* v___y_2552_ = _args[8];
lean_object* v___y_2553_ = _args[9];
lean_object* v___y_2554_ = _args[10];
lean_object* v___y_2555_ = _args[11];
lean_object* v___y_2556_ = _args[12];
lean_object* v___y_2557_ = _args[13];
lean_object* v___y_2558_ = _args[14];
lean_object* v___y_2559_ = _args[15];
lean_object* v___y_2560_ = _args[16];
_start:
{
size_t v_sz_boxed_2561_; size_t v_i_boxed_2562_; lean_object* v_res_2563_; 
v_sz_boxed_2561_ = lean_unbox_usize(v_sz_2546_);
lean_dec(v_sz_2546_);
v_i_boxed_2562_ = lean_unbox_usize(v_i_2547_);
lean_dec(v_i_2547_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0_spec__1(v_init_2544_, v_as_2545_, v_sz_boxed_2561_, v_i_boxed_2562_, v_b_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
v_res_2563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2563_, 0, _res.v0);
}
lean_dec(v___y_2559_);
lean_dec_ref(v___y_2558_);
lean_dec(v___y_2557_);
lean_dec_ref(v___y_2556_);
lean_dec(v___y_2555_);
lean_dec_ref(v___y_2554_);
lean_dec(v___y_2553_);
lean_dec_ref(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec_ref(v_as_2545_);
lean_dec_ref(v_init_2544_);
return v_res_2563_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0___boxed(lean_object* v_init_2564_, lean_object* v_n_2565_, lean_object* v_b_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_){
_start:
{
lean_object* v_res_2579_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0(v_init_2564_, v_n_2565_, v_b_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_);
v_res_2579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2579_, 0, _res.v0);
}
lean_dec(v___y_2577_);
lean_dec_ref(v___y_2576_);
lean_dec(v___y_2575_);
lean_dec_ref(v___y_2574_);
lean_dec(v___y_2573_);
lean_dec_ref(v___y_2572_);
lean_dec(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec(v___y_2569_);
lean_dec(v___y_2568_);
lean_dec(v___y_2567_);
lean_dec_ref(v_n_2565_);
lean_dec_ref(v_init_2564_);
return v_res_2579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0(lean_object* v_t_2580_, lean_object* v_init_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_){
_start:
{
lean_object* v_root_2594_; lean_object* v_tail_2595_; lean_object* v___y_2596_; uint8_t v___y_2597_; 
v_root_2594_ = lean_ctor_get(v_t_2580_, 0);
v_tail_2595_ = lean_ctor_get(v_t_2580_, 1);
lean_inc_ref(v_init_2581_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__0(v_init_2581_, v_root_2594_, v_init_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
v___y_2596_ = _res.v0;
v___y_2597_ = _res.v1;
}
lean_dec_ref(v_init_2581_);
if (v___y_2597_ == 0)
{
if (lean_obj_tag(v___y_2596_) == 0)
{
lean_object* v_a_2598_; uint8_t v_tag_2599_; 
v_a_2598_ = lean_ctor_get(v___y_2596_, 0);
lean_inc(v_a_2598_);
lean_dec_ref_known(v___y_2596_, 1);
v_tag_2599_ = 0;
struct lean_results_1 _res = {v_a_2598_, v_tag_2599_};
return _res;
}
else
{
lean_object* v_a_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; size_t v_sz_2603_; size_t v___x_2604_; lean_object* v___y_2605_; uint8_t v___y_2606_; 
v_a_2600_ = lean_ctor_get(v___y_2596_, 0);
lean_inc(v_a_2600_);
lean_dec_ref_known(v___y_2596_, 1);
v___x_2601_ = lean_box(0);
v___x_2602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2602_, 0, v___x_2601_);
lean_ctor_set(v___x_2602_, 1, v_a_2600_);
v_sz_2603_ = lean_array_size(v_tail_2595_);
v___x_2604_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0_spec__1(v_tail_2595_, v_sz_2603_, v___x_2604_, v___x_2602_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
v___y_2605_ = _res.v0;
v___y_2606_ = _res.v1;
}
if (v___y_2606_ == 0)
{
lean_object* v_fst_2607_; 
v_fst_2607_ = lean_ctor_get(v___y_2605_, 0);
if (!lean_is_scalar(v_fst_2607_))
{
lean_object* v_val_2610_; uint8_t v_tag_2611_; 
lean_inc_ref(v_fst_2607_);
lean_dec(v___y_2605_);
v_val_2610_ = lean_ctor_get(v_fst_2607_, 0);
lean_inc(v_val_2610_);
lean_dec_ref_known(v_fst_2607_, 1);
v_tag_2611_ = 0;
struct lean_results_1 _res = {v_val_2610_, v_tag_2611_};
return _res;
}
else
{
lean_object* v_snd_2608_; uint8_t v_tag_2609_; 
v_snd_2608_ = lean_ctor_get(v___y_2605_, 1);
lean_inc(v_snd_2608_);
lean_dec(v___y_2605_);
v_tag_2609_ = 0;
struct lean_results_1 _res = {v_snd_2608_, v_tag_2609_};
return _res;
}
}
else
{
uint8_t v_tag_2612_; 
v_tag_2612_ = 1;
struct lean_results_1 _res = {v___y_2605_, v_tag_2612_};
return _res;
}
}
}
else
{
uint8_t v_tag_2613_; 
v_tag_2613_ = 1;
struct lean_results_1 _res = {v___y_2596_, v_tag_2613_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0___boxed(lean_object* v_t_2614_, lean_object* v_init_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
lean_object* v_res_2628_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0(v_t_2614_, v_init_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_);
v_res_2628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2628_, 0, _res.v0);
}
lean_dec(v___y_2626_);
lean_dec_ref(v___y_2625_);
lean_dec(v___y_2624_);
lean_dec_ref(v___y_2623_);
lean_dec(v___y_2622_);
lean_dec_ref(v___y_2621_);
lean_dec(v___y_2620_);
lean_dec_ref(v___y_2619_);
lean_dec(v___y_2618_);
lean_dec(v___y_2617_);
lean_dec(v___y_2616_);
lean_dec_ref(v_t_2614_);
return v_res_2628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getDiseqValues(lean_object* v_x_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_){
_start:
{
lean_object* v___x_2644_; lean_object* v___y_2645_; uint8_t v___y_2646_; 
v___x_2644_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0, &l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
v___y_2645_ = _res.v0;
v___y_2646_ = _res.v1;
}
if (v___y_2646_ == 0)
{
lean_object* v_diseqs_2647_; lean_object* v_size_2648_; lean_object* v___x_2649_; uint8_t v___x_2650_; 
v_diseqs_2647_ = lean_ctor_get(v___y_2645_, 34);
lean_inc_ref(v_diseqs_2647_);
lean_dec(v___y_2645_);
v_size_2648_ = lean_ctor_get(v_diseqs_2647_, 2);
v___x_2649_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getDiseqValues___closed__0));
v___x_2650_ = lean_nat_dec_lt(v_x_2631_, v_size_2648_);
if (v___x_2650_ == 0)
{
lean_object* v___x_2651_; lean_object* v___y_2652_; uint8_t v___y_2653_; 
lean_dec_ref(v_diseqs_2647_);
v___x_2651_ = l_outOfBounds___redArg(v___x_2644_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0(v___x_2651_, v___x_2649_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
v___y_2652_ = _res.v0;
v___y_2653_ = _res.v1;
}
lean_dec(v___x_2651_);
struct lean_results_1 _res = {v___y_2652_, v___y_2653_};
return _res;
}
else
{
lean_object* v___x_2654_; lean_object* v___y_2655_; uint8_t v___y_2656_; 
v___x_2654_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2644_, v_diseqs_2647_, v_x_2631_);
lean_dec_ref(v_diseqs_2647_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_getDiseqValues_spec__0(v___x_2654_, v___x_2649_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
v___y_2655_ = _res.v0;
v___y_2656_ = _res.v1;
}
lean_dec(v___x_2654_);
struct lean_results_1 _res = {v___y_2655_, v___y_2656_};
return _res;
}
}
else
{
uint8_t v_tag_2657_; 
v_tag_2657_ = 1;
struct lean_results_1 _res = {v___y_2645_, v_tag_2657_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getDiseqValues___boxed(lean_object* v_x_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_){
_start:
{
lean_object* v_res_2671_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getDiseqValues(v_x_2658_, v_a_2659_, v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_);
v_res_2671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2671_, 0, _res.v0);
}
lean_dec(v_a_2669_);
lean_dec_ref(v_a_2668_);
lean_dec(v_a_2667_);
lean_dec_ref(v_a_2666_);
lean_dec(v_a_2665_);
lean_dec_ref(v_a_2664_);
lean_dec(v_a_2663_);
lean_dec_ref(v_a_2662_);
lean_dec(v_a_2661_);
lean_dec(v_a_2660_);
lean_dec(v_a_2659_);
lean_dec(v_x_2658_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0(lean_object* v_v_2675_, lean_object* v_as_2676_, size_t v_sz_2677_, size_t v_i_2678_, lean_object* v_b_2679_){
_start:
{
uint8_t v___x_2680_; 
v___x_2680_ = lean_usize_dec_lt(v_i_2678_, v_sz_2677_);
if (v___x_2680_ == 0)
{
lean_inc_ref(v_b_2679_);
return v_b_2679_;
}
else
{
lean_object* v_a_2681_; lean_object* v_fst_2682_; lean_object* v___x_2683_; uint8_t v___x_2684_; 
v_a_2681_ = lean_array_uget_borrowed(v_as_2676_, v_i_2678_);
v_fst_2682_ = lean_ctor_get(v_a_2681_, 0);
v___x_2683_ = lean_box(0);
v___x_2684_ = l_instDecidableEqRat_decEq(v_fst_2682_, v_v_2675_);
if (v___x_2684_ == 0)
{
lean_object* v___x_2685_; size_t v___x_2686_; size_t v___x_2687_; 
v___x_2685_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0___closed__0));
v___x_2686_ = ((size_t)1ULL);
v___x_2687_ = lean_usize_add(v_i_2678_, v___x_2686_);
v_i_2678_ = v___x_2687_;
v_b_2679_ = v___x_2685_;
goto _start;
}
else
{
lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; 
lean_inc(v_a_2681_);
v___x_2689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2689_, 0, v_a_2681_);
v___x_2690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2690_, 0, v___x_2689_);
v___x_2691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2690_);
lean_ctor_set(v___x_2691_, 1, v___x_2683_);
return v___x_2691_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0___boxed(lean_object* v_v_2692_, lean_object* v_as_2693_, lean_object* v_sz_2694_, lean_object* v_i_2695_, lean_object* v_b_2696_){
_start:
{
size_t v_sz_boxed_2697_; size_t v_i_boxed_2698_; lean_object* v_res_2699_; 
v_sz_boxed_2697_ = lean_unbox_usize(v_sz_2694_);
lean_dec(v_sz_2694_);
v_i_boxed_2698_ = lean_unbox_usize(v_i_2695_);
lean_dec(v_i_2695_);
v_res_2699_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0(v_v_2692_, v_as_2693_, v_sz_boxed_2697_, v_i_boxed_2698_, v_b_2696_);
lean_dec_ref(v_b_2696_);
lean_dec_ref(v_as_2693_);
lean_dec_ref(v_v_2692_);
return v_res_2699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findDiseq_x3f(lean_object* v_v_2700_, lean_object* v_dvals_2701_){
_start:
{
lean_object* v___x_2702_; lean_object* v___x_2703_; size_t v_sz_2704_; size_t v___x_2705_; lean_object* v___x_2706_; lean_object* v_fst_2707_; 
v___x_2702_ = lean_box(0);
v___x_2703_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0___closed__0));
v_sz_2704_ = lean_array_size(v_dvals_2701_);
v___x_2705_ = ((size_t)0ULL);
v___x_2706_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Linear_findDiseq_x3f_spec__0(v_v_2700_, v_dvals_2701_, v_sz_2704_, v___x_2705_, v___x_2703_);
v_fst_2707_ = lean_ctor_get(v___x_2706_, 0);
lean_inc(v_fst_2707_);
lean_dec_ref(v___x_2706_);
if (!lean_is_scalar(v_fst_2707_))
{
lean_object* v_val_2708_; 
v_val_2708_ = lean_ctor_get(v_fst_2707_, 0);
lean_inc(v_val_2708_);
lean_dec_ref_known(v_fst_2707_, 1);
if (!lean_is_scalar(v_val_2708_))
{
lean_object* v_val_2709_; lean_object* v___x_2711_; uint8_t v_isShared_2712_; uint8_t v_isSharedCheck_2717_; 
v_val_2709_ = lean_ctor_get(v_val_2708_, 0);
v_isSharedCheck_2717_ = !lean_is_exclusive(v_val_2708_);
if (v_isSharedCheck_2717_ == 0)
{
v___x_2711_ = v_val_2708_;
v_isShared_2712_ = v_isSharedCheck_2717_;
goto v_resetjp_2710_;
}
else
{
lean_inc(v_val_2709_);
lean_dec(v_val_2708_);
v___x_2711_ = lean_box(0);
v_isShared_2712_ = v_isSharedCheck_2717_;
goto v_resetjp_2710_;
}
v_resetjp_2710_:
{
lean_object* v_snd_2713_; lean_object* v___x_2715_; 
v_snd_2713_ = lean_ctor_get(v_val_2709_, 1);
lean_inc(v_snd_2713_);
lean_dec(v_val_2709_);
if (v_isShared_2712_ == 0)
{
lean_ctor_set(v___x_2711_, 0, v_snd_2713_);
v___x_2715_ = v___x_2711_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v_snd_2713_);
v___x_2715_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
return v___x_2715_;
}
}
}
else
{
return v___x_2702_;
}
}
else
{
return v___x_2702_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findDiseq_x3f___boxed(lean_object* v_v_2718_, lean_object* v_dvals_2719_){
_start:
{
lean_object* v_res_2720_; 
v_res_2720_ = l_Lean_Meta_Grind_Arith_Linear_findDiseq_x3f(v_v_2718_, v_dvals_2719_);
lean_dec_ref(v_dvals_2719_);
lean_dec_ref(v_v_2718_);
return v_res_2720_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Linear_inDiseqValues(lean_object* v_v_2721_, lean_object* v_dvals_2722_){
_start:
{
lean_object* v___x_2723_; 
v___x_2723_ = l_Lean_Meta_Grind_Arith_Linear_findDiseq_x3f(v_v_2721_, v_dvals_2722_);
if (!lean_is_scalar(v___x_2723_))
{
uint8_t v___x_2725_; 
lean_dec_ref_known(v___x_2723_, 1);
v___x_2725_ = 1;
return v___x_2725_;
}
else
{
uint8_t v___x_2724_; 
v___x_2724_ = 0;
return v___x_2724_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inDiseqValues___boxed(lean_object* v_v_2726_, lean_object* v_dvals_2727_){
_start:
{
uint8_t v_res_2728_; lean_object* v_r_2729_; 
v_res_2728_ = l_Lean_Meta_Grind_Arith_Linear_inDiseqValues(v_v_2726_, v_dvals_2727_);
lean_dec_ref(v_dvals_2727_);
lean_dec_ref(v_v_2726_);
v_r_2729_ = lean_box(v_res_2728_);
return v_r_2729_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Linear_geAvoiding_spec__0(lean_object* v_a_2730_){
_start:
{
lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2731_ = lean_nat_to_int(v_a_2730_);
v___x_2732_ = l_Rat_ofInt(v___x_2731_);
return v___x_2732_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0(void){
_start:
{
lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2733_ = lean_unsigned_to_nat(1u);
v___x_2734_ = l_Nat_cast___at___00Lean_Meta_Grind_Arith_Linear_geAvoiding_spec__0(v___x_2733_);
return v___x_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_geAvoiding(lean_object* v_v_2735_, lean_object* v_dvals_2736_){
_start:
{
uint8_t v___x_2737_; 
v___x_2737_ = l_Lean_Meta_Grind_Arith_Linear_inDiseqValues(v_v_2735_, v_dvals_2736_);
if (v___x_2737_ == 0)
{
return v_v_2735_;
}
else
{
lean_object* v___x_2738_; lean_object* v___x_2739_; 
v___x_2738_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0, &l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0);
v___x_2739_ = l_Rat_add(v_v_2735_, v___x_2738_);
v_v_2735_ = v___x_2739_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_geAvoiding___boxed(lean_object* v_v_2741_, lean_object* v_dvals_2742_){
_start:
{
lean_object* v_res_2743_; 
v_res_2743_ = l_Lean_Meta_Grind_Arith_Linear_geAvoiding(v_v_2741_, v_dvals_2742_);
lean_dec_ref(v_dvals_2742_);
return v_res_2743_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Lean_Meta_Grind_Arith_Linear_geAvoiding_spec__0_spec__0(lean_object* v_a_2744_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = lean_nat_to_int(v_a_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_leAvoiding(lean_object* v_v_2746_, lean_object* v_dvals_2747_){
_start:
{
uint8_t v___x_2748_; 
v___x_2748_ = l_Lean_Meta_Grind_Arith_Linear_inDiseqValues(v_v_2746_, v_dvals_2747_);
if (v___x_2748_ == 0)
{
return v_v_2746_;
}
else
{
lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2749_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0, &l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0);
v___x_2750_ = l_Rat_sub(v_v_2746_, v___x_2749_);
v_v_2746_ = v___x_2750_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_leAvoiding___boxed(lean_object* v_v_2752_, lean_object* v_dvals_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l_Lean_Meta_Grind_Arith_Linear_leAvoiding(v_v_2752_, v_dvals_2753_);
lean_dec_ref(v_dvals_2753_);
return v_res_2754_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__2(void){
_start:
{
lean_object* v_cls_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; 
v_cls_2762_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1));
v___x_2763_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
v___x_2764_ = l_Lean_Name_append(v___x_2763_, v_cls_2762_);
return v___x_2764_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4(void){
_start:
{
lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2766_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__3));
v___x_2767_ = l_Lean_stringToMessageData(v___x_2766_);
return v___x_2767_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict(lean_object* v_c_u2081_2768_, lean_object* v_c_u2082_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_){
_start:
{
lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2786_; lean_object* v___y_2787_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; uint8_t v___y_2795_; lean_object* v___y_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v_toCold_2831_; lean_object* v_options_2832_; uint8_t v_hasTrace_2833_; 
v_toCold_2831_ = lean_ctor_get(v_a_2779_, 0);
v_options_2832_ = lean_ctor_get(v_toCold_2831_, 2);
v_hasTrace_2833_ = lean_ctor_get_uint8(v_options_2832_, sizeof(void*)*1);
if (v_hasTrace_2833_ == 0)
{
v___y_2801_ = v_a_2770_;
v___y_2802_ = v_a_2771_;
v___y_2803_ = v_a_2772_;
v___y_2804_ = v_a_2773_;
v___y_2805_ = v_a_2774_;
v___y_2806_ = v_a_2775_;
v___y_2807_ = v_a_2776_;
v___y_2808_ = v_a_2777_;
v___y_2809_ = v_a_2778_;
v___y_2810_ = v_a_2779_;
v___y_2811_ = v_a_2780_;
goto v___jp_2800_;
}
else
{
lean_object* v_inheritedTraceOptions_2834_; lean_object* v_cls_2835_; lean_object* v___x_2836_; uint8_t v___x_2837_; 
v_inheritedTraceOptions_2834_ = lean_ctor_get(v_toCold_2831_, 11);
v_cls_2835_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__1));
v___x_2836_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__2, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__2);
v___x_2837_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2834_, v_options_2832_, v___x_2836_);
if (v___x_2837_ == 0)
{
v___y_2801_ = v_a_2770_;
v___y_2802_ = v_a_2771_;
v___y_2803_ = v_a_2772_;
v___y_2804_ = v_a_2773_;
v___y_2805_ = v_a_2774_;
v___y_2806_ = v_a_2775_;
v___y_2807_ = v_a_2776_;
v___y_2808_ = v_a_2777_;
v___y_2809_ = v_a_2778_;
v___y_2810_ = v_a_2779_;
v___y_2811_ = v_a_2780_;
goto v___jp_2800_;
}
else
{
lean_object* v___y_2838_; uint8_t v___y_2839_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0(v_c_u2081_2768_, v_a_2770_, v_a_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
if (v___y_2839_ == 0)
{
lean_object* v___y_2840_; uint8_t v___y_2841_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0(v_c_u2082_2769_, v_a_2770_, v_a_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_);
v___y_2840_ = _res.v0;
v___y_2841_ = _res.v1;
}
if (v___y_2841_ == 0)
{
lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___y_2847_; uint8_t v___y_2848_; 
v___x_2842_ = l_Lean_MessageData_ofExpr(v___y_2838_);
v___x_2843_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4);
v___x_2844_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2844_, 0, v___x_2842_);
lean_ctor_set(v___x_2844_, 1, v___x_2843_);
v___x_2845_ = l_Lean_MessageData_ofExpr(v___y_2840_);
v___x_2846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2846_, 0, v___x_2844_);
lean_ctor_set(v___x_2846_, 1, v___x_2845_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg(v_cls_2835_, v___x_2846_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_);
v___y_2847_ = _res.v0;
v___y_2848_ = _res.v1;
}
if (v___y_2848_ == 0)
{
lean_dec(v___y_2847_);
v___y_2801_ = v_a_2770_;
v___y_2802_ = v_a_2771_;
v___y_2803_ = v_a_2772_;
v___y_2804_ = v_a_2773_;
v___y_2805_ = v_a_2774_;
v___y_2806_ = v_a_2775_;
v___y_2807_ = v_a_2776_;
v___y_2808_ = v_a_2777_;
v___y_2809_ = v_a_2778_;
v___y_2810_ = v_a_2779_;
v___y_2811_ = v_a_2780_;
goto v___jp_2800_;
}
else
{
lean_dec_ref(v_c_u2082_2769_);
lean_dec_ref(v_c_u2081_2768_);
struct lean_results_1 _res = {v___y_2847_, v___y_2848_};
return _res;
}
}
else
{
uint8_t v_tag_2849_; 
lean_dec(v___y_2838_);
lean_dec_ref(v_c_u2082_2769_);
lean_dec_ref(v_c_u2081_2768_);
v_tag_2849_ = 1;
struct lean_results_1 _res = {v___y_2840_, v_tag_2849_};
return _res;
}
}
else
{
uint8_t v_tag_2850_; 
lean_dec_ref(v_c_u2082_2769_);
lean_dec_ref(v_c_u2081_2768_);
v_tag_2850_ = 1;
struct lean_results_1 _res = {v___y_2838_, v_tag_2850_};
return _res;
}
}
}
v___jp_2782_:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2796_, 0, v_c_u2081_2768_);
lean_ctor_set(v___x_2796_, 1, v_c_u2082_2769_);
v___x_2797_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2797_, 0, v___y_2794_);
lean_ctor_set(v___x_2797_, 1, v___x_2796_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*2, v___y_2795_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_2797_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2791_, v___y_2783_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2787_, v___y_2793_, v___y_2792_);
}
v___jp_2800_:
{
lean_object* v_p_2812_; 
v_p_2812_ = lean_ctor_get(v_c_u2081_2768_, 0);
if (lean_obj_tag(v_p_2812_) == 1)
{
lean_object* v_p_2813_; 
v_p_2813_ = lean_ctor_get(v_c_u2082_2769_, 0);
if (lean_obj_tag(v_p_2813_) == 1)
{
uint8_t v_strict_2814_; lean_object* v_k_2815_; lean_object* v_p_2816_; uint8_t v_strict_2817_; lean_object* v_k_2818_; lean_object* v_p_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v_strict_2814_ = lean_ctor_get_uint8(v_c_u2081_2768_, sizeof(void*)*2);
v_k_2815_ = lean_ctor_get(v_p_2812_, 0);
v_p_2816_ = lean_ctor_get(v_p_2812_, 2);
v_strict_2817_ = lean_ctor_get_uint8(v_c_u2082_2769_, sizeof(void*)*2);
v_k_2818_ = lean_ctor_get(v_p_2813_, 0);
v_p_2819_ = lean_ctor_get(v_p_2813_, 2);
v___x_2820_ = lean_nat_abs(v_k_2818_);
v___x_2821_ = lean_nat_to_int(v___x_2820_);
lean_inc(v_p_2816_);
v___x_2822_ = l_Lean_Grind_Linarith_Poly_mul(v_p_2816_, v___x_2821_);
lean_dec(v___x_2821_);
v___x_2823_ = lean_nat_abs(v_k_2815_);
v___x_2824_ = lean_nat_to_int(v___x_2823_);
lean_inc(v_p_2819_);
v___x_2825_ = l_Lean_Grind_Linarith_Poly_mul(v_p_2819_, v___x_2824_);
lean_dec(v___x_2824_);
v___x_2826_ = l_Lean_Grind_Linarith_Poly_combine(v___x_2822_, v___x_2825_);
if (v_strict_2814_ == 0)
{
v___y_2783_ = v___y_2805_;
v___y_2784_ = v___y_2801_;
v___y_2785_ = v___y_2802_;
v___y_2786_ = v___y_2803_;
v___y_2787_ = v___y_2809_;
v___y_2788_ = v___y_2806_;
v___y_2789_ = v___y_2807_;
v___y_2790_ = v___y_2808_;
v___y_2791_ = v___y_2804_;
v___y_2792_ = v___y_2811_;
v___y_2793_ = v___y_2810_;
v___y_2794_ = v___x_2826_;
v___y_2795_ = v_strict_2817_;
goto v___jp_2782_;
}
else
{
v___y_2783_ = v___y_2805_;
v___y_2784_ = v___y_2801_;
v___y_2785_ = v___y_2802_;
v___y_2786_ = v___y_2803_;
v___y_2787_ = v___y_2809_;
v___y_2788_ = v___y_2806_;
v___y_2789_ = v___y_2807_;
v___y_2790_ = v___y_2808_;
v___y_2791_ = v___y_2804_;
v___y_2792_ = v___y_2811_;
v___y_2793_ = v___y_2810_;
v___y_2794_ = v___x_2826_;
v___y_2795_ = v_strict_2814_;
goto v___jp_2782_;
}
}
else
{
lean_object* v___y_2827_; uint8_t v___y_2828_; 
lean_dec_ref(v_c_u2081_2768_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_c_u2082_2769_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_);
v___y_2827_ = _res.v0;
v___y_2828_ = _res.v1;
}
lean_dec_ref(v_c_u2082_2769_);
struct lean_results_1 _res = {v___y_2827_, v___y_2828_};
return _res;
}
}
else
{
lean_object* v___y_2829_; uint8_t v___y_2830_; 
lean_dec_ref(v_c_u2082_2769_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected___redArg(v_c_u2081_2768_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_);
v___y_2829_ = _res.v0;
v___y_2830_ = _res.v1;
}
lean_dec_ref(v_c_u2081_2768_);
struct lean_results_1 _res = {v___y_2829_, v___y_2830_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___boxed(lean_object* v_c_u2081_2851_, lean_object* v_c_u2082_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_, lean_object* v_a_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_){
_start:
{
lean_object* v_res_2865_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict(v_c_u2081_2851_, v_c_u2082_2852_, v_a_2853_, v_a_2854_, v_a_2855_, v_a_2856_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_);
v_res_2865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2865_, 0, _res.v0);
}
lean_dec(v_a_2863_);
lean_dec_ref(v_a_2862_);
lean_dec(v_a_2861_);
lean_dec_ref(v_a_2860_);
lean_dec(v_a_2859_);
lean_dec_ref(v_a_2858_);
lean_dec(v_a_2857_);
lean_dec_ref(v_a_2856_);
lean_dec(v_a_2855_);
lean_dec(v_a_2854_);
lean_dec(v_a_2853_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go(lean_object* v_dvals_2866_, lean_object* v_v_2867_, lean_object* v_stop_2868_){
_start:
{
uint8_t v___x_2869_; 
v___x_2869_ = lean_int_dec_lt(v_stop_2868_, v_v_2867_);
if (v___x_2869_ == 0)
{
lean_object* v___x_2870_; uint8_t v___x_2871_; 
lean_inc(v_v_2867_);
v___x_2870_ = l_Rat_ofInt(v_v_2867_);
v___x_2871_ = l_Lean_Meta_Grind_Arith_Linear_inDiseqValues(v___x_2870_, v_dvals_2866_);
if (v___x_2871_ == 0)
{
lean_object* v___x_2872_; 
lean_dec(v_v_2867_);
v___x_2872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2872_, 0, v___x_2870_);
return v___x_2872_;
}
else
{
lean_object* v___x_2873_; lean_object* v___x_2874_; 
lean_dec_ref(v___x_2870_);
v___x_2873_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0);
v___x_2874_ = lean_int_add(v_v_2867_, v___x_2873_);
lean_dec(v_v_2867_);
v_v_2867_ = v___x_2874_;
goto _start;
}
}
else
{
lean_object* v___x_2876_; 
lean_dec(v_v_2867_);
v___x_2876_ = lean_box(0);
return v___x_2876_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go___boxed(lean_object* v_dvals_2877_, lean_object* v_v_2878_, lean_object* v_stop_2879_){
_start:
{
lean_object* v_res_2880_; 
v_res_2880_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go(v_dvals_2877_, v_v_2878_, v_stop_2879_);
lean_dec(v_stop_2879_);
lean_dec_ref(v_dvals_2877_);
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findInt_x3f(lean_object* v_lower_2881_, uint8_t v_lowerStrict_2882_, lean_object* v_upper_2883_, uint8_t v_upperStrict_2884_, lean_object* v_dvals_2885_){
_start:
{
lean_object* v___y_2887_; lean_object* v_start_2896_; lean_object* v___x_2897_; uint8_t v___x_2898_; 
lean_inc_ref(v_lower_2881_);
v_start_2896_ = l_Rat_ceil(v_lower_2881_);
lean_inc(v_start_2896_);
v___x_2897_ = l_Rat_ofInt(v_start_2896_);
v___x_2898_ = l_instDecidableEqRat_decEq(v___x_2897_, v_lower_2881_);
lean_dec_ref(v_lower_2881_);
lean_dec_ref(v___x_2897_);
if (v___x_2898_ == 0)
{
v___y_2887_ = v_start_2896_;
goto v___jp_2886_;
}
else
{
if (v_lowerStrict_2882_ == 0)
{
v___y_2887_ = v_start_2896_;
goto v___jp_2886_;
}
else
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2899_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0);
v___x_2900_ = lean_int_add(v_start_2896_, v___x_2899_);
lean_dec(v_start_2896_);
v___y_2887_ = v___x_2900_;
goto v___jp_2886_;
}
}
v___jp_2886_:
{
lean_object* v_stop_2888_; lean_object* v___x_2889_; uint8_t v___x_2890_; 
lean_inc_ref(v_upper_2883_);
v_stop_2888_ = l_Rat_floor(v_upper_2883_);
lean_inc(v_stop_2888_);
v___x_2889_ = l_Rat_ofInt(v_stop_2888_);
v___x_2890_ = l_instDecidableEqRat_decEq(v___x_2889_, v_upper_2883_);
lean_dec_ref(v_upper_2883_);
lean_dec_ref(v___x_2889_);
if (v___x_2890_ == 0)
{
lean_object* v___x_2891_; 
v___x_2891_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go(v_dvals_2885_, v___y_2887_, v_stop_2888_);
lean_dec(v_stop_2888_);
return v___x_2891_;
}
else
{
if (v_upperStrict_2884_ == 0)
{
lean_object* v___x_2892_; 
v___x_2892_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go(v_dvals_2885_, v___y_2887_, v_stop_2888_);
lean_dec(v_stop_2888_);
return v___x_2892_;
}
else
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2893_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0);
v___x_2894_ = lean_int_sub(v_stop_2888_, v___x_2893_);
lean_dec(v_stop_2888_);
v___x_2895_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findInt_x3f_go(v_dvals_2885_, v___y_2887_, v___x_2894_);
lean_dec(v___x_2894_);
return v___x_2895_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findInt_x3f___boxed(lean_object* v_lower_2901_, lean_object* v_lowerStrict_2902_, lean_object* v_upper_2903_, lean_object* v_upperStrict_2904_, lean_object* v_dvals_2905_){
_start:
{
uint8_t v_lowerStrict_boxed_2906_; uint8_t v_upperStrict_boxed_2907_; lean_object* v_res_2908_; 
v_lowerStrict_boxed_2906_ = lean_unbox(v_lowerStrict_2902_);
v_upperStrict_boxed_2907_ = lean_unbox(v_upperStrict_2904_);
v_res_2908_ = l_Lean_Meta_Grind_Arith_Linear_findInt_x3f(v_lower_2901_, v_lowerStrict_boxed_2906_, v_upper_2903_, v_upperStrict_boxed_2907_, v_dvals_2905_);
lean_dec_ref(v_dvals_2905_);
return v_res_2908_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_findRat___closed__0(void){
_start:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; 
v___x_2909_ = lean_unsigned_to_nat(2u);
v___x_2910_ = l_Nat_cast___at___00Lean_Meta_Grind_Arith_Linear_geAvoiding_spec__0(v___x_2909_);
return v___x_2910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findRat(lean_object* v_lower_2911_, lean_object* v_upper_2912_, lean_object* v_dvals_2913_){
_start:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v_mid_2916_; uint8_t v___x_2917_; 
lean_inc_ref(v_upper_2912_);
v___x_2914_ = l_Rat_add(v_lower_2911_, v_upper_2912_);
v___x_2915_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_findRat___closed__0, &l_Lean_Meta_Grind_Arith_Linear_findRat___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_findRat___closed__0);
v_mid_2916_ = l_Rat_div(v___x_2914_, v___x_2915_);
lean_dec_ref(v___x_2914_);
v___x_2917_ = l_Lean_Meta_Grind_Arith_Linear_inDiseqValues(v_mid_2916_, v_dvals_2913_);
if (v___x_2917_ == 0)
{
lean_dec_ref(v_upper_2912_);
return v_mid_2916_;
}
else
{
v_lower_2911_ = v_mid_2916_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_findRat___boxed(lean_object* v_lower_2919_, lean_object* v_upper_2920_, lean_object* v_dvals_2921_){
_start:
{
lean_object* v_res_2922_; 
v_res_2922_ = l_Lean_Meta_Grind_Arith_Linear_findRat(v_lower_2919_, v_upper_2920_, v_dvals_2921_);
lean_dec_ref(v_dvals_2921_);
return v_res_2922_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10_spec__11___redArg(lean_object* v_x_2923_, lean_object* v_x_2924_, lean_object* v_x_2925_, lean_object* v_x_2926_){
_start:
{
lean_object* v_ks_2927_; lean_object* v_vs_2928_; lean_object* v___x_2930_; uint8_t v_isShared_2931_; uint8_t v_isSharedCheck_2952_; 
v_ks_2927_ = lean_ctor_get(v_x_2923_, 0);
v_vs_2928_ = lean_ctor_get(v_x_2923_, 1);
v_isSharedCheck_2952_ = !lean_is_exclusive(v_x_2923_);
if (v_isSharedCheck_2952_ == 0)
{
v___x_2930_ = v_x_2923_;
v_isShared_2931_ = v_isSharedCheck_2952_;
goto v_resetjp_2929_;
}
else
{
lean_inc(v_vs_2928_);
lean_inc(v_ks_2927_);
lean_dec(v_x_2923_);
v___x_2930_ = lean_box(0);
v_isShared_2931_ = v_isSharedCheck_2952_;
goto v_resetjp_2929_;
}
v_resetjp_2929_:
{
lean_object* v___x_2932_; uint8_t v___x_2933_; 
v___x_2932_ = lean_array_get_size(v_ks_2927_);
v___x_2933_ = lean_nat_dec_lt(v_x_2924_, v___x_2932_);
if (v___x_2933_ == 0)
{
lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2937_; 
lean_dec(v_x_2924_);
v___x_2934_ = lean_array_push(v_ks_2927_, v_x_2925_);
v___x_2935_ = lean_array_push(v_vs_2928_, v_x_2926_);
if (v_isShared_2931_ == 0)
{
lean_ctor_set(v___x_2930_, 1, v___x_2935_);
lean_ctor_set(v___x_2930_, 0, v___x_2934_);
v___x_2937_ = v___x_2930_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v___x_2934_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v___x_2935_);
v___x_2937_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
return v___x_2937_;
}
}
else
{
lean_object* v_k_x27_2939_; uint8_t v___x_2940_; 
v_k_x27_2939_ = lean_array_fget_borrowed(v_ks_2927_, v_x_2924_);
v___x_2940_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_x_2925_, v_k_x27_2939_);
if (v___x_2940_ == 0)
{
lean_object* v___x_2942_; 
if (v_isShared_2931_ == 0)
{
v___x_2942_ = v___x_2930_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_ks_2927_);
lean_ctor_set(v_reuseFailAlloc_2946_, 1, v_vs_2928_);
v___x_2942_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
lean_object* v___x_2943_; lean_object* v___x_2944_; 
v___x_2943_ = lean_unsigned_to_nat(1u);
v___x_2944_ = lean_nat_add(v_x_2924_, v___x_2943_);
lean_dec(v_x_2924_);
v_x_2923_ = v___x_2942_;
v_x_2924_ = v___x_2944_;
goto _start;
}
}
else
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2950_; 
v___x_2947_ = lean_array_fset(v_ks_2927_, v_x_2924_, v_x_2925_);
v___x_2948_ = lean_array_fset(v_vs_2928_, v_x_2924_, v_x_2926_);
lean_dec(v_x_2924_);
if (v_isShared_2931_ == 0)
{
lean_ctor_set(v___x_2930_, 1, v___x_2948_);
lean_ctor_set(v___x_2930_, 0, v___x_2947_);
v___x_2950_ = v___x_2930_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v___x_2947_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v___x_2948_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10___redArg(lean_object* v_n_2953_, lean_object* v_k_2954_, lean_object* v_v_2955_){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; 
v___x_2956_ = lean_unsigned_to_nat(0u);
v___x_2957_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10_spec__11___redArg(v_n_2953_, v___x_2956_, v_k_2954_, v_v_2955_);
return v___x_2957_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_2958_; 
v___x_2958_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg(lean_object* v_x_2959_, size_t v_x_2960_, size_t v_x_2961_, lean_object* v_x_2962_, lean_object* v_x_2963_){
_start:
{
if (lean_ptr_tag(v_x_2959_) == 0)
{
lean_object* v_es_2964_; size_t v___x_2965_; size_t v___x_2966_; lean_object* v_j_2967_; lean_object* v___x_2968_; uint8_t v___x_2969_; 
v_es_2964_ = lean_ctor_get(v_x_2959_, 0);
v___x_2965_ = ((size_t)31ULL);
v___x_2966_ = lean_usize_land(v_x_2960_, v___x_2965_);
v_j_2967_ = lean_usize_to_nat(v___x_2966_);
v___x_2968_ = lean_array_get_size(v_es_2964_);
v___x_2969_ = lean_nat_dec_lt(v_j_2967_, v___x_2968_);
if (v___x_2969_ == 0)
{
lean_dec(v_j_2967_);
lean_dec(v_x_2963_);
lean_dec(v_x_2962_);
return v_x_2959_;
}
else
{
lean_object* v___x_2971_; uint8_t v_isShared_2972_; uint8_t v_isSharedCheck_3009_; 
lean_inc_ref(v_es_2964_);
v_isSharedCheck_3009_ = !lean_is_exclusive(v_x_2959_);
if (v_isSharedCheck_3009_ == 0)
{
lean_object* v_unused_3010_; 
v_unused_3010_ = lean_ctor_get(v_x_2959_, 0);
lean_dec(v_unused_3010_);
v___x_2971_ = v_x_2959_;
v_isShared_2972_ = v_isSharedCheck_3009_;
goto v_resetjp_2970_;
}
else
{
lean_dec(v_x_2959_);
v___x_2971_ = lean_box(0);
v_isShared_2972_ = v_isSharedCheck_3009_;
goto v_resetjp_2970_;
}
v_resetjp_2970_:
{
lean_object* v_xs_2973_; lean_object* v_v_2974_; lean_object* v___x_2975_; lean_object* v_xs_x27_2976_; lean_object* v___y_2978_; 
v_xs_2973_ = lean_ensure_exclusive_array(v_es_2964_);
v_v_2974_ = lean_array_fget_borrowed(v_xs_2973_, v_j_2967_);
v___x_2975_ = lean_box(0);
v_xs_x27_2976_ = lean_array_fset_exclusive_no_dec(v_xs_2973_, v_j_2967_, v___x_2975_);
switch(lean_obj_tag(v_v_2974_))
{
case 0:
{
lean_object* v_key_2983_; lean_object* v_val_2984_; lean_object* v___x_2986_; uint8_t v_isShared_2987_; uint8_t v_isSharedCheck_2994_; 
v_key_2983_ = lean_ctor_get(v_v_2974_, 0);
v_val_2984_ = lean_ctor_get(v_v_2974_, 1);
v_isSharedCheck_2994_ = !lean_is_exclusive(v_v_2974_);
if (v_isSharedCheck_2994_ == 0)
{
v___x_2986_ = v_v_2974_;
v_isShared_2987_ = v_isSharedCheck_2994_;
goto v_resetjp_2985_;
}
else
{
lean_inc(v_val_2984_);
lean_inc(v_key_2983_);
lean_dec(v_v_2974_);
v___x_2986_ = lean_box(0);
v_isShared_2987_ = v_isSharedCheck_2994_;
goto v_resetjp_2985_;
}
v_resetjp_2985_:
{
uint8_t v___x_2988_; 
v___x_2988_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_x_2962_, v_key_2983_);
if (v___x_2988_ == 0)
{
lean_object* v___x_2989_; lean_object* v___x_2990_; 
lean_del_object(v___x_2986_);
v___x_2989_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2983_, v_val_2984_, v_x_2962_, v_x_2963_);
v___x_2990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2990_, 0, v___x_2989_);
v___y_2978_ = v___x_2990_;
goto v___jp_2977_;
}
else
{
lean_object* v___x_2992_; 
lean_dec(v_val_2984_);
lean_dec(v_key_2983_);
if (v_isShared_2987_ == 0)
{
lean_ctor_set(v___x_2986_, 1, v_x_2963_);
lean_ctor_set(v___x_2986_, 0, v_x_2962_);
v___x_2992_ = v___x_2986_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v_x_2962_);
lean_ctor_set(v_reuseFailAlloc_2993_, 1, v_x_2963_);
v___x_2992_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
v___y_2978_ = v___x_2992_;
goto v___jp_2977_;
}
}
}
}
case 1:
{
lean_object* v_node_2995_; lean_object* v___x_2997_; uint8_t v_isShared_2998_; uint8_t v_isSharedCheck_3007_; 
v_node_2995_ = lean_ctor_get(v_v_2974_, 0);
v_isSharedCheck_3007_ = !lean_is_exclusive(v_v_2974_);
if (v_isSharedCheck_3007_ == 0)
{
v___x_2997_ = v_v_2974_;
v_isShared_2998_ = v_isSharedCheck_3007_;
goto v_resetjp_2996_;
}
else
{
lean_inc(v_node_2995_);
lean_dec(v_v_2974_);
v___x_2997_ = lean_box(0);
v_isShared_2998_ = v_isSharedCheck_3007_;
goto v_resetjp_2996_;
}
v_resetjp_2996_:
{
size_t v___x_2999_; size_t v___x_3000_; size_t v___x_3001_; size_t v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3005_; 
v___x_2999_ = ((size_t)5ULL);
v___x_3000_ = lean_usize_shift_right(v_x_2960_, v___x_2999_);
v___x_3001_ = ((size_t)1ULL);
v___x_3002_ = lean_usize_add(v_x_2961_, v___x_3001_);
v___x_3003_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg(v_node_2995_, v___x_3000_, v___x_3002_, v_x_2962_, v_x_2963_);
if (v_isShared_2998_ == 0)
{
lean_ctor_set(v___x_2997_, 0, v___x_3003_);
v___x_3005_ = v___x_2997_;
goto v_reusejp_3004_;
}
else
{
lean_object* v_reuseFailAlloc_3006_; 
v_reuseFailAlloc_3006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3006_, 0, v___x_3003_);
v___x_3005_ = v_reuseFailAlloc_3006_;
goto v_reusejp_3004_;
}
v_reusejp_3004_:
{
v___y_2978_ = v___x_3005_;
goto v___jp_2977_;
}
}
}
case 2:
{
lean_object* v___x_3008_; 
v___x_3008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3008_, 0, v_x_2962_);
lean_ctor_set(v___x_3008_, 1, v_x_2963_);
v___y_2978_ = v___x_3008_;
goto v___jp_2977_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2977_:
{
lean_object* v___x_2979_; lean_object* v___x_2981_; 
v___x_2979_ = lean_array_fset(v_xs_x27_2976_, v_j_2967_, v___y_2978_);
lean_dec(v_j_2967_);
if (v_isShared_2972_ == 0)
{
lean_ctor_set(v___x_2971_, 0, v___x_2979_);
v___x_2981_ = v___x_2971_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v___x_2979_);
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
lean_object* v_ks_3011_; lean_object* v_vs_3012_; lean_object* v___x_3014_; uint8_t v_isShared_3015_; uint8_t v_isSharedCheck_3030_; 
v_ks_3011_ = lean_ctor_get(v_x_2959_, 0);
v_vs_3012_ = lean_ctor_get(v_x_2959_, 1);
v_isSharedCheck_3030_ = !lean_is_exclusive(v_x_2959_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_3014_ = v_x_2959_;
v_isShared_3015_ = v_isSharedCheck_3030_;
goto v_resetjp_3013_;
}
else
{
lean_inc(v_vs_3012_);
lean_inc(v_ks_3011_);
lean_dec(v_x_2959_);
v___x_3014_ = lean_box(0);
v_isShared_3015_ = v_isSharedCheck_3030_;
goto v_resetjp_3013_;
}
v_resetjp_3013_:
{
lean_object* v___x_3017_; 
if (v_isShared_3015_ == 0)
{
v___x_3017_ = v___x_3014_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v_ks_3011_);
lean_ctor_set(v_reuseFailAlloc_3029_, 1, v_vs_3012_);
v___x_3017_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
lean_object* v_newNode_3018_; size_t v___x_3019_; uint8_t v___x_3020_; 
v_newNode_3018_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10___redArg(v___x_3017_, v_x_2962_, v_x_2963_);
v___x_3019_ = ((size_t)7ULL);
v___x_3020_ = lean_usize_dec_le(v___x_3019_, v_x_2961_);
if (v___x_3020_ == 0)
{
lean_object* v___x_3021_; lean_object* v___x_3022_; uint8_t v___x_3023_; 
v___x_3021_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3018_);
v___x_3022_ = lean_unsigned_to_nat(4u);
v___x_3023_ = lean_nat_dec_lt(v___x_3021_, v___x_3022_);
lean_dec(v___x_3021_);
if (v___x_3023_ == 0)
{
lean_object* v_ks_3024_; lean_object* v_vs_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; 
v_ks_3024_ = lean_ctor_get(v_newNode_3018_, 0);
lean_inc_ref(v_ks_3024_);
v_vs_3025_ = lean_ctor_get(v_newNode_3018_, 1);
lean_inc_ref(v_vs_3025_);
lean_dec_ref(v_newNode_3018_);
v___x_3026_ = lean_unsigned_to_nat(0u);
v___x_3027_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___closed__0);
v___x_3028_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___redArg(v_x_2961_, v_ks_3024_, v_vs_3025_, v___x_3026_, v___x_3027_);
lean_dec_ref(v_vs_3025_);
lean_dec_ref(v_ks_3024_);
return v___x_3028_;
}
else
{
return v_newNode_3018_;
}
}
else
{
return v_newNode_3018_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___redArg(size_t v_depth_3031_, lean_object* v_keys_3032_, lean_object* v_vals_3033_, lean_object* v_i_3034_, lean_object* v_entries_3035_){
_start:
{
lean_object* v___x_3036_; uint8_t v___x_3037_; 
v___x_3036_ = lean_array_get_size(v_keys_3032_);
v___x_3037_ = lean_nat_dec_lt(v_i_3034_, v___x_3036_);
if (v___x_3037_ == 0)
{
lean_dec(v_i_3034_);
return v_entries_3035_;
}
else
{
lean_object* v_k_3038_; lean_object* v_v_3039_; uint64_t v___x_3040_; size_t v_h_3041_; size_t v___x_3042_; lean_object* v___x_3043_; size_t v___x_3044_; size_t v___x_3045_; size_t v___x_3046_; size_t v_h_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v_k_3038_ = lean_array_fget_borrowed(v_keys_3032_, v_i_3034_);
v_v_3039_ = lean_array_fget_borrowed(v_vals_3033_, v_i_3034_);
v___x_3040_ = l_Lean_Meta_Grind_Arith_Linear_instHashablePoly__lean_hash(v_k_3038_);
v_h_3041_ = lean_uint64_to_usize(v___x_3040_);
v___x_3042_ = ((size_t)5ULL);
v___x_3043_ = lean_unsigned_to_nat(1u);
v___x_3044_ = ((size_t)1ULL);
v___x_3045_ = lean_usize_sub(v_depth_3031_, v___x_3044_);
v___x_3046_ = lean_usize_mul(v___x_3042_, v___x_3045_);
v_h_3047_ = lean_usize_shift_right(v_h_3041_, v___x_3046_);
v___x_3048_ = lean_nat_add(v_i_3034_, v___x_3043_);
lean_dec(v_i_3034_);
lean_inc(v_v_3039_);
lean_inc(v_k_3038_);
v___x_3049_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg(v_entries_3035_, v_h_3047_, v_depth_3031_, v_k_3038_, v_v_3039_);
v_i_3034_ = v___x_3048_;
v_entries_3035_ = v___x_3049_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___redArg___boxed(lean_object* v_depth_3051_, lean_object* v_keys_3052_, lean_object* v_vals_3053_, lean_object* v_i_3054_, lean_object* v_entries_3055_){
_start:
{
size_t v_depth_boxed_3056_; lean_object* v_res_3057_; 
v_depth_boxed_3056_ = lean_unbox_usize(v_depth_3051_);
lean_dec(v_depth_3051_);
v_res_3057_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___redArg(v_depth_boxed_3056_, v_keys_3052_, v_vals_3053_, v_i_3054_, v_entries_3055_);
lean_dec_ref(v_vals_3053_);
lean_dec_ref(v_keys_3052_);
return v_res_3057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg___boxed(lean_object* v_x_3058_, lean_object* v_x_3059_, lean_object* v_x_3060_, lean_object* v_x_3061_, lean_object* v_x_3062_){
_start:
{
size_t v_x_43743__boxed_3063_; size_t v_x_43744__boxed_3064_; lean_object* v_res_3065_; 
v_x_43743__boxed_3063_ = lean_unbox_usize(v_x_3059_);
lean_dec(v_x_3059_);
v_x_43744__boxed_3064_ = lean_unbox_usize(v_x_3060_);
lean_dec(v_x_3060_);
v_res_3065_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg(v_x_3058_, v_x_43743__boxed_3063_, v_x_43744__boxed_3064_, v_x_3061_, v_x_3062_);
return v_res_3065_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3___redArg(lean_object* v_x_3066_, lean_object* v_x_3067_, lean_object* v_x_3068_){
_start:
{
uint64_t v___x_3069_; size_t v___x_3070_; size_t v___x_3071_; lean_object* v___x_3072_; 
v___x_3069_ = l_Lean_Meta_Grind_Arith_Linear_instHashablePoly__lean_hash(v_x_3067_);
v___x_3070_ = lean_uint64_to_usize(v___x_3069_);
v___x_3071_ = ((size_t)1ULL);
v___x_3072_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg(v_x_3066_, v___x_3070_, v___x_3071_, v_x_3067_, v_x_3068_);
return v___x_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___lam__0(lean_object* v___y_3073_, lean_object* v_p_3074_, lean_object* v_a_3075_, lean_object* v_s_3076_){
_start:
{
lean_object* v_structs_3077_; lean_object* v_typeIdOf_3078_; lean_object* v_exprToStructId_3079_; lean_object* v_exprToStructIdEntries_3080_; lean_object* v_forbiddenNatModules_3081_; lean_object* v_natStructs_3082_; lean_object* v_natTypeIdOf_3083_; lean_object* v_exprToNatStructId_3084_; lean_object* v___x_3085_; uint8_t v___x_3086_; 
v_structs_3077_ = lean_ctor_get(v_s_3076_, 0);
v_typeIdOf_3078_ = lean_ctor_get(v_s_3076_, 1);
v_exprToStructId_3079_ = lean_ctor_get(v_s_3076_, 2);
v_exprToStructIdEntries_3080_ = lean_ctor_get(v_s_3076_, 3);
v_forbiddenNatModules_3081_ = lean_ctor_get(v_s_3076_, 4);
v_natStructs_3082_ = lean_ctor_get(v_s_3076_, 5);
v_natTypeIdOf_3083_ = lean_ctor_get(v_s_3076_, 6);
v_exprToNatStructId_3084_ = lean_ctor_get(v_s_3076_, 7);
v___x_3085_ = lean_array_get_size(v_structs_3077_);
v___x_3086_ = lean_nat_dec_lt(v___y_3073_, v___x_3085_);
if (v___x_3086_ == 0)
{
lean_dec(v_a_3075_);
lean_dec(v_p_3074_);
return v_s_3076_;
}
else
{
lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3148_; 
lean_inc_ref(v_exprToNatStructId_3084_);
lean_inc_ref(v_natTypeIdOf_3083_);
lean_inc_ref(v_natStructs_3082_);
lean_inc_ref(v_forbiddenNatModules_3081_);
lean_inc_ref(v_exprToStructIdEntries_3080_);
lean_inc_ref(v_exprToStructId_3079_);
lean_inc_ref(v_typeIdOf_3078_);
lean_inc_ref(v_structs_3077_);
v_isSharedCheck_3148_ = !lean_is_exclusive(v_s_3076_);
if (v_isSharedCheck_3148_ == 0)
{
lean_object* v_unused_3149_; lean_object* v_unused_3150_; lean_object* v_unused_3151_; lean_object* v_unused_3152_; lean_object* v_unused_3153_; lean_object* v_unused_3154_; lean_object* v_unused_3155_; lean_object* v_unused_3156_; 
v_unused_3149_ = lean_ctor_get(v_s_3076_, 7);
lean_dec(v_unused_3149_);
v_unused_3150_ = lean_ctor_get(v_s_3076_, 6);
lean_dec(v_unused_3150_);
v_unused_3151_ = lean_ctor_get(v_s_3076_, 5);
lean_dec(v_unused_3151_);
v_unused_3152_ = lean_ctor_get(v_s_3076_, 4);
lean_dec(v_unused_3152_);
v_unused_3153_ = lean_ctor_get(v_s_3076_, 3);
lean_dec(v_unused_3153_);
v_unused_3154_ = lean_ctor_get(v_s_3076_, 2);
lean_dec(v_unused_3154_);
v_unused_3155_ = lean_ctor_get(v_s_3076_, 1);
lean_dec(v_unused_3155_);
v_unused_3156_ = lean_ctor_get(v_s_3076_, 0);
lean_dec(v_unused_3156_);
v___x_3088_ = v_s_3076_;
v_isShared_3089_ = v_isSharedCheck_3148_;
goto v_resetjp_3087_;
}
else
{
lean_dec(v_s_3076_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3148_;
goto v_resetjp_3087_;
}
v_resetjp_3087_:
{
lean_object* v_v_3090_; lean_object* v_id_3091_; lean_object* v_ringId_x3f_3092_; lean_object* v_type_3093_; lean_object* v_u_3094_; lean_object* v_intModuleInst_3095_; lean_object* v_leInst_x3f_3096_; lean_object* v_ltInst_x3f_3097_; lean_object* v_lawfulOrderLTInst_x3f_3098_; lean_object* v_isPreorderInst_x3f_3099_; lean_object* v_orderedAddInst_x3f_3100_; lean_object* v_isLinearInst_x3f_3101_; lean_object* v_noNatDivInst_x3f_3102_; lean_object* v_ringInst_x3f_3103_; lean_object* v_commRingInst_x3f_3104_; lean_object* v_orderedRingInst_x3f_3105_; lean_object* v_fieldInst_x3f_3106_; lean_object* v_charInst_x3f_3107_; lean_object* v_zero_3108_; lean_object* v_ofNatZero_3109_; lean_object* v_one_x3f_3110_; lean_object* v_leFn_x3f_3111_; lean_object* v_ltFn_x3f_3112_; lean_object* v_addFn_3113_; lean_object* v_zsmulFn_3114_; lean_object* v_nsmulFn_3115_; lean_object* v_zsmulFn_x3f_3116_; lean_object* v_nsmulFn_x3f_3117_; lean_object* v_homomulFn_x3f_3118_; lean_object* v_subFn_3119_; lean_object* v_negFn_3120_; lean_object* v_vars_3121_; lean_object* v_varMap_3122_; lean_object* v_lowers_3123_; lean_object* v_uppers_3124_; lean_object* v_diseqs_3125_; lean_object* v_assignment_3126_; uint8_t v_caseSplits_3127_; lean_object* v_conflict_x3f_3128_; lean_object* v_diseqSplits_3129_; lean_object* v_elimEqs_3130_; lean_object* v_elimStack_3131_; lean_object* v_occurs_3132_; lean_object* v_ignored_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3147_; 
v_v_3090_ = lean_array_fget(v_structs_3077_, v___y_3073_);
v_id_3091_ = lean_ctor_get(v_v_3090_, 0);
v_ringId_x3f_3092_ = lean_ctor_get(v_v_3090_, 1);
v_type_3093_ = lean_ctor_get(v_v_3090_, 2);
v_u_3094_ = lean_ctor_get(v_v_3090_, 3);
v_intModuleInst_3095_ = lean_ctor_get(v_v_3090_, 4);
v_leInst_x3f_3096_ = lean_ctor_get(v_v_3090_, 5);
v_ltInst_x3f_3097_ = lean_ctor_get(v_v_3090_, 6);
v_lawfulOrderLTInst_x3f_3098_ = lean_ctor_get(v_v_3090_, 7);
v_isPreorderInst_x3f_3099_ = lean_ctor_get(v_v_3090_, 8);
v_orderedAddInst_x3f_3100_ = lean_ctor_get(v_v_3090_, 9);
v_isLinearInst_x3f_3101_ = lean_ctor_get(v_v_3090_, 10);
v_noNatDivInst_x3f_3102_ = lean_ctor_get(v_v_3090_, 11);
v_ringInst_x3f_3103_ = lean_ctor_get(v_v_3090_, 12);
v_commRingInst_x3f_3104_ = lean_ctor_get(v_v_3090_, 13);
v_orderedRingInst_x3f_3105_ = lean_ctor_get(v_v_3090_, 14);
v_fieldInst_x3f_3106_ = lean_ctor_get(v_v_3090_, 15);
v_charInst_x3f_3107_ = lean_ctor_get(v_v_3090_, 16);
v_zero_3108_ = lean_ctor_get(v_v_3090_, 17);
v_ofNatZero_3109_ = lean_ctor_get(v_v_3090_, 18);
v_one_x3f_3110_ = lean_ctor_get(v_v_3090_, 19);
v_leFn_x3f_3111_ = lean_ctor_get(v_v_3090_, 20);
v_ltFn_x3f_3112_ = lean_ctor_get(v_v_3090_, 21);
v_addFn_3113_ = lean_ctor_get(v_v_3090_, 22);
v_zsmulFn_3114_ = lean_ctor_get(v_v_3090_, 23);
v_nsmulFn_3115_ = lean_ctor_get(v_v_3090_, 24);
v_zsmulFn_x3f_3116_ = lean_ctor_get(v_v_3090_, 25);
v_nsmulFn_x3f_3117_ = lean_ctor_get(v_v_3090_, 26);
v_homomulFn_x3f_3118_ = lean_ctor_get(v_v_3090_, 27);
v_subFn_3119_ = lean_ctor_get(v_v_3090_, 28);
v_negFn_3120_ = lean_ctor_get(v_v_3090_, 29);
v_vars_3121_ = lean_ctor_get(v_v_3090_, 30);
v_varMap_3122_ = lean_ctor_get(v_v_3090_, 31);
v_lowers_3123_ = lean_ctor_get(v_v_3090_, 32);
v_uppers_3124_ = lean_ctor_get(v_v_3090_, 33);
v_diseqs_3125_ = lean_ctor_get(v_v_3090_, 34);
v_assignment_3126_ = lean_ctor_get(v_v_3090_, 35);
v_caseSplits_3127_ = lean_ctor_get_uint8(v_v_3090_, sizeof(void*)*42);
v_conflict_x3f_3128_ = lean_ctor_get(v_v_3090_, 36);
v_diseqSplits_3129_ = lean_ctor_get(v_v_3090_, 37);
v_elimEqs_3130_ = lean_ctor_get(v_v_3090_, 38);
v_elimStack_3131_ = lean_ctor_get(v_v_3090_, 39);
v_occurs_3132_ = lean_ctor_get(v_v_3090_, 40);
v_ignored_3133_ = lean_ctor_get(v_v_3090_, 41);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_v_3090_);
if (v_isSharedCheck_3147_ == 0)
{
v___x_3135_ = v_v_3090_;
v_isShared_3136_ = v_isSharedCheck_3147_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_ignored_3133_);
lean_inc(v_occurs_3132_);
lean_inc(v_elimStack_3131_);
lean_inc(v_elimEqs_3130_);
lean_inc(v_diseqSplits_3129_);
lean_inc(v_conflict_x3f_3128_);
lean_inc(v_assignment_3126_);
lean_inc(v_diseqs_3125_);
lean_inc(v_uppers_3124_);
lean_inc(v_lowers_3123_);
lean_inc(v_varMap_3122_);
lean_inc(v_vars_3121_);
lean_inc(v_negFn_3120_);
lean_inc(v_subFn_3119_);
lean_inc(v_homomulFn_x3f_3118_);
lean_inc(v_nsmulFn_x3f_3117_);
lean_inc(v_zsmulFn_x3f_3116_);
lean_inc(v_nsmulFn_3115_);
lean_inc(v_zsmulFn_3114_);
lean_inc(v_addFn_3113_);
lean_inc(v_ltFn_x3f_3112_);
lean_inc(v_leFn_x3f_3111_);
lean_inc(v_one_x3f_3110_);
lean_inc(v_ofNatZero_3109_);
lean_inc(v_zero_3108_);
lean_inc(v_charInst_x3f_3107_);
lean_inc(v_fieldInst_x3f_3106_);
lean_inc(v_orderedRingInst_x3f_3105_);
lean_inc(v_commRingInst_x3f_3104_);
lean_inc(v_ringInst_x3f_3103_);
lean_inc(v_noNatDivInst_x3f_3102_);
lean_inc(v_isLinearInst_x3f_3101_);
lean_inc(v_orderedAddInst_x3f_3100_);
lean_inc(v_isPreorderInst_x3f_3099_);
lean_inc(v_lawfulOrderLTInst_x3f_3098_);
lean_inc(v_ltInst_x3f_3097_);
lean_inc(v_leInst_x3f_3096_);
lean_inc(v_intModuleInst_3095_);
lean_inc(v_u_3094_);
lean_inc(v_type_3093_);
lean_inc(v_ringId_x3f_3092_);
lean_inc(v_id_3091_);
lean_dec(v_v_3090_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3147_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v___x_3137_; lean_object* v_xs_x27_3138_; lean_object* v___x_3139_; lean_object* v___x_3141_; 
v___x_3137_ = lean_box(0);
v_xs_x27_3138_ = lean_array_fset(v_structs_3077_, v___y_3073_, v___x_3137_);
v___x_3139_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3___redArg(v_diseqSplits_3129_, v_p_3074_, v_a_3075_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 37, v___x_3139_);
v___x_3141_ = v___x_3135_;
goto v_reusejp_3140_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v_id_3091_);
lean_ctor_set(v_reuseFailAlloc_3146_, 1, v_ringId_x3f_3092_);
lean_ctor_set(v_reuseFailAlloc_3146_, 2, v_type_3093_);
lean_ctor_set(v_reuseFailAlloc_3146_, 3, v_u_3094_);
lean_ctor_set(v_reuseFailAlloc_3146_, 4, v_intModuleInst_3095_);
lean_ctor_set(v_reuseFailAlloc_3146_, 5, v_leInst_x3f_3096_);
lean_ctor_set(v_reuseFailAlloc_3146_, 6, v_ltInst_x3f_3097_);
lean_ctor_set(v_reuseFailAlloc_3146_, 7, v_lawfulOrderLTInst_x3f_3098_);
lean_ctor_set(v_reuseFailAlloc_3146_, 8, v_isPreorderInst_x3f_3099_);
lean_ctor_set(v_reuseFailAlloc_3146_, 9, v_orderedAddInst_x3f_3100_);
lean_ctor_set(v_reuseFailAlloc_3146_, 10, v_isLinearInst_x3f_3101_);
lean_ctor_set(v_reuseFailAlloc_3146_, 11, v_noNatDivInst_x3f_3102_);
lean_ctor_set(v_reuseFailAlloc_3146_, 12, v_ringInst_x3f_3103_);
lean_ctor_set(v_reuseFailAlloc_3146_, 13, v_commRingInst_x3f_3104_);
lean_ctor_set(v_reuseFailAlloc_3146_, 14, v_orderedRingInst_x3f_3105_);
lean_ctor_set(v_reuseFailAlloc_3146_, 15, v_fieldInst_x3f_3106_);
lean_ctor_set(v_reuseFailAlloc_3146_, 16, v_charInst_x3f_3107_);
lean_ctor_set(v_reuseFailAlloc_3146_, 17, v_zero_3108_);
lean_ctor_set(v_reuseFailAlloc_3146_, 18, v_ofNatZero_3109_);
lean_ctor_set(v_reuseFailAlloc_3146_, 19, v_one_x3f_3110_);
lean_ctor_set(v_reuseFailAlloc_3146_, 20, v_leFn_x3f_3111_);
lean_ctor_set(v_reuseFailAlloc_3146_, 21, v_ltFn_x3f_3112_);
lean_ctor_set(v_reuseFailAlloc_3146_, 22, v_addFn_3113_);
lean_ctor_set(v_reuseFailAlloc_3146_, 23, v_zsmulFn_3114_);
lean_ctor_set(v_reuseFailAlloc_3146_, 24, v_nsmulFn_3115_);
lean_ctor_set(v_reuseFailAlloc_3146_, 25, v_zsmulFn_x3f_3116_);
lean_ctor_set(v_reuseFailAlloc_3146_, 26, v_nsmulFn_x3f_3117_);
lean_ctor_set(v_reuseFailAlloc_3146_, 27, v_homomulFn_x3f_3118_);
lean_ctor_set(v_reuseFailAlloc_3146_, 28, v_subFn_3119_);
lean_ctor_set(v_reuseFailAlloc_3146_, 29, v_negFn_3120_);
lean_ctor_set(v_reuseFailAlloc_3146_, 30, v_vars_3121_);
lean_ctor_set(v_reuseFailAlloc_3146_, 31, v_varMap_3122_);
lean_ctor_set(v_reuseFailAlloc_3146_, 32, v_lowers_3123_);
lean_ctor_set(v_reuseFailAlloc_3146_, 33, v_uppers_3124_);
lean_ctor_set(v_reuseFailAlloc_3146_, 34, v_diseqs_3125_);
lean_ctor_set(v_reuseFailAlloc_3146_, 35, v_assignment_3126_);
lean_ctor_set(v_reuseFailAlloc_3146_, 36, v_conflict_x3f_3128_);
lean_ctor_set(v_reuseFailAlloc_3146_, 37, v___x_3139_);
lean_ctor_set(v_reuseFailAlloc_3146_, 38, v_elimEqs_3130_);
lean_ctor_set(v_reuseFailAlloc_3146_, 39, v_elimStack_3131_);
lean_ctor_set(v_reuseFailAlloc_3146_, 40, v_occurs_3132_);
lean_ctor_set(v_reuseFailAlloc_3146_, 41, v_ignored_3133_);
lean_ctor_set_uint8(v_reuseFailAlloc_3146_, sizeof(void*)*42, v_caseSplits_3127_);
v___x_3141_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3140_;
}
v_reusejp_3140_:
{
lean_object* v___x_3142_; lean_object* v___x_3144_; 
v___x_3142_ = lean_array_fset(v_xs_x27_3138_, v___y_3073_, v___x_3141_);
if (v_isShared_3089_ == 0)
{
lean_ctor_set(v___x_3088_, 0, v___x_3142_);
v___x_3144_ = v___x_3088_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v___x_3142_);
lean_ctor_set(v_reuseFailAlloc_3145_, 1, v_typeIdOf_3078_);
lean_ctor_set(v_reuseFailAlloc_3145_, 2, v_exprToStructId_3079_);
lean_ctor_set(v_reuseFailAlloc_3145_, 3, v_exprToStructIdEntries_3080_);
lean_ctor_set(v_reuseFailAlloc_3145_, 4, v_forbiddenNatModules_3081_);
lean_ctor_set(v_reuseFailAlloc_3145_, 5, v_natStructs_3082_);
lean_ctor_set(v_reuseFailAlloc_3145_, 6, v_natTypeIdOf_3083_);
lean_ctor_set(v_reuseFailAlloc_3145_, 7, v_exprToNatStructId_3084_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
return v___x_3144_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___lam__0___boxed(lean_object* v___y_3157_, lean_object* v_p_3158_, lean_object* v_a_3159_, lean_object* v_s_3160_){
_start:
{
lean_object* v_res_3161_; 
v_res_3161_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___lam__0(v___y_3157_, v_p_3158_, v_a_3159_, v_s_3160_);
lean_dec(v___y_3157_);
return v_res_3161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(lean_object* v_cls_3162_, lean_object* v_msg_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_){
_start:
{
lean_object* v_ref_3169_; lean_object* v___y_3170_; uint8_t v___y_3171_; lean_object* v___x_3172_; lean_object* v_traceState_3173_; lean_object* v_env_3174_; lean_object* v_nextMacroScope_3175_; lean_object* v_ngen_3176_; lean_object* v_auxDeclNGen_3177_; lean_object* v_cache_3178_; lean_object* v_recordedDeps_3179_; lean_object* v_messages_3180_; lean_object* v_infoState_3181_; lean_object* v_snapshotTasks_3182_; lean_object* v___x_3184_; uint8_t v_isShared_3185_; uint8_t v_isSharedCheck_3210_; 
v_ref_3169_ = lean_ctor_get(v___y_3166_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2(v_msg_3163_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_);
v___y_3170_ = _res.v0;
v___y_3171_ = _res.v1;
}
v___x_3172_ = lean_st_ref_take(v___y_3167_);
v_traceState_3173_ = lean_ctor_get(v___x_3172_, 4);
v_env_3174_ = lean_ctor_get(v___x_3172_, 0);
v_nextMacroScope_3175_ = lean_ctor_get(v___x_3172_, 1);
v_ngen_3176_ = lean_ctor_get(v___x_3172_, 2);
v_auxDeclNGen_3177_ = lean_ctor_get(v___x_3172_, 3);
v_cache_3178_ = lean_ctor_get(v___x_3172_, 5);
v_recordedDeps_3179_ = lean_ctor_get(v___x_3172_, 6);
v_messages_3180_ = lean_ctor_get(v___x_3172_, 7);
v_infoState_3181_ = lean_ctor_get(v___x_3172_, 8);
v_snapshotTasks_3182_ = lean_ctor_get(v___x_3172_, 9);
v_isSharedCheck_3210_ = !lean_is_exclusive(v___x_3172_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3184_ = v___x_3172_;
v_isShared_3185_ = v_isSharedCheck_3210_;
goto v_resetjp_3183_;
}
else
{
lean_inc(v_snapshotTasks_3182_);
lean_inc(v_infoState_3181_);
lean_inc(v_messages_3180_);
lean_inc(v_recordedDeps_3179_);
lean_inc(v_cache_3178_);
lean_inc(v_traceState_3173_);
lean_inc(v_auxDeclNGen_3177_);
lean_inc(v_ngen_3176_);
lean_inc(v_nextMacroScope_3175_);
lean_inc(v_env_3174_);
lean_dec(v___x_3172_);
v___x_3184_ = lean_box(0);
v_isShared_3185_ = v_isSharedCheck_3210_;
goto v_resetjp_3183_;
}
v_resetjp_3183_:
{
uint64_t v_tid_3186_; lean_object* v_traces_3187_; lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3209_; 
v_tid_3186_ = lean_ctor_get_uint64(v_traceState_3173_, sizeof(void*)*1);
v_traces_3187_ = lean_ctor_get(v_traceState_3173_, 0);
v_isSharedCheck_3209_ = !lean_is_exclusive(v_traceState_3173_);
if (v_isSharedCheck_3209_ == 0)
{
v___x_3189_ = v_traceState_3173_;
v_isShared_3190_ = v_isSharedCheck_3209_;
goto v_resetjp_3188_;
}
else
{
lean_inc(v_traces_3187_);
lean_dec(v_traceState_3173_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3209_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___x_3191_; lean_object* v___x_3192_; double v___x_3193_; uint8_t v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3202_; 
v___x_3191_ = lean_box(0);
v___x_3192_ = lean_box(0);
v___x_3193_ = lean_float_of_bits(0ULL);
v___x_3194_ = 0;
v___x_3195_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__0));
v___x_3196_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3196_, 0, v_cls_3162_);
lean_ctor_set(v___x_3196_, 1, v___x_3192_);
lean_ctor_set(v___x_3196_, 2, v___x_3195_);
lean_ctor_set_float(v___x_3196_, sizeof(void*)*3, v___x_3193_);
lean_ctor_set_float(v___x_3196_, sizeof(void*)*3 + 8, v___x_3193_);
lean_ctor_set_uint8(v___x_3196_, sizeof(void*)*3 + 16, v___x_3194_);
v___x_3197_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment_spec__0___redArg___closed__1));
v___x_3198_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3198_, 0, v___x_3196_);
lean_ctor_set(v___x_3198_, 1, v___y_3170_);
lean_ctor_set(v___x_3198_, 2, v___x_3197_);
lean_inc(v_ref_3169_);
v___x_3199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3199_, 0, v_ref_3169_);
lean_ctor_set(v___x_3199_, 1, v___x_3198_);
v___x_3200_ = l_Lean_PersistentArray_push___redArg(v_traces_3187_, v___x_3199_);
if (v_isShared_3190_ == 0)
{
lean_ctor_set(v___x_3189_, 0, v___x_3200_);
v___x_3202_ = v___x_3189_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v___x_3200_);
lean_ctor_set_uint64(v_reuseFailAlloc_3208_, sizeof(void*)*1, v_tid_3186_);
v___x_3202_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
lean_object* v___x_3204_; 
if (v_isShared_3185_ == 0)
{
lean_ctor_set(v___x_3184_, 4, v___x_3202_);
v___x_3204_ = v___x_3184_;
goto v_reusejp_3203_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v_env_3174_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v_nextMacroScope_3175_);
lean_ctor_set(v_reuseFailAlloc_3207_, 2, v_ngen_3176_);
lean_ctor_set(v_reuseFailAlloc_3207_, 3, v_auxDeclNGen_3177_);
lean_ctor_set(v_reuseFailAlloc_3207_, 4, v___x_3202_);
lean_ctor_set(v_reuseFailAlloc_3207_, 5, v_cache_3178_);
lean_ctor_set(v_reuseFailAlloc_3207_, 6, v_recordedDeps_3179_);
lean_ctor_set(v_reuseFailAlloc_3207_, 7, v_messages_3180_);
lean_ctor_set(v_reuseFailAlloc_3207_, 8, v_infoState_3181_);
lean_ctor_set(v_reuseFailAlloc_3207_, 9, v_snapshotTasks_3182_);
v___x_3204_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3203_;
}
v_reusejp_3203_:
{
lean_object* v___x_3205_; uint8_t v_tag_3206_; 
v___x_3205_ = lean_st_ref_put(v___y_3167_, v___x_3204_);
v_tag_3206_ = 0;
struct lean_results_1 _res = {v___x_3191_, v_tag_3206_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg___boxed(lean_object* v_cls_3211_, lean_object* v_msg_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_){
_start:
{
lean_object* v_res_3218_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v_cls_3211_, v_msg_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_);
v_res_3218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3218_, 0, _res.v0);
}
lean_dec(v___y_3216_);
lean_dec_ref(v___y_3215_);
lean_dec(v___y_3214_);
lean_dec_ref(v___y_3213_);
return v_res_3218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3219_, lean_object* v_vals_3220_, lean_object* v_k_3221_, lean_object* v_miss_3222_, size_t v_i_3223_){
_start:
{
size_t v___x_3224_; uint8_t v___x_3225_; 
v___x_3224_ = lean_array_size(v_keys_3219_);
v___x_3225_ = lean_usize_dec_lt(v_i_3223_, v___x_3224_);
if (v___x_3225_ == 0)
{
lean_inc(v_miss_3222_);
return v_miss_3222_;
}
else
{
lean_object* v_key_3226_; uint8_t v___x_3227_; 
v_key_3226_ = lean_array_uget_borrowed(v_keys_3219_, v_i_3223_);
v___x_3227_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_k_3221_, v_key_3226_);
if (v___x_3227_ == 0)
{
size_t v___x_3228_; size_t v___x_3229_; 
v___x_3228_ = ((size_t)1ULL);
v___x_3229_ = lean_usize_add(v_i_3223_, v___x_3228_);
v_i_3223_ = v___x_3229_;
goto _start;
}
else
{
lean_object* v___x_3231_; lean_object* v___x_3232_; 
v___x_3231_ = lean_array_uget_borrowed(v_vals_3220_, v_i_3223_);
lean_inc(v___x_3231_);
v___x_3232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3232_, 0, v___x_3231_);
return v___x_3232_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3233_, lean_object* v_vals_3234_, lean_object* v_k_3235_, lean_object* v_miss_3236_, lean_object* v_i_3237_){
_start:
{
size_t v_i_boxed_3238_; lean_object* v_res_3239_; 
v_i_boxed_3238_ = lean_unbox_usize(v_i_3237_);
lean_dec(v_i_3237_);
v_res_3239_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___redArg(v_keys_3233_, v_vals_3234_, v_k_3235_, v_miss_3236_, v_i_boxed_3238_);
lean_dec(v_miss_3236_);
lean_dec(v_k_3235_);
lean_dec_ref(v_vals_3234_);
lean_dec_ref(v_keys_3233_);
return v_res_3239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___redArg(lean_object* v_x_3240_, size_t v_x_3241_, lean_object* v_x_3242_){
_start:
{
if (lean_ptr_tag(v_x_3240_) == 0)
{
lean_object* v_es_3243_; lean_object* v___x_3244_; size_t v___x_3245_; size_t v___x_3246_; lean_object* v_j_3247_; lean_object* v___x_3248_; 
v_es_3243_ = lean_ctor_get(v_x_3240_, 0);
v___x_3244_ = lean_box(2);
v___x_3245_ = ((size_t)31ULL);
v___x_3246_ = lean_usize_land(v_x_3241_, v___x_3245_);
v_j_3247_ = lean_usize_to_nat(v___x_3246_);
v___x_3248_ = lean_array_get_borrowed(v___x_3244_, v_es_3243_, v_j_3247_);
lean_dec(v_j_3247_);
switch(lean_obj_tag(v___x_3248_))
{
case 0:
{
lean_object* v_key_3249_; lean_object* v_val_3250_; uint8_t v___x_3251_; 
v_key_3249_ = lean_ctor_get(v___x_3248_, 0);
v_val_3250_ = lean_ctor_get(v___x_3248_, 1);
v___x_3251_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_x_3242_, v_key_3249_);
if (v___x_3251_ == 0)
{
lean_object* v___x_3252_; 
v___x_3252_ = lean_box(0);
return v___x_3252_;
}
else
{
lean_object* v___x_3253_; 
lean_inc(v_val_3250_);
v___x_3253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3253_, 0, v_val_3250_);
return v___x_3253_;
}
}
case 1:
{
lean_object* v_node_3254_; size_t v___x_3255_; size_t v___x_3256_; 
v_node_3254_ = lean_ctor_get(v___x_3248_, 0);
v___x_3255_ = ((size_t)5ULL);
v___x_3256_ = lean_usize_shift_right(v_x_3241_, v___x_3255_);
v_x_3240_ = v_node_3254_;
v_x_3241_ = v___x_3256_;
goto _start;
}
case 2:
{
lean_object* v___x_3258_; 
v___x_3258_ = lean_box(0);
return v___x_3258_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3259_; lean_object* v_vs_3260_; lean_object* v___x_3261_; size_t v_i_3262_; lean_object* v___x_3263_; 
v_ks_3259_ = lean_ctor_get(v_x_3240_, 0);
v_vs_3260_ = lean_ctor_get(v_x_3240_, 1);
v___x_3261_ = lean_box(0);
v_i_3262_ = ((size_t)0ULL);
v___x_3263_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___redArg(v_ks_3259_, v_vs_3260_, v_x_3242_, v___x_3261_, v_i_3262_);
return v___x_3263_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___redArg___boxed(lean_object* v_x_3264_, lean_object* v_x_3265_, lean_object* v_x_3266_){
_start:
{
size_t v_x_44067__boxed_3267_; lean_object* v_res_3268_; 
v_x_44067__boxed_3267_ = lean_unbox_usize(v_x_3265_);
lean_dec(v_x_3265_);
v_res_3268_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___redArg(v_x_3264_, v_x_44067__boxed_3267_, v_x_3266_);
lean_dec(v_x_3266_);
lean_dec_ref(v_x_3264_);
return v_res_3268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___redArg(lean_object* v_x_3269_, lean_object* v_x_3270_){
_start:
{
uint64_t v___x_3271_; size_t v___x_3272_; lean_object* v___x_3273_; 
v___x_3271_ = l_Lean_Meta_Grind_Arith_Linear_instHashablePoly__lean_hash(v_x_3270_);
v___x_3272_ = lean_uint64_to_usize(v___x_3271_);
v___x_3273_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___redArg(v_x_3269_, v___x_3272_, v_x_3270_);
return v___x_3273_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___redArg___boxed(lean_object* v_x_3274_, lean_object* v_x_3275_){
_start:
{
lean_object* v_res_3276_; 
v_res_3276_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___redArg(v_x_3274_, v_x_3275_);
lean_dec(v_x_3275_);
lean_dec_ref(v_x_3274_);
return v_res_3276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___redArg(lean_object* v_a_3277_, lean_object* v_b_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_){
_start:
{
lean_object* v___y_3291_; uint8_t v___y_3292_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_);
v___y_3291_ = _res.v0;
v___y_3292_ = _res.v1;
}
if (v___y_3292_ == 0)
{
lean_object* v_type_3293_; lean_object* v_u_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; uint8_t v_tag_3301_; 
v_type_3293_ = lean_ctor_get(v___y_3291_, 2);
lean_inc_ref(v_type_3293_);
v_u_3294_ = lean_ctor_get(v___y_3291_, 3);
lean_inc(v_u_3294_);
lean_dec(v___y_3291_);
v___x_3295_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_throwUnexpected_spec__0_spec__0___closed__1));
v___x_3296_ = l_Lean_Level_succ___override(v_u_3294_);
v___x_3297_ = lean_box(0);
v___x_3298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3298_, 0, v___x_3296_);
lean_ctor_set(v___x_3298_, 1, v___x_3297_);
v___x_3299_ = l_Lean_mkConst(v___x_3295_, v___x_3298_);
v___x_3300_ = l_Lean_mkApp3(v___x_3299_, v_type_3293_, v_a_3277_, v_b_3278_);
v_tag_3301_ = 0;
struct lean_results_1 _res = {v___x_3300_, v_tag_3301_};
return _res;
}
else
{
uint8_t v_tag_3302_; 
lean_dec_ref(v_b_3278_);
lean_dec_ref(v_a_3277_);
v_tag_3302_ = 1;
struct lean_results_1 _res = {v___y_3291_, v_tag_3302_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___redArg___boxed(lean_object* v_a_3303_, lean_object* v_b_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_){
_start:
{
lean_object* v_res_3317_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___redArg(v_a_3303_, v_b_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_);
v_res_3317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3317_, 0, _res.v0);
}
lean_dec(v___y_3315_);
lean_dec_ref(v___y_3314_);
lean_dec(v___y_3313_);
lean_dec_ref(v___y_3312_);
lean_dec(v___y_3311_);
lean_dec_ref(v___y_3310_);
lean_dec(v___y_3309_);
lean_dec_ref(v___y_3308_);
lean_dec(v___y_3307_);
lean_dec(v___y_3306_);
lean_dec(v___y_3305_);
return v_res_3317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg(lean_object* v_k_3318_, lean_object* v_x_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; uint8_t v___x_3334_; 
v___x_3332_ = l_Lean_instInhabitedExpr;
v___x_3333_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0);
v___x_3334_ = lean_int_dec_eq(v_k_3318_, v___x_3333_);
if (v___x_3334_ == 0)
{
lean_object* v___y_3335_; uint8_t v___y_3336_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
v___y_3335_ = _res.v0;
v___y_3336_ = _res.v1;
}
if (v___y_3336_ == 0)
{
lean_object* v___y_3337_; uint8_t v___y_3338_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
v___y_3337_ = _res.v0;
v___y_3338_ = _res.v1;
}
if (v___y_3338_ == 0)
{
lean_object* v_vars_3339_; lean_object* v_zsmulFn_3340_; lean_object* v_size_3341_; lean_object* v___x_3342_; lean_object* v___y_3344_; uint8_t v___x_3347_; 
v_vars_3339_ = lean_ctor_get(v___y_3337_, 30);
lean_inc_ref(v_vars_3339_);
lean_dec(v___y_3337_);
v_zsmulFn_3340_ = lean_ctor_get(v___y_3335_, 23);
lean_inc_ref(v_zsmulFn_3340_);
lean_dec(v___y_3335_);
v_size_3341_ = lean_ctor_get(v_vars_3339_, 2);
v___x_3342_ = l_Lean_mkIntLit(v_k_3318_);
v___x_3347_ = lean_nat_dec_lt(v_x_3319_, v_size_3341_);
if (v___x_3347_ == 0)
{
lean_object* v___x_3348_; 
lean_dec_ref(v_vars_3339_);
v___x_3348_ = l_outOfBounds___redArg(v___x_3332_);
v___y_3344_ = v___x_3348_;
goto v___jp_3343_;
}
else
{
lean_object* v___x_3349_; 
v___x_3349_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3332_, v_vars_3339_, v_x_3319_);
lean_dec_ref(v_vars_3339_);
v___y_3344_ = v___x_3349_;
goto v___jp_3343_;
}
v___jp_3343_:
{
lean_object* v___x_3345_; uint8_t v_tag_3346_; 
v___x_3345_ = l_Lean_mkAppB(v_zsmulFn_3340_, v___x_3342_, v___y_3344_);
v_tag_3346_ = 0;
struct lean_results_1 _res = {v___x_3345_, v_tag_3346_};
return _res;
}
}
else
{
uint8_t v_tag_3350_; 
lean_dec(v___y_3335_);
v_tag_3350_ = 1;
struct lean_results_1 _res = {v___y_3337_, v_tag_3350_};
return _res;
}
}
else
{
uint8_t v_tag_3351_; 
v_tag_3351_ = 1;
struct lean_results_1 _res = {v___y_3335_, v_tag_3351_};
return _res;
}
}
else
{
lean_object* v___y_3352_; uint8_t v___y_3353_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
v___y_3352_ = _res.v0;
v___y_3353_ = _res.v1;
}
if (v___y_3353_ == 0)
{
lean_object* v_vars_3354_; lean_object* v_size_3355_; uint8_t v___x_3356_; 
v_vars_3354_ = lean_ctor_get(v___y_3352_, 30);
lean_inc_ref(v_vars_3354_);
lean_dec(v___y_3352_);
v_size_3355_ = lean_ctor_get(v_vars_3354_, 2);
v___x_3356_ = lean_nat_dec_lt(v_x_3319_, v_size_3355_);
if (v___x_3356_ == 0)
{
lean_object* v___x_3357_; uint8_t v_tag_3358_; 
lean_dec_ref(v_vars_3354_);
v___x_3357_ = l_outOfBounds___redArg(v___x_3332_);
v_tag_3358_ = 0;
struct lean_results_1 _res = {v___x_3357_, v_tag_3358_};
return _res;
}
else
{
lean_object* v___x_3359_; uint8_t v_tag_3360_; 
v___x_3359_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3332_, v_vars_3354_, v_x_3319_);
lean_dec_ref(v_vars_3354_);
v_tag_3360_ = 0;
struct lean_results_1 _res = {v___x_3359_, v_tag_3360_};
return _res;
}
}
else
{
uint8_t v_tag_3361_; 
v_tag_3361_ = 1;
struct lean_results_1 _res = {v___y_3352_, v_tag_3361_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_k_3362_, lean_object* v_x_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_){
_start:
{
lean_object* v_res_3376_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg(v_k_3362_, v_x_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_);
v_res_3376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3376_, 0, _res.v0);
}
lean_dec(v___y_3374_);
lean_dec_ref(v___y_3373_);
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec_ref(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v_x_3363_);
lean_dec(v_k_3362_);
return v_res_3376_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__5(lean_object* v_p_3377_, lean_object* v_acc_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_){
_start:
{
if (!lean_is_scalar(v_p_3377_))
{
lean_object* v_k_3393_; lean_object* v_v_3394_; lean_object* v_p_3395_; lean_object* v___y_3396_; uint8_t v___y_3397_; 
v_k_3393_ = lean_ctor_get(v_p_3377_, 0);
v_v_3394_ = lean_ctor_get(v_p_3377_, 1);
v_p_3395_ = lean_ctor_get(v_p_3377_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_);
v___y_3396_ = _res.v0;
v___y_3397_ = _res.v1;
}
if (v___y_3397_ == 0)
{
lean_object* v___y_3398_; uint8_t v___y_3399_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg(v_k_3393_, v_v_3394_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_);
v___y_3398_ = _res.v0;
v___y_3399_ = _res.v1;
}
if (v___y_3399_ == 0)
{
lean_object* v_addFn_3400_; lean_object* v___x_3401_; 
v_addFn_3400_ = lean_ctor_get(v___y_3396_, 22);
lean_inc_ref(v_addFn_3400_);
lean_dec(v___y_3396_);
v___x_3401_ = l_Lean_mkAppB(v_addFn_3400_, v_acc_3378_, v___y_3398_);
v_p_3377_ = v_p_3395_;
v_acc_3378_ = v___x_3401_;
goto _start;
}
else
{
lean_dec(v___y_3396_);
lean_dec_ref(v_acc_3378_);
struct lean_results_1 _res = {v___y_3398_, v___y_3399_};
return _res;
}
}
else
{
uint8_t v_tag_3404_; 
lean_dec_ref(v_acc_3378_);
v_tag_3404_ = 1;
struct lean_results_1 _res = {v___y_3396_, v_tag_3404_};
return _res;
}
}
else
{
uint8_t v_tag_3392_; 
v_tag_3392_ = 0;
struct lean_results_1 _res = {v_acc_3378_, v_tag_3392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__5___boxed(lean_object* v_p_3405_, lean_object* v_acc_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_){
_start:
{
lean_object* v_res_3420_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__5(v_p_3405_, v_acc_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
v_res_3420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3420_, 0, _res.v0);
}
lean_dec(v___y_3418_);
lean_dec_ref(v___y_3417_);
lean_dec(v___y_3416_);
lean_dec_ref(v___y_3415_);
lean_dec(v___y_3414_);
lean_dec_ref(v___y_3413_);
lean_dec(v___y_3412_);
lean_dec_ref(v___y_3411_);
lean_dec(v___y_3410_);
lean_dec(v___y_3409_);
lean_dec(v___y_3408_);
lean_dec(v___y_3407_);
lean_dec(v_p_3405_);
return v_res_3420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2(lean_object* v_p_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_){
_start:
{
if (!lean_is_scalar(v_p_3421_))
{
lean_object* v_k_3440_; lean_object* v_v_3441_; lean_object* v_p_3442_; lean_object* v___y_3443_; uint8_t v___y_3444_; 
v_k_3440_ = lean_ctor_get(v_p_3421_, 0);
v_v_3441_ = lean_ctor_get(v_p_3421_, 1);
v_p_3442_ = lean_ctor_get(v_p_3421_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg(v_k_3440_, v_v_3441_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_);
v___y_3443_ = _res.v0;
v___y_3444_ = _res.v1;
}
if (v___y_3444_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_go___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__5(v_p_3442_, v___y_3443_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_);
}
else
{
struct lean_results_1 _res = {v___y_3443_, v___y_3444_};
return _res;
}
}
else
{
lean_object* v___y_3435_; uint8_t v___y_3436_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_);
v___y_3435_ = _res.v0;
v___y_3436_ = _res.v1;
}
if (v___y_3436_ == 0)
{
lean_object* v_zero_3437_; uint8_t v_tag_3438_; 
v_zero_3437_ = lean_ctor_get(v___y_3435_, 17);
lean_inc_ref(v_zero_3437_);
lean_dec(v___y_3435_);
v_tag_3438_ = 0;
struct lean_results_1 _res = {v_zero_3437_, v_tag_3438_};
return _res;
}
else
{
uint8_t v_tag_3439_; 
v_tag_3439_ = 1;
struct lean_results_1 _res = {v___y_3435_, v_tag_3439_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2___boxed(lean_object* v_p_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_res_3461_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2(v_p_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_);
v_res_3461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3461_, 0, _res.v0);
}
lean_dec(v___y_3459_);
lean_dec_ref(v___y_3458_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec(v___y_3453_);
lean_dec_ref(v___y_3452_);
lean_dec(v___y_3451_);
lean_dec(v___y_3450_);
lean_dec(v___y_3449_);
lean_dec(v___y_3448_);
lean_dec(v_p_3447_);
return v_res_3461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1(lean_object* v_c_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_){
_start:
{
lean_object* v_p_3476_; lean_object* v___y_3477_; uint8_t v___y_3478_; 
v_p_3476_ = lean_ctor_get(v_c_3462_, 0);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2(v_p_3476_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_);
v___y_3477_ = _res.v0;
v___y_3478_ = _res.v1;
}
if (v___y_3478_ == 0)
{
lean_object* v___y_3479_; uint8_t v___y_3480_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_);
v___y_3479_ = _res.v0;
v___y_3480_ = _res.v1;
}
if (v___y_3480_ == 0)
{
lean_object* v_ofNatZero_3481_; lean_object* v___y_3482_; uint8_t v___y_3483_; 
v_ofNatZero_3481_ = lean_ctor_get(v___y_3479_, 18);
lean_inc_ref(v_ofNatZero_3481_);
lean_dec(v___y_3479_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___redArg(v___y_3477_, v_ofNatZero_3481_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_);
v___y_3482_ = _res.v0;
v___y_3483_ = _res.v1;
}
if (v___y_3483_ == 0)
{
lean_object* v___x_3484_; uint8_t v_tag_3485_; 
v___x_3484_ = l_Lean_mkNot(v___y_3482_);
v_tag_3485_ = 0;
struct lean_results_1 _res = {v___x_3484_, v_tag_3485_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3482_, v___y_3483_};
return _res;
}
}
else
{
uint8_t v_tag_3486_; 
lean_dec(v___y_3477_);
v_tag_3486_ = 1;
struct lean_results_1 _res = {v___y_3479_, v_tag_3486_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3477_, v___y_3478_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1___boxed(lean_object* v_c_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_){
_start:
{
lean_object* v_res_3501_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1(v_c_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_);
v_res_3501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3501_, 0, _res.v0);
}
lean_dec(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec(v___y_3497_);
lean_dec_ref(v___y_3496_);
lean_dec(v___y_3495_);
lean_dec_ref(v___y_3494_);
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec(v___y_3489_);
lean_dec(v___y_3488_);
lean_dec_ref(v_c_3487_);
return v_res_3501_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2(void){
_start:
{
lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3509_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1));
v___x_3510_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
v___x_3511_ = l_Lean_Name_append(v___x_3510_, v___x_3509_);
return v___x_3511_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__4(void){
_start:
{
lean_object* v___x_3513_; lean_object* v___x_3514_; 
v___x_3513_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__3));
v___x_3514_ = l_Lean_stringToMessageData(v___x_3513_);
return v___x_3514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split(lean_object* v_c_3515_, lean_object* v_a_3516_, lean_object* v_a_3517_, lean_object* v_a_3518_, lean_object* v_a_3519_, lean_object* v_a_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_, lean_object* v_a_3526_, lean_object* v_a_3527_){
_start:
{
lean_object* v_fvarId_3530_; lean_object* v___y_3536_; uint8_t v___y_3537_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_3517_, v_a_3518_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
v___y_3536_ = _res.v0;
v___y_3537_ = _res.v1;
}
if (v___y_3537_ == 0)
{
lean_object* v_diseqSplits_3538_; lean_object* v_p_3539_; lean_object* v___x_3540_; 
v_diseqSplits_3538_ = lean_ctor_get(v___y_3536_, 37);
lean_inc_ref(v_diseqSplits_3538_);
lean_dec(v___y_3536_);
v_p_3539_ = lean_ctor_get(v_c_3515_, 0);
v___x_3540_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___redArg(v_diseqSplits_3538_, v_p_3539_);
lean_dec_ref(v_diseqSplits_3538_);
if (lean_obj_tag(v___x_3540_) == 1)
{
lean_object* v_toCold_3541_; lean_object* v_options_3542_; uint8_t v_hasTrace_3543_; 
v_toCold_3541_ = lean_ctor_get(v_a_3526_, 0);
v_options_3542_ = lean_ctor_get(v_toCold_3541_, 2);
v_hasTrace_3543_ = lean_ctor_get_uint8(v_options_3542_, sizeof(void*)*1);
if (v_hasTrace_3543_ == 0)
{
lean_object* v_val_3544_; 
v_val_3544_ = lean_ctor_get(v___x_3540_, 0);
lean_inc(v_val_3544_);
lean_dec_ref_known(v___x_3540_, 1);
v_fvarId_3530_ = v_val_3544_;
goto v___jp_3529_;
}
else
{
lean_object* v_val_3545_; lean_object* v_inheritedTraceOptions_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; uint8_t v___x_3549_; 
v_val_3545_ = lean_ctor_get(v___x_3540_, 0);
lean_inc(v_val_3545_);
lean_dec_ref_known(v___x_3540_, 1);
v_inheritedTraceOptions_3546_ = lean_ctor_get(v_toCold_3541_, 11);
v___x_3547_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1));
v___x_3548_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2, &l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2);
v___x_3549_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3546_, v_options_3542_, v___x_3548_);
if (v___x_3549_ == 0)
{
v_fvarId_3530_ = v_val_3545_;
goto v___jp_3529_;
}
else
{
lean_object* v___y_3550_; uint8_t v___y_3551_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1(v_c_3515_, v_a_3516_, v_a_3517_, v_a_3518_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
v___y_3550_ = _res.v0;
v___y_3551_ = _res.v1;
}
if (v___y_3551_ == 0)
{
lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___y_3557_; uint8_t v___y_3558_; 
v___x_3552_ = l_Lean_MessageData_ofExpr(v___y_3550_);
v___x_3553_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__4, &l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__4);
v___x_3554_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3554_, 0, v___x_3552_);
lean_ctor_set(v___x_3554_, 1, v___x_3553_);
lean_inc(v_val_3545_);
v___x_3555_ = l_Lean_MessageData_ofName(v_val_3545_);
v___x_3556_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3556_, 0, v___x_3554_);
lean_ctor_set(v___x_3556_, 1, v___x_3555_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_3547_, v___x_3556_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
v___y_3557_ = _res.v0;
v___y_3558_ = _res.v1;
}
if (v___y_3558_ == 0)
{
lean_dec(v___y_3557_);
v_fvarId_3530_ = v_val_3545_;
goto v___jp_3529_;
}
else
{
uint8_t v_tag_3559_; 
lean_dec(v_val_3545_);
lean_dec_ref(v_c_3515_);
v_tag_3559_ = 1;
struct lean_results_1 _res = {v___y_3557_, v_tag_3559_};
return _res;
}
}
else
{
uint8_t v_tag_3560_; 
lean_dec(v_val_3545_);
lean_dec_ref(v_c_3515_);
v_tag_3560_ = 1;
struct lean_results_1 _res = {v___y_3550_, v_tag_3560_};
return _res;
}
}
}
}
else
{
lean_object* v___y_3561_; uint8_t v___y_3562_; 
lean_dec(v___x_3540_);
lean_inc_ref(v_c_3515_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_mkCase(v_c_3515_, v_a_3516_, v_a_3517_, v_a_3518_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
v___y_3561_ = _res.v0;
v___y_3562_ = _res.v1;
}
if (v___y_3562_ == 0)
{
lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v_toCold_3571_; lean_object* v_options_3572_; uint8_t v_hasTrace_3573_; 
v_toCold_3571_ = lean_ctor_get(v_a_3526_, 0);
v_options_3572_ = lean_ctor_get(v_toCold_3571_, 2);
v_hasTrace_3573_ = lean_ctor_get_uint8(v_options_3572_, sizeof(void*)*1);
if (v_hasTrace_3573_ == 0)
{
v___y_3564_ = v_a_3517_;
v___y_3565_ = v_a_3518_;
goto v___jp_3563_;
}
else
{
lean_object* v_inheritedTraceOptions_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; uint8_t v___x_3577_; 
v_inheritedTraceOptions_3574_ = lean_ctor_get(v_toCold_3571_, 11);
v___x_3575_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__1));
v___x_3576_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2, &l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___closed__2);
v___x_3577_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3574_, v_options_3572_, v___x_3576_);
if (v___x_3577_ == 0)
{
v___y_3564_ = v_a_3517_;
v___y_3565_ = v_a_3518_;
goto v___jp_3563_;
}
else
{
lean_object* v___y_3578_; uint8_t v___y_3579_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1(v_c_3515_, v_a_3516_, v_a_3517_, v_a_3518_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
v___y_3578_ = _res.v0;
v___y_3579_ = _res.v1;
}
if (v___y_3579_ == 0)
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___y_3585_; uint8_t v___y_3586_; 
v___x_3580_ = l_Lean_MessageData_ofExpr(v___y_3578_);
v___x_3581_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4);
v___x_3582_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3582_, 0, v___x_3580_);
lean_ctor_set(v___x_3582_, 1, v___x_3581_);
lean_inc(v___y_3561_);
v___x_3583_ = l_Lean_MessageData_ofName(v___y_3561_);
v___x_3584_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3584_, 0, v___x_3582_);
lean_ctor_set(v___x_3584_, 1, v___x_3583_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_3575_, v___x_3584_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
v___y_3585_ = _res.v0;
v___y_3586_ = _res.v1;
}
if (v___y_3586_ == 0)
{
lean_dec(v___y_3585_);
v___y_3564_ = v_a_3517_;
v___y_3565_ = v_a_3518_;
goto v___jp_3563_;
}
else
{
uint8_t v_tag_3587_; 
lean_dec(v___y_3561_);
lean_dec_ref(v_c_3515_);
v_tag_3587_ = 1;
struct lean_results_1 _res = {v___y_3585_, v_tag_3587_};
return _res;
}
}
else
{
uint8_t v_tag_3588_; 
lean_dec(v___y_3561_);
lean_dec_ref(v_c_3515_);
v_tag_3588_ = 1;
struct lean_results_1 _res = {v___y_3578_, v_tag_3588_};
return _res;
}
}
}
v___jp_3563_:
{
lean_object* v___f_3566_; lean_object* v___x_3567_; lean_object* v___y_3568_; uint8_t v___y_3569_; 
lean_inc(v___y_3561_);
lean_inc(v_p_3539_);
lean_inc(v___y_3564_);
v___f_3566_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3566_, 0, v___y_3564_);
lean_closure_set(v___f_3566_, 1, v_p_3539_);
lean_closure_set(v___f_3566_, 2, v___y_3561_);
v___x_3567_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3567_, v___f_3566_, v___y_3565_);
v___y_3568_ = _res.v0;
v___y_3569_ = _res.v1;
}
if (v___y_3569_ == 0)
{
lean_dec(v___y_3568_);
v_fvarId_3530_ = v___y_3561_;
goto v___jp_3529_;
}
else
{
uint8_t v_tag_3570_; 
lean_dec(v___y_3561_);
lean_dec_ref(v_c_3515_);
v_tag_3570_ = 1;
struct lean_results_1 _res = {v___y_3568_, v_tag_3570_};
return _res;
}
}
}
else
{
uint8_t v_tag_3589_; 
lean_dec_ref(v_c_3515_);
v_tag_3589_ = 1;
struct lean_results_1 _res = {v___y_3561_, v_tag_3589_};
return _res;
}
}
}
else
{
uint8_t v_tag_3590_; 
lean_dec_ref(v_c_3515_);
v_tag_3590_ = 1;
struct lean_results_1 _res = {v___y_3536_, v_tag_3590_};
return _res;
}
v___jp_3529_:
{
lean_object* v_p_3531_; uint8_t v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; uint8_t v_tag_3535_; 
v_p_3531_ = lean_ctor_get(v_c_3515_, 0);
lean_inc(v_p_3531_);
lean_dec_ref(v_c_3515_);
v___x_3532_ = 1;
v___x_3533_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_3533_, 0, v_fvarId_3530_);
v___x_3534_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3534_, 0, v_p_3531_);
lean_ctor_set(v___x_3534_, 1, v___x_3533_);
lean_ctor_set_uint8(v___x_3534_, sizeof(void*)*2, v___x_3532_);
v_tag_3535_ = 0;
struct lean_results_1 _res = {v___x_3534_, v_tag_3535_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split___boxed(lean_object* v_c_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_){
_start:
{
lean_object* v_res_3605_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split(v_c_3591_, v_a_3592_, v_a_3593_, v_a_3594_, v_a_3595_, v_a_3596_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_, v_a_3603_);
v_res_3605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3605_, 0, _res.v0);
}
lean_dec(v_a_3603_);
lean_dec_ref(v_a_3602_);
lean_dec(v_a_3601_);
lean_dec_ref(v_a_3600_);
lean_dec(v_a_3599_);
lean_dec_ref(v_a_3598_);
lean_dec(v_a_3597_);
lean_dec_ref(v_a_3596_);
lean_dec(v_a_3595_);
lean_dec(v_a_3594_);
lean_dec(v_a_3593_);
lean_dec(v_a_3592_);
return v_res_3605_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0(lean_object* v_00_u03b2_3606_, lean_object* v_x_3607_, lean_object* v_x_3608_){
_start:
{
lean_object* v___x_3609_; 
v___x_3609_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___redArg(v_x_3607_, v_x_3608_);
return v___x_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0___boxed(lean_object* v_00_u03b2_3610_, lean_object* v_x_3611_, lean_object* v_x_3612_){
_start:
{
lean_object* v_res_3613_; 
v_res_3613_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0(v_00_u03b2_3610_, v_x_3611_, v_x_3612_);
lean_dec(v_x_3612_);
lean_dec_ref(v_x_3611_);
return v_res_3613_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3(lean_object* v_a_3614_, lean_object* v_b_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___redArg(v_a_3614_, v_b_3615_, v___y_3617_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3___boxed(lean_object* v_a_3631_, lean_object* v_b_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_){
_start:
{
lean_object* v_res_3646_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_mkEq___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__3(v_a_3631_, v_b_3632_, v___y_3633_, v___y_3634_, v___y_3635_, v___y_3636_, v___y_3637_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_);
v_res_3646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3646_, 0, _res.v0);
}
lean_dec(v___y_3644_);
lean_dec_ref(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec(v___y_3640_);
lean_dec_ref(v___y_3639_);
lean_dec(v___y_3638_);
lean_dec_ref(v___y_3637_);
lean_dec(v___y_3636_);
lean_dec(v___y_3635_);
lean_dec(v___y_3634_);
lean_dec(v___y_3633_);
return v_res_3646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2(lean_object* v_cls_3647_, lean_object* v_msg_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v_cls_3647_, v_msg_3648_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___boxed(lean_object* v_cls_3664_, lean_object* v_msg_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_){
_start:
{
lean_object* v_res_3679_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2(v_cls_3664_, v_msg_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_);
v_res_3679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3679_, 0, _res.v0);
}
lean_dec(v___y_3677_);
lean_dec_ref(v___y_3676_);
lean_dec(v___y_3675_);
lean_dec_ref(v___y_3674_);
lean_dec(v___y_3673_);
lean_dec_ref(v___y_3672_);
lean_dec(v___y_3671_);
lean_dec_ref(v___y_3670_);
lean_dec(v___y_3669_);
lean_dec(v___y_3668_);
lean_dec(v___y_3667_);
lean_dec(v___y_3666_);
return v_res_3679_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3(lean_object* v_00_u03b2_3680_, lean_object* v_x_3681_, lean_object* v_x_3682_, lean_object* v_x_3683_){
_start:
{
lean_object* v___x_3684_; 
v___x_3684_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3___redArg(v_x_3681_, v_x_3682_, v_x_3683_);
return v___x_3684_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0(lean_object* v_00_u03b2_3685_, lean_object* v_x_3686_, size_t v_x_3687_, lean_object* v_x_3688_){
_start:
{
lean_object* v___x_3689_; 
v___x_3689_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___redArg(v_x_3686_, v_x_3687_, v_x_3688_);
return v___x_3689_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3690_, lean_object* v_x_3691_, lean_object* v_x_3692_, lean_object* v_x_3693_){
_start:
{
size_t v_x_44793__boxed_3694_; lean_object* v_res_3695_; 
v_x_44793__boxed_3694_ = lean_unbox_usize(v_x_3692_);
lean_dec(v_x_3692_);
v_res_3695_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0(v_00_u03b2_3690_, v_x_3691_, v_x_44793__boxed_3694_, v_x_3693_);
lean_dec(v_x_3693_);
lean_dec_ref(v_x_3691_);
return v_res_3695_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4(lean_object* v_k_3696_, lean_object* v_x_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___redArg(v_k_3696_, v_x_3697_, v___y_3699_, v___y_3700_, v___y_3701_, v___y_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4___boxed(lean_object* v_k_3713_, lean_object* v_x_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_){
_start:
{
lean_object* v_res_3728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2_spec__4(v_k_3713_, v_x_3714_, v___y_3715_, v___y_3716_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_);
v_res_3728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3728_, 0, _res.v0);
}
lean_dec(v___y_3726_);
lean_dec_ref(v___y_3725_);
lean_dec(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec(v___y_3720_);
lean_dec_ref(v___y_3719_);
lean_dec(v___y_3718_);
lean_dec(v___y_3717_);
lean_dec(v___y_3716_);
lean_dec(v___y_3715_);
lean_dec(v_x_3714_);
lean_dec(v_k_3713_);
return v_res_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6(lean_object* v_00_u03b2_3729_, lean_object* v_x_3730_, size_t v_x_3731_, size_t v_x_3732_, lean_object* v_x_3733_, lean_object* v_x_3734_){
_start:
{
lean_object* v___x_3735_; 
v___x_3735_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___redArg(v_x_3730_, v_x_3731_, v_x_3732_, v_x_3733_, v_x_3734_);
return v___x_3735_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6___boxed(lean_object* v_00_u03b2_3736_, lean_object* v_x_3737_, lean_object* v_x_3738_, lean_object* v_x_3739_, lean_object* v_x_3740_, lean_object* v_x_3741_){
_start:
{
size_t v_x_44849__boxed_3742_; size_t v_x_44850__boxed_3743_; lean_object* v_res_3744_; 
v_x_44849__boxed_3742_ = lean_unbox_usize(v_x_3738_);
lean_dec(v_x_3738_);
v_x_44850__boxed_3743_ = lean_unbox_usize(v_x_3739_);
lean_dec(v_x_3739_);
v_res_3744_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6(v_00_u03b2_3736_, v_x_3737_, v_x_44849__boxed_3742_, v_x_44850__boxed_3743_, v_x_3740_, v_x_3741_);
return v_res_3744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3745_, lean_object* v_keys_3746_, lean_object* v_vals_3747_, lean_object* v_heq_3748_, lean_object* v_k_3749_, lean_object* v_miss_3750_, size_t v_i_3751_){
_start:
{
lean_object* v___x_3752_; 
v___x_3752_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___redArg(v_keys_3746_, v_vals_3747_, v_k_3749_, v_miss_3750_, v_i_3751_);
return v___x_3752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3753_, lean_object* v_keys_3754_, lean_object* v_vals_3755_, lean_object* v_heq_3756_, lean_object* v_k_3757_, lean_object* v_miss_3758_, lean_object* v_i_3759_){
_start:
{
size_t v_i_boxed_3760_; lean_object* v_res_3761_; 
v_i_boxed_3760_ = lean_unbox_usize(v_i_3759_);
lean_dec(v_i_3759_);
v_res_3761_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__0_spec__0_spec__1(v_00_u03b2_3753_, v_keys_3754_, v_vals_3755_, v_heq_3756_, v_k_3757_, v_miss_3758_, v_i_boxed_3760_);
lean_dec(v_miss_3758_);
lean_dec(v_k_3757_);
lean_dec_ref(v_vals_3755_);
lean_dec_ref(v_keys_3754_);
return v_res_3761_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_3762_, lean_object* v_n_3763_, lean_object* v_k_3764_, lean_object* v_v_3765_){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10___redArg(v_n_3763_, v_k_3764_, v_v_3765_);
return v___x_3766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11(lean_object* v_00_u03b2_3767_, size_t v_depth_3768_, lean_object* v_keys_3769_, lean_object* v_vals_3770_, lean_object* v_heq_3771_, lean_object* v_i_3772_, lean_object* v_entries_3773_){
_start:
{
lean_object* v___x_3774_; 
v___x_3774_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___redArg(v_depth_3768_, v_keys_3769_, v_vals_3770_, v_i_3772_, v_entries_3773_);
return v___x_3774_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11___boxed(lean_object* v_00_u03b2_3775_, lean_object* v_depth_3776_, lean_object* v_keys_3777_, lean_object* v_vals_3778_, lean_object* v_heq_3779_, lean_object* v_i_3780_, lean_object* v_entries_3781_){
_start:
{
size_t v_depth_boxed_3782_; lean_object* v_res_3783_; 
v_depth_boxed_3782_ = lean_unbox_usize(v_depth_3776_);
lean_dec(v_depth_3776_);
v_res_3783_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__11(v_00_u03b2_3775_, v_depth_boxed_3782_, v_keys_3777_, v_vals_3778_, v_heq_3779_, v_i_3780_, v_entries_3781_);
lean_dec_ref(v_vals_3778_);
lean_dec_ref(v_keys_3777_);
return v_res_3783_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10_spec__11(lean_object* v_00_u03b2_3784_, lean_object* v_x_3785_, lean_object* v_x_3786_, lean_object* v_x_3787_, lean_object* v_x_3788_){
_start:
{
lean_object* v___x_3789_; 
v___x_3789_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__3_spec__6_spec__10_spec__11___redArg(v_x_3785_, v_x_3786_, v_x_3787_, v_x_3788_);
return v___x_3789_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0(void){
_start:
{
lean_object* v___x_3790_; lean_object* v___x_3791_; 
v___x_3790_ = lean_unsigned_to_nat(0u);
v___x_3791_ = lean_nat_to_int(v___x_3790_);
return v___x_3791_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1(void){
_start:
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
v___x_3792_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Grind_Linarith_Poly_denoteExpr_denoteTerm___at___00Lean_Grind_Linarith_Poly_denoteExpr___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__2_spec__5___closed__0);
v___x_3793_ = lean_int_neg(v___x_3792_);
return v___x_3793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict(lean_object* v_c_u2081_3794_, lean_object* v_c_3795_, lean_object* v_a_3796_, lean_object* v_a_3797_, lean_object* v_a_3798_, lean_object* v_a_3799_, lean_object* v_a_3800_, lean_object* v_a_3801_, lean_object* v_a_3802_, lean_object* v_a_3803_, lean_object* v_a_3804_, lean_object* v_a_3805_, lean_object* v_a_3806_, lean_object* v_a_3807_){
_start:
{
lean_object* v___y_3810_; lean_object* v_p_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; uint8_t v___x_3819_; 
v_p_3816_ = lean_ctor_get(v_c_3795_, 0);
v___x_3817_ = l_Lean_Grind_Linarith_Poly_leadCoeff(v_p_3816_);
v___x_3818_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0);
v___x_3819_ = lean_int_dec_lt(v___x_3817_, v___x_3818_);
lean_dec(v___x_3817_);
if (v___x_3819_ == 0)
{
v___y_3810_ = v_c_3795_;
goto v___jp_3809_;
}
else
{
lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; 
v___x_3820_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1);
lean_inc(v_p_3816_);
v___x_3821_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3816_, v___x_3820_);
v___x_3822_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3822_, 0, v_c_3795_);
v___x_3823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3823_, 0, v___x_3821_);
lean_ctor_set(v___x_3823_, 1, v___x_3822_);
v___y_3810_ = v___x_3823_;
goto v___jp_3809_;
}
v___jp_3809_:
{
lean_object* v___y_3811_; uint8_t v___y_3812_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split(v___y_3810_, v_a_3796_, v_a_3797_, v_a_3798_, v_a_3799_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_, v_a_3804_, v_a_3805_, v_a_3806_, v_a_3807_);
v___y_3811_ = _res.v0;
v___y_3812_ = _res.v1;
}
if (v___y_3812_ == 0)
{
return l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict(v_c_u2081_3794_, v___y_3811_, v_a_3797_, v_a_3798_, v_a_3799_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_, v_a_3804_, v_a_3805_, v_a_3806_, v_a_3807_);
}
else
{
uint8_t v_tag_3815_; 
lean_dec_ref(v_c_u2081_3794_);
v_tag_3815_ = 1;
struct lean_results_1 _res = {v___y_3811_, v_tag_3815_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___boxed(lean_object* v_c_u2081_3824_, lean_object* v_c_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_){
_start:
{
lean_object* v_res_3839_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict(v_c_u2081_3824_, v_c_3825_, v_a_3826_, v_a_3827_, v_a_3828_, v_a_3829_, v_a_3830_, v_a_3831_, v_a_3832_, v_a_3833_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_);
v_res_3839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3839_, 0, _res.v0);
}
lean_dec(v_a_3837_);
lean_dec_ref(v_a_3836_);
lean_dec(v_a_3835_);
lean_dec_ref(v_a_3834_);
lean_dec(v_a_3833_);
lean_dec_ref(v_a_3832_);
lean_dec(v_a_3831_);
lean_dec_ref(v_a_3830_);
lean_dec(v_a_3829_);
lean_dec(v_a_3828_);
lean_dec(v_a_3827_);
lean_dec(v_a_3826_);
return v_res_3839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___lam__0(lean_object* v_a_3840_, lean_object* v_a_3841_, lean_object* v_s_3842_){
_start:
{
lean_object* v_structs_3843_; lean_object* v_typeIdOf_3844_; lean_object* v_exprToStructId_3845_; lean_object* v_exprToStructIdEntries_3846_; lean_object* v_forbiddenNatModules_3847_; lean_object* v_natStructs_3848_; lean_object* v_natTypeIdOf_3849_; lean_object* v_exprToNatStructId_3850_; lean_object* v___x_3851_; uint8_t v___x_3852_; 
v_structs_3843_ = lean_ctor_get(v_s_3842_, 0);
v_typeIdOf_3844_ = lean_ctor_get(v_s_3842_, 1);
v_exprToStructId_3845_ = lean_ctor_get(v_s_3842_, 2);
v_exprToStructIdEntries_3846_ = lean_ctor_get(v_s_3842_, 3);
v_forbiddenNatModules_3847_ = lean_ctor_get(v_s_3842_, 4);
v_natStructs_3848_ = lean_ctor_get(v_s_3842_, 5);
v_natTypeIdOf_3849_ = lean_ctor_get(v_s_3842_, 6);
v_exprToNatStructId_3850_ = lean_ctor_get(v_s_3842_, 7);
v___x_3851_ = lean_array_get_size(v_structs_3843_);
v___x_3852_ = lean_nat_dec_lt(v_a_3840_, v___x_3851_);
if (v___x_3852_ == 0)
{
lean_dec_ref(v_a_3841_);
return v_s_3842_;
}
else
{
lean_object* v___x_3854_; uint8_t v_isShared_3855_; uint8_t v_isSharedCheck_3914_; 
lean_inc_ref(v_exprToNatStructId_3850_);
lean_inc_ref(v_natTypeIdOf_3849_);
lean_inc_ref(v_natStructs_3848_);
lean_inc_ref(v_forbiddenNatModules_3847_);
lean_inc_ref(v_exprToStructIdEntries_3846_);
lean_inc_ref(v_exprToStructId_3845_);
lean_inc_ref(v_typeIdOf_3844_);
lean_inc_ref(v_structs_3843_);
v_isSharedCheck_3914_ = !lean_is_exclusive(v_s_3842_);
if (v_isSharedCheck_3914_ == 0)
{
lean_object* v_unused_3915_; lean_object* v_unused_3916_; lean_object* v_unused_3917_; lean_object* v_unused_3918_; lean_object* v_unused_3919_; lean_object* v_unused_3920_; lean_object* v_unused_3921_; lean_object* v_unused_3922_; 
v_unused_3915_ = lean_ctor_get(v_s_3842_, 7);
lean_dec(v_unused_3915_);
v_unused_3916_ = lean_ctor_get(v_s_3842_, 6);
lean_dec(v_unused_3916_);
v_unused_3917_ = lean_ctor_get(v_s_3842_, 5);
lean_dec(v_unused_3917_);
v_unused_3918_ = lean_ctor_get(v_s_3842_, 4);
lean_dec(v_unused_3918_);
v_unused_3919_ = lean_ctor_get(v_s_3842_, 3);
lean_dec(v_unused_3919_);
v_unused_3920_ = lean_ctor_get(v_s_3842_, 2);
lean_dec(v_unused_3920_);
v_unused_3921_ = lean_ctor_get(v_s_3842_, 1);
lean_dec(v_unused_3921_);
v_unused_3922_ = lean_ctor_get(v_s_3842_, 0);
lean_dec(v_unused_3922_);
v___x_3854_ = v_s_3842_;
v_isShared_3855_ = v_isSharedCheck_3914_;
goto v_resetjp_3853_;
}
else
{
lean_dec(v_s_3842_);
v___x_3854_ = lean_box(0);
v_isShared_3855_ = v_isSharedCheck_3914_;
goto v_resetjp_3853_;
}
v_resetjp_3853_:
{
lean_object* v_v_3856_; lean_object* v_id_3857_; lean_object* v_ringId_x3f_3858_; lean_object* v_type_3859_; lean_object* v_u_3860_; lean_object* v_intModuleInst_3861_; lean_object* v_leInst_x3f_3862_; lean_object* v_ltInst_x3f_3863_; lean_object* v_lawfulOrderLTInst_x3f_3864_; lean_object* v_isPreorderInst_x3f_3865_; lean_object* v_orderedAddInst_x3f_3866_; lean_object* v_isLinearInst_x3f_3867_; lean_object* v_noNatDivInst_x3f_3868_; lean_object* v_ringInst_x3f_3869_; lean_object* v_commRingInst_x3f_3870_; lean_object* v_orderedRingInst_x3f_3871_; lean_object* v_fieldInst_x3f_3872_; lean_object* v_charInst_x3f_3873_; lean_object* v_zero_3874_; lean_object* v_ofNatZero_3875_; lean_object* v_one_x3f_3876_; lean_object* v_leFn_x3f_3877_; lean_object* v_ltFn_x3f_3878_; lean_object* v_addFn_3879_; lean_object* v_zsmulFn_3880_; lean_object* v_nsmulFn_3881_; lean_object* v_zsmulFn_x3f_3882_; lean_object* v_nsmulFn_x3f_3883_; lean_object* v_homomulFn_x3f_3884_; lean_object* v_subFn_3885_; lean_object* v_negFn_3886_; lean_object* v_vars_3887_; lean_object* v_varMap_3888_; lean_object* v_lowers_3889_; lean_object* v_uppers_3890_; lean_object* v_diseqs_3891_; lean_object* v_assignment_3892_; uint8_t v_caseSplits_3893_; lean_object* v_conflict_x3f_3894_; lean_object* v_diseqSplits_3895_; lean_object* v_elimEqs_3896_; lean_object* v_elimStack_3897_; lean_object* v_occurs_3898_; lean_object* v_ignored_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3913_; 
v_v_3856_ = lean_array_fget(v_structs_3843_, v_a_3840_);
v_id_3857_ = lean_ctor_get(v_v_3856_, 0);
v_ringId_x3f_3858_ = lean_ctor_get(v_v_3856_, 1);
v_type_3859_ = lean_ctor_get(v_v_3856_, 2);
v_u_3860_ = lean_ctor_get(v_v_3856_, 3);
v_intModuleInst_3861_ = lean_ctor_get(v_v_3856_, 4);
v_leInst_x3f_3862_ = lean_ctor_get(v_v_3856_, 5);
v_ltInst_x3f_3863_ = lean_ctor_get(v_v_3856_, 6);
v_lawfulOrderLTInst_x3f_3864_ = lean_ctor_get(v_v_3856_, 7);
v_isPreorderInst_x3f_3865_ = lean_ctor_get(v_v_3856_, 8);
v_orderedAddInst_x3f_3866_ = lean_ctor_get(v_v_3856_, 9);
v_isLinearInst_x3f_3867_ = lean_ctor_get(v_v_3856_, 10);
v_noNatDivInst_x3f_3868_ = lean_ctor_get(v_v_3856_, 11);
v_ringInst_x3f_3869_ = lean_ctor_get(v_v_3856_, 12);
v_commRingInst_x3f_3870_ = lean_ctor_get(v_v_3856_, 13);
v_orderedRingInst_x3f_3871_ = lean_ctor_get(v_v_3856_, 14);
v_fieldInst_x3f_3872_ = lean_ctor_get(v_v_3856_, 15);
v_charInst_x3f_3873_ = lean_ctor_get(v_v_3856_, 16);
v_zero_3874_ = lean_ctor_get(v_v_3856_, 17);
v_ofNatZero_3875_ = lean_ctor_get(v_v_3856_, 18);
v_one_x3f_3876_ = lean_ctor_get(v_v_3856_, 19);
v_leFn_x3f_3877_ = lean_ctor_get(v_v_3856_, 20);
v_ltFn_x3f_3878_ = lean_ctor_get(v_v_3856_, 21);
v_addFn_3879_ = lean_ctor_get(v_v_3856_, 22);
v_zsmulFn_3880_ = lean_ctor_get(v_v_3856_, 23);
v_nsmulFn_3881_ = lean_ctor_get(v_v_3856_, 24);
v_zsmulFn_x3f_3882_ = lean_ctor_get(v_v_3856_, 25);
v_nsmulFn_x3f_3883_ = lean_ctor_get(v_v_3856_, 26);
v_homomulFn_x3f_3884_ = lean_ctor_get(v_v_3856_, 27);
v_subFn_3885_ = lean_ctor_get(v_v_3856_, 28);
v_negFn_3886_ = lean_ctor_get(v_v_3856_, 29);
v_vars_3887_ = lean_ctor_get(v_v_3856_, 30);
v_varMap_3888_ = lean_ctor_get(v_v_3856_, 31);
v_lowers_3889_ = lean_ctor_get(v_v_3856_, 32);
v_uppers_3890_ = lean_ctor_get(v_v_3856_, 33);
v_diseqs_3891_ = lean_ctor_get(v_v_3856_, 34);
v_assignment_3892_ = lean_ctor_get(v_v_3856_, 35);
v_caseSplits_3893_ = lean_ctor_get_uint8(v_v_3856_, sizeof(void*)*42);
v_conflict_x3f_3894_ = lean_ctor_get(v_v_3856_, 36);
v_diseqSplits_3895_ = lean_ctor_get(v_v_3856_, 37);
v_elimEqs_3896_ = lean_ctor_get(v_v_3856_, 38);
v_elimStack_3897_ = lean_ctor_get(v_v_3856_, 39);
v_occurs_3898_ = lean_ctor_get(v_v_3856_, 40);
v_ignored_3899_ = lean_ctor_get(v_v_3856_, 41);
v_isSharedCheck_3913_ = !lean_is_exclusive(v_v_3856_);
if (v_isSharedCheck_3913_ == 0)
{
v___x_3901_ = v_v_3856_;
v_isShared_3902_ = v_isSharedCheck_3913_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_ignored_3899_);
lean_inc(v_occurs_3898_);
lean_inc(v_elimStack_3897_);
lean_inc(v_elimEqs_3896_);
lean_inc(v_diseqSplits_3895_);
lean_inc(v_conflict_x3f_3894_);
lean_inc(v_assignment_3892_);
lean_inc(v_diseqs_3891_);
lean_inc(v_uppers_3890_);
lean_inc(v_lowers_3889_);
lean_inc(v_varMap_3888_);
lean_inc(v_vars_3887_);
lean_inc(v_negFn_3886_);
lean_inc(v_subFn_3885_);
lean_inc(v_homomulFn_x3f_3884_);
lean_inc(v_nsmulFn_x3f_3883_);
lean_inc(v_zsmulFn_x3f_3882_);
lean_inc(v_nsmulFn_3881_);
lean_inc(v_zsmulFn_3880_);
lean_inc(v_addFn_3879_);
lean_inc(v_ltFn_x3f_3878_);
lean_inc(v_leFn_x3f_3877_);
lean_inc(v_one_x3f_3876_);
lean_inc(v_ofNatZero_3875_);
lean_inc(v_zero_3874_);
lean_inc(v_charInst_x3f_3873_);
lean_inc(v_fieldInst_x3f_3872_);
lean_inc(v_orderedRingInst_x3f_3871_);
lean_inc(v_commRingInst_x3f_3870_);
lean_inc(v_ringInst_x3f_3869_);
lean_inc(v_noNatDivInst_x3f_3868_);
lean_inc(v_isLinearInst_x3f_3867_);
lean_inc(v_orderedAddInst_x3f_3866_);
lean_inc(v_isPreorderInst_x3f_3865_);
lean_inc(v_lawfulOrderLTInst_x3f_3864_);
lean_inc(v_ltInst_x3f_3863_);
lean_inc(v_leInst_x3f_3862_);
lean_inc(v_intModuleInst_3861_);
lean_inc(v_u_3860_);
lean_inc(v_type_3859_);
lean_inc(v_ringId_x3f_3858_);
lean_inc(v_id_3857_);
lean_dec(v_v_3856_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3913_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3903_; lean_object* v_xs_x27_3904_; lean_object* v___x_3905_; lean_object* v___x_3907_; 
v___x_3903_ = lean_box(0);
v_xs_x27_3904_ = lean_array_fset(v_structs_3843_, v_a_3840_, v___x_3903_);
v___x_3905_ = l_Lean_PersistentArray_push___redArg(v_ignored_3899_, v_a_3841_);
if (v_isShared_3902_ == 0)
{
lean_ctor_set(v___x_3901_, 41, v___x_3905_);
v___x_3907_ = v___x_3901_;
goto v_reusejp_3906_;
}
else
{
lean_object* v_reuseFailAlloc_3912_; 
v_reuseFailAlloc_3912_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_3912_, 0, v_id_3857_);
lean_ctor_set(v_reuseFailAlloc_3912_, 1, v_ringId_x3f_3858_);
lean_ctor_set(v_reuseFailAlloc_3912_, 2, v_type_3859_);
lean_ctor_set(v_reuseFailAlloc_3912_, 3, v_u_3860_);
lean_ctor_set(v_reuseFailAlloc_3912_, 4, v_intModuleInst_3861_);
lean_ctor_set(v_reuseFailAlloc_3912_, 5, v_leInst_x3f_3862_);
lean_ctor_set(v_reuseFailAlloc_3912_, 6, v_ltInst_x3f_3863_);
lean_ctor_set(v_reuseFailAlloc_3912_, 7, v_lawfulOrderLTInst_x3f_3864_);
lean_ctor_set(v_reuseFailAlloc_3912_, 8, v_isPreorderInst_x3f_3865_);
lean_ctor_set(v_reuseFailAlloc_3912_, 9, v_orderedAddInst_x3f_3866_);
lean_ctor_set(v_reuseFailAlloc_3912_, 10, v_isLinearInst_x3f_3867_);
lean_ctor_set(v_reuseFailAlloc_3912_, 11, v_noNatDivInst_x3f_3868_);
lean_ctor_set(v_reuseFailAlloc_3912_, 12, v_ringInst_x3f_3869_);
lean_ctor_set(v_reuseFailAlloc_3912_, 13, v_commRingInst_x3f_3870_);
lean_ctor_set(v_reuseFailAlloc_3912_, 14, v_orderedRingInst_x3f_3871_);
lean_ctor_set(v_reuseFailAlloc_3912_, 15, v_fieldInst_x3f_3872_);
lean_ctor_set(v_reuseFailAlloc_3912_, 16, v_charInst_x3f_3873_);
lean_ctor_set(v_reuseFailAlloc_3912_, 17, v_zero_3874_);
lean_ctor_set(v_reuseFailAlloc_3912_, 18, v_ofNatZero_3875_);
lean_ctor_set(v_reuseFailAlloc_3912_, 19, v_one_x3f_3876_);
lean_ctor_set(v_reuseFailAlloc_3912_, 20, v_leFn_x3f_3877_);
lean_ctor_set(v_reuseFailAlloc_3912_, 21, v_ltFn_x3f_3878_);
lean_ctor_set(v_reuseFailAlloc_3912_, 22, v_addFn_3879_);
lean_ctor_set(v_reuseFailAlloc_3912_, 23, v_zsmulFn_3880_);
lean_ctor_set(v_reuseFailAlloc_3912_, 24, v_nsmulFn_3881_);
lean_ctor_set(v_reuseFailAlloc_3912_, 25, v_zsmulFn_x3f_3882_);
lean_ctor_set(v_reuseFailAlloc_3912_, 26, v_nsmulFn_x3f_3883_);
lean_ctor_set(v_reuseFailAlloc_3912_, 27, v_homomulFn_x3f_3884_);
lean_ctor_set(v_reuseFailAlloc_3912_, 28, v_subFn_3885_);
lean_ctor_set(v_reuseFailAlloc_3912_, 29, v_negFn_3886_);
lean_ctor_set(v_reuseFailAlloc_3912_, 30, v_vars_3887_);
lean_ctor_set(v_reuseFailAlloc_3912_, 31, v_varMap_3888_);
lean_ctor_set(v_reuseFailAlloc_3912_, 32, v_lowers_3889_);
lean_ctor_set(v_reuseFailAlloc_3912_, 33, v_uppers_3890_);
lean_ctor_set(v_reuseFailAlloc_3912_, 34, v_diseqs_3891_);
lean_ctor_set(v_reuseFailAlloc_3912_, 35, v_assignment_3892_);
lean_ctor_set(v_reuseFailAlloc_3912_, 36, v_conflict_x3f_3894_);
lean_ctor_set(v_reuseFailAlloc_3912_, 37, v_diseqSplits_3895_);
lean_ctor_set(v_reuseFailAlloc_3912_, 38, v_elimEqs_3896_);
lean_ctor_set(v_reuseFailAlloc_3912_, 39, v_elimStack_3897_);
lean_ctor_set(v_reuseFailAlloc_3912_, 40, v_occurs_3898_);
lean_ctor_set(v_reuseFailAlloc_3912_, 41, v___x_3905_);
lean_ctor_set_uint8(v_reuseFailAlloc_3912_, sizeof(void*)*42, v_caseSplits_3893_);
v___x_3907_ = v_reuseFailAlloc_3912_;
goto v_reusejp_3906_;
}
v_reusejp_3906_:
{
lean_object* v___x_3908_; lean_object* v___x_3910_; 
v___x_3908_ = lean_array_fset(v_xs_x27_3904_, v_a_3840_, v___x_3907_);
if (v_isShared_3855_ == 0)
{
lean_ctor_set(v___x_3854_, 0, v___x_3908_);
v___x_3910_ = v___x_3854_;
goto v_reusejp_3909_;
}
else
{
lean_object* v_reuseFailAlloc_3911_; 
v_reuseFailAlloc_3911_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3911_, 0, v___x_3908_);
lean_ctor_set(v_reuseFailAlloc_3911_, 1, v_typeIdOf_3844_);
lean_ctor_set(v_reuseFailAlloc_3911_, 2, v_exprToStructId_3845_);
lean_ctor_set(v_reuseFailAlloc_3911_, 3, v_exprToStructIdEntries_3846_);
lean_ctor_set(v_reuseFailAlloc_3911_, 4, v_forbiddenNatModules_3847_);
lean_ctor_set(v_reuseFailAlloc_3911_, 5, v_natStructs_3848_);
lean_ctor_set(v_reuseFailAlloc_3911_, 6, v_natTypeIdOf_3849_);
lean_ctor_set(v_reuseFailAlloc_3911_, 7, v_exprToNatStructId_3850_);
v___x_3910_ = v_reuseFailAlloc_3911_;
goto v_reusejp_3909_;
}
v_reusejp_3909_:
{
return v___x_3910_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___lam__0___boxed(lean_object* v_a_3923_, lean_object* v_a_3924_, lean_object* v_s_3925_){
_start:
{
lean_object* v_res_3926_; 
v_res_3926_ = l_Lean_Meta_Grind_Arith_Linear_processVar___lam__0(v_a_3923_, v_a_3924_, v_s_3925_);
lean_dec(v_a_3923_);
return v_res_3926_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(size_t v_sz_3927_, size_t v_i_3928_, lean_object* v_bs_3929_){
_start:
{
uint8_t v___x_3930_; 
v___x_3930_ = lean_usize_dec_lt(v_i_3928_, v_sz_3927_);
if (v___x_3930_ == 0)
{
return v_bs_3929_;
}
else
{
lean_object* v_v_3931_; lean_object* v_fst_3932_; lean_object* v___x_3933_; lean_object* v_bs_x27_3934_; size_t v___x_3935_; size_t v___x_3936_; lean_object* v___x_3937_; 
v_v_3931_ = lean_array_uget_borrowed(v_bs_3929_, v_i_3928_);
v_fst_3932_ = lean_ctor_get(v_v_3931_, 0);
lean_inc(v_fst_3932_);
v___x_3933_ = lean_unsigned_to_nat(0u);
v_bs_x27_3934_ = lean_array_uset(v_bs_3929_, v_i_3928_, v___x_3933_);
v___x_3935_ = ((size_t)1ULL);
v___x_3936_ = lean_usize_add(v_i_3928_, v___x_3935_);
v___x_3937_ = lean_array_uset(v_bs_x27_3934_, v_i_3928_, v_fst_3932_);
v_i_3928_ = v___x_3936_;
v_bs_3929_ = v___x_3937_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0___boxed(lean_object* v_sz_3939_, lean_object* v_i_3940_, lean_object* v_bs_3941_){
_start:
{
size_t v_sz_boxed_3942_; size_t v_i_boxed_3943_; lean_object* v_res_3944_; 
v_sz_boxed_3942_ = lean_unbox_usize(v_sz_3939_);
lean_dec(v_sz_3939_);
v_i_boxed_3943_ = lean_unbox_usize(v_i_3940_);
lean_dec(v_i_3940_);
v_res_3944_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(v_sz_boxed_3942_, v_i_boxed_3943_, v_bs_3941_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(lean_object* v_a_3945_, lean_object* v_a_3946_){
_start:
{
if (!lean_is_scalar(v_a_3945_))
{
lean_object* v_head_3948_; lean_object* v_tail_3949_; lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3971_; 
v_head_3948_ = lean_ctor_get(v_a_3945_, 0);
v_tail_3949_ = lean_ctor_get(v_a_3945_, 1);
v_isSharedCheck_3971_ = !lean_is_exclusive(v_a_3945_);
if (v_isSharedCheck_3971_ == 0)
{
v___x_3951_ = v_a_3945_;
v_isShared_3952_ = v_isSharedCheck_3971_;
goto v_resetjp_3950_;
}
else
{
lean_inc(v_tail_3949_);
lean_inc(v_head_3948_);
lean_dec(v_a_3945_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3971_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___y_3954_; lean_object* v_num_3961_; lean_object* v_den_3962_; lean_object* v___x_3963_; uint8_t v___x_3964_; 
v_num_3961_ = lean_ctor_get(v_head_3948_, 0);
lean_inc(v_num_3961_);
v_den_3962_ = lean_ctor_get(v_head_3948_, 1);
lean_inc(v_den_3962_);
lean_dec(v_head_3948_);
v___x_3963_ = lean_unsigned_to_nat(1u);
v___x_3964_ = lean_nat_dec_eq(v_den_3962_, v___x_3963_);
if (v___x_3964_ == 0)
{
lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; 
v___x_3965_ = l_Int_repr(v_num_3961_);
lean_dec(v_num_3961_);
v___x_3966_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_3967_ = lean_string_append(v___x_3965_, v___x_3966_);
v___x_3968_ = l_Nat_reprFast(v_den_3962_);
lean_dec(v_den_3962_);
v___x_3969_ = lean_string_append(v___x_3967_, v___x_3968_);
lean_dec_ref(v___x_3968_);
v___y_3954_ = v___x_3969_;
goto v___jp_3953_;
}
else
{
lean_object* v___x_3970_; 
lean_dec(v_den_3962_);
v___x_3970_ = l_Int_repr(v_num_3961_);
lean_dec(v_num_3961_);
v___y_3954_ = v___x_3970_;
goto v___jp_3953_;
}
v___jp_3953_:
{
lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3958_; 
v___x_3955_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3955_, 0, v___y_3954_);
v___x_3956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3956_, 0, v___x_3955_);
if (v_isShared_3952_ == 0)
{
lean_ctor_set(v___x_3951_, 1, v_a_3946_);
lean_ctor_set(v___x_3951_, 0, v___x_3956_);
v___x_3958_ = v___x_3951_;
goto v_reusejp_3957_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v___x_3956_);
lean_ctor_set(v_reuseFailAlloc_3960_, 1, v_a_3946_);
v___x_3958_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3957_;
}
v_reusejp_3957_:
{
v_a_3945_ = v_tail_3949_;
v_a_3946_ = v___x_3958_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3947_; 
v___x_3947_ = l_List_reverse___redArg(v_a_3946_);
return v___x_3947_;
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1(void){
_start:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; 
v___x_3973_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__0));
v___x_3974_ = l_Lean_stringToMessageData(v___x_3973_);
return v___x_3974_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2(void){
_start:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; 
v___x_3975_ = lean_unsigned_to_nat(0u);
v___x_3976_ = l_Nat_cast___at___00Lean_Meta_Grind_Arith_Linear_geAvoiding_spec__0(v___x_3975_);
return v___x_3976_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4(void){
_start:
{
lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; 
v___x_3982_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___x_3983_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
v___x_3984_ = l_Lean_Name_append(v___x_3983_, v___x_3982_);
return v___x_3984_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6(void){
_start:
{
lean_object* v___x_3986_; lean_object* v___x_3987_; 
v___x_3986_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__5));
v___x_3987_ = l_Lean_stringToMessageData(v___x_3986_);
return v___x_3987_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8(void){
_start:
{
lean_object* v___x_3989_; lean_object* v___x_3990_; 
v___x_3989_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__7));
v___x_3990_ = l_Lean_stringToMessageData(v___x_3989_);
return v___x_3990_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10(void){
_start:
{
lean_object* v___x_3992_; lean_object* v___x_3993_; 
v___x_3992_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__9));
v___x_3993_ = l_Lean_stringToMessageData(v___x_3992_);
return v___x_3993_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__12(void){
_start:
{
lean_object* v___x_3995_; lean_object* v___x_3996_; 
v___x_3995_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__11));
v___x_3996_ = l_Lean_stringToMessageData(v___x_3995_);
return v___x_3996_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14(void){
_start:
{
lean_object* v___x_3998_; lean_object* v___x_3999_; 
v___x_3998_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__13));
v___x_3999_ = l_Lean_stringToMessageData(v___x_3998_);
return v___x_3999_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_processVar(lean_object* v_x_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_){
_start:
{
lean_object* v___y_4014_; uint8_t v___y_4015_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getBestLower_x3f(v_x_4000_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4014_ = _res.v0;
v___y_4015_ = _res.v1;
}
if (v___y_4015_ == 0)
{
lean_object* v___y_4016_; uint8_t v___y_4017_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getBestUpper_x3f(v_x_4000_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4016_ = _res.v0;
v___y_4017_ = _res.v1;
}
if (v___y_4017_ == 0)
{
lean_object* v___y_4018_; uint8_t v___y_4019_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getDiseqValues(v_x_4000_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4018_ = _res.v0;
v___y_4019_ = _res.v1;
}
if (v___y_4019_ == 0)
{
lean_object* v___y_4021_; lean_object* v___y_4022_; lean_object* v___y_4023_; lean_object* v___y_4024_; 
if (!lean_is_scalar(v___y_4014_))
{
lean_object* v_val_4169_; lean_object* v___x_4171_; uint8_t v_isShared_4172_; uint8_t v_isSharedCheck_4473_; 
v_val_4169_ = lean_ctor_get(v___y_4014_, 0);
v_isSharedCheck_4473_ = !lean_is_exclusive(v___y_4014_);
if (v_isSharedCheck_4473_ == 0)
{
v___x_4171_ = v___y_4014_;
v_isShared_4172_ = v_isSharedCheck_4473_;
goto v_resetjp_4170_;
}
else
{
lean_inc(v_val_4169_);
lean_dec(v___y_4014_);
v___x_4171_ = lean_box(0);
v_isShared_4172_ = v_isSharedCheck_4473_;
goto v_resetjp_4170_;
}
v_resetjp_4170_:
{
lean_object* v_fst_4173_; lean_object* v_snd_4174_; lean_object* v___x_4176_; uint8_t v_isShared_4177_; uint8_t v_isSharedCheck_4472_; 
v_fst_4173_ = lean_ctor_get(v_val_4169_, 0);
v_snd_4174_ = lean_ctor_get(v_val_4169_, 1);
v_isSharedCheck_4472_ = !lean_is_exclusive(v_val_4169_);
if (v_isSharedCheck_4472_ == 0)
{
v___x_4176_ = v_val_4169_;
v_isShared_4177_ = v_isSharedCheck_4472_;
goto v_resetjp_4175_;
}
else
{
lean_inc(v_snd_4174_);
lean_inc(v_fst_4173_);
lean_dec(v_val_4169_);
v___x_4176_ = lean_box(0);
v_isShared_4177_ = v_isSharedCheck_4472_;
goto v_resetjp_4175_;
}
v_resetjp_4175_:
{
lean_object* v___y_4179_; lean_object* v___y_4180_; lean_object* v___y_4181_; lean_object* v___y_4207_; lean_object* v___y_4238_; lean_object* v___y_4239_; lean_object* v___y_4240_; 
if (!lean_is_scalar(v___y_4016_))
{
lean_object* v_val_4330_; lean_object* v___x_4332_; uint8_t v_isShared_4333_; uint8_t v_isSharedCheck_4471_; 
v_val_4330_ = lean_ctor_get(v___y_4016_, 0);
v_isSharedCheck_4471_ = !lean_is_exclusive(v___y_4016_);
if (v_isSharedCheck_4471_ == 0)
{
v___x_4332_ = v___y_4016_;
v_isShared_4333_ = v_isSharedCheck_4471_;
goto v_resetjp_4331_;
}
else
{
lean_inc(v_val_4330_);
lean_dec(v___y_4016_);
v___x_4332_ = lean_box(0);
v_isShared_4333_ = v_isSharedCheck_4471_;
goto v_resetjp_4331_;
}
v_resetjp_4331_:
{
lean_object* v_fst_4334_; lean_object* v_snd_4335_; lean_object* v___x_4337_; uint8_t v_isShared_4338_; uint8_t v_isSharedCheck_4470_; 
v_fst_4334_ = lean_ctor_get(v_val_4330_, 0);
v_snd_4335_ = lean_ctor_get(v_val_4330_, 1);
v_isSharedCheck_4470_ = !lean_is_exclusive(v_val_4330_);
if (v_isSharedCheck_4470_ == 0)
{
v___x_4337_ = v_val_4330_;
v_isShared_4338_ = v_isSharedCheck_4470_;
goto v_resetjp_4336_;
}
else
{
lean_inc(v_snd_4335_);
lean_inc(v_fst_4334_);
lean_dec(v_val_4330_);
v___x_4337_ = lean_box(0);
v_isShared_4338_ = v_isSharedCheck_4470_;
goto v_resetjp_4336_;
}
v_resetjp_4336_:
{
lean_object* v___y_4340_; lean_object* v___y_4341_; lean_object* v___y_4342_; lean_object* v___y_4343_; lean_object* v___y_4370_; lean_object* v___y_4371_; lean_object* v___y_4372_; lean_object* v___y_4373_; lean_object* v___y_4396_; uint8_t v___x_4460_; 
lean_inc(v_fst_4173_);
lean_inc(v_fst_4334_);
v___x_4460_ = l_Rat_blt(v_fst_4334_, v_fst_4173_);
if (v___x_4460_ == 0)
{
uint8_t v___x_4461_; 
v___x_4461_ = l_instDecidableEqRat_decEq(v_fst_4173_, v_fst_4334_);
if (v___x_4461_ == 0)
{
goto v___jp_4419_;
}
else
{
uint8_t v_strict_4462_; 
v_strict_4462_ = lean_ctor_get_uint8(v_snd_4174_, sizeof(void*)*2);
if (v_strict_4462_ == 0)
{
uint8_t v_strict_4463_; 
v_strict_4463_ = lean_ctor_get_uint8(v_snd_4335_, sizeof(void*)*2);
if (v_strict_4463_ == 0)
{
goto v___jp_4419_;
}
else
{
lean_del_object(v___x_4337_);
lean_dec(v_fst_4334_);
lean_del_object(v___x_4332_);
lean_del_object(v___x_4176_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
return l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict(v_snd_4174_, v_snd_4335_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
}
else
{
lean_del_object(v___x_4337_);
lean_dec(v_fst_4334_);
lean_del_object(v___x_4332_);
lean_del_object(v___x_4176_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
return l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict(v_snd_4174_, v_snd_4335_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
}
}
else
{
lean_del_object(v___x_4337_);
lean_dec(v_fst_4334_);
lean_del_object(v___x_4332_);
lean_del_object(v___x_4176_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
return l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict(v_snd_4174_, v_snd_4335_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
v___jp_4339_:
{
lean_object* v_num_4344_; lean_object* v_den_4345_; lean_object* v___x_4347_; uint8_t v_isShared_4348_; uint8_t v_isSharedCheck_4368_; 
v_num_4344_ = lean_ctor_get(v_fst_4334_, 0);
v_den_4345_ = lean_ctor_get(v_fst_4334_, 1);
v_isSharedCheck_4368_ = !lean_is_exclusive(v_fst_4334_);
if (v_isSharedCheck_4368_ == 0)
{
v___x_4347_ = v_fst_4334_;
v_isShared_4348_ = v_isSharedCheck_4368_;
goto v_resetjp_4346_;
}
else
{
lean_inc(v_den_4345_);
lean_inc(v_num_4344_);
lean_dec(v_fst_4334_);
v___x_4347_ = lean_box(0);
v_isShared_4348_ = v_isSharedCheck_4368_;
goto v_resetjp_4346_;
}
v_resetjp_4346_:
{
lean_object* v___x_4350_; 
if (v_isShared_4333_ == 0)
{
lean_ctor_set_tag(v___x_4332_, 3);
lean_ctor_set(v___x_4332_, 0, v___y_4343_);
v___x_4350_ = v___x_4332_;
goto v_reusejp_4349_;
}
else
{
lean_object* v_reuseFailAlloc_4367_; 
v_reuseFailAlloc_4367_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4367_, 0, v___y_4343_);
v___x_4350_ = v_reuseFailAlloc_4367_;
goto v_reusejp_4349_;
}
v_reusejp_4349_:
{
lean_object* v___x_4351_; lean_object* v___x_4353_; 
v___x_4351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4351_, 0, v___x_4350_);
if (v_isShared_4348_ == 0)
{
lean_ctor_set_tag(v___x_4347_, 8);
lean_ctor_set(v___x_4347_, 1, v___x_4351_);
lean_ctor_set(v___x_4347_, 0, v___y_4341_);
v___x_4353_ = v___x_4347_;
goto v_reusejp_4352_;
}
else
{
lean_object* v_reuseFailAlloc_4366_; 
v_reuseFailAlloc_4366_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4366_, 0, v___y_4341_);
lean_ctor_set(v_reuseFailAlloc_4366_, 1, v___x_4351_);
v___x_4353_ = v_reuseFailAlloc_4366_;
goto v_reusejp_4352_;
}
v_reusejp_4352_:
{
lean_object* v___x_4354_; lean_object* v___x_4356_; 
v___x_4354_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8);
if (v_isShared_4338_ == 0)
{
lean_ctor_set_tag(v___x_4337_, 8);
lean_ctor_set(v___x_4337_, 1, v___x_4354_);
lean_ctor_set(v___x_4337_, 0, v___x_4353_);
v___x_4356_ = v___x_4337_;
goto v_reusejp_4355_;
}
else
{
lean_object* v_reuseFailAlloc_4365_; 
v_reuseFailAlloc_4365_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4365_, 0, v___x_4353_);
lean_ctor_set(v_reuseFailAlloc_4365_, 1, v___x_4354_);
v___x_4356_ = v_reuseFailAlloc_4365_;
goto v_reusejp_4355_;
}
v_reusejp_4355_:
{
lean_object* v___x_4357_; uint8_t v___x_4358_; 
v___x_4357_ = lean_unsigned_to_nat(1u);
v___x_4358_ = lean_nat_dec_eq(v_den_4345_, v___x_4357_);
if (v___x_4358_ == 0)
{
lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; 
v___x_4359_ = l_Int_repr(v_num_4344_);
lean_dec(v_num_4344_);
v___x_4360_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4361_ = lean_string_append(v___x_4359_, v___x_4360_);
v___x_4362_ = l_Nat_reprFast(v_den_4345_);
lean_dec(v_den_4345_);
v___x_4363_ = lean_string_append(v___x_4361_, v___x_4362_);
lean_dec_ref(v___x_4362_);
v___y_4021_ = v___x_4356_;
v___y_4022_ = v___y_4340_;
v___y_4023_ = v___y_4342_;
v___y_4024_ = v___x_4363_;
goto v___jp_4020_;
}
else
{
lean_object* v___x_4364_; 
lean_dec(v_den_4345_);
v___x_4364_ = l_Int_repr(v_num_4344_);
lean_dec(v_num_4344_);
v___y_4021_ = v___x_4356_;
v___y_4022_ = v___y_4340_;
v___y_4023_ = v___y_4342_;
v___y_4024_ = v___x_4364_;
goto v___jp_4020_;
}
}
}
}
}
}
v___jp_4369_:
{
lean_object* v_num_4374_; lean_object* v_den_4375_; lean_object* v___x_4377_; uint8_t v_isShared_4378_; uint8_t v_isSharedCheck_4394_; 
v_num_4374_ = lean_ctor_get(v_fst_4173_, 0);
v_den_4375_ = lean_ctor_get(v_fst_4173_, 1);
v_isSharedCheck_4394_ = !lean_is_exclusive(v_fst_4173_);
if (v_isSharedCheck_4394_ == 0)
{
v___x_4377_ = v_fst_4173_;
v_isShared_4378_ = v_isSharedCheck_4394_;
goto v_resetjp_4376_;
}
else
{
lean_inc(v_den_4375_);
lean_inc(v_num_4374_);
lean_dec(v_fst_4173_);
v___x_4377_ = lean_box(0);
v_isShared_4378_ = v_isSharedCheck_4394_;
goto v_resetjp_4376_;
}
v_resetjp_4376_:
{
lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4382_; 
v___x_4379_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4379_, 0, v___y_4373_);
v___x_4380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4380_, 0, v___x_4379_);
lean_inc_ref(v___y_4370_);
if (v_isShared_4378_ == 0)
{
lean_ctor_set_tag(v___x_4377_, 8);
lean_ctor_set(v___x_4377_, 1, v___x_4380_);
lean_ctor_set(v___x_4377_, 0, v___y_4370_);
v___x_4382_ = v___x_4377_;
goto v_reusejp_4381_;
}
else
{
lean_object* v_reuseFailAlloc_4393_; 
v_reuseFailAlloc_4393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4393_, 0, v___y_4370_);
lean_ctor_set(v_reuseFailAlloc_4393_, 1, v___x_4380_);
v___x_4382_ = v_reuseFailAlloc_4393_;
goto v_reusejp_4381_;
}
v_reusejp_4381_:
{
lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; uint8_t v___x_4386_; 
v___x_4383_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14);
v___x_4384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4384_, 0, v___x_4382_);
lean_ctor_set(v___x_4384_, 1, v___x_4383_);
v___x_4385_ = lean_unsigned_to_nat(1u);
v___x_4386_ = lean_nat_dec_eq(v_den_4375_, v___x_4385_);
if (v___x_4386_ == 0)
{
lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; 
v___x_4387_ = l_Int_repr(v_num_4374_);
lean_dec(v_num_4374_);
v___x_4388_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4389_ = lean_string_append(v___x_4387_, v___x_4388_);
v___x_4390_ = l_Nat_reprFast(v_den_4375_);
lean_dec(v_den_4375_);
v___x_4391_ = lean_string_append(v___x_4389_, v___x_4390_);
lean_dec_ref(v___x_4390_);
v___y_4340_ = v___y_4371_;
v___y_4341_ = v___x_4384_;
v___y_4342_ = v___y_4372_;
v___y_4343_ = v___x_4391_;
goto v___jp_4339_;
}
else
{
lean_object* v___x_4392_; 
lean_dec(v_den_4375_);
v___x_4392_ = l_Int_repr(v_num_4374_);
lean_dec(v_num_4374_);
v___y_4340_ = v___y_4371_;
v___y_4341_ = v___x_4384_;
v___y_4342_ = v___y_4372_;
v___y_4343_ = v___x_4392_;
goto v___jp_4339_;
}
}
}
}
v___jp_4395_:
{
lean_object* v_toCold_4397_; lean_object* v_options_4398_; uint8_t v_hasTrace_4399_; 
v_toCold_4397_ = lean_ctor_get(v_a_4011_, 0);
v_options_4398_ = lean_ctor_get(v_toCold_4397_, 2);
v_hasTrace_4399_ = lean_ctor_get_uint8(v_options_4398_, sizeof(void*)*1);
if (v_hasTrace_4399_ == 0)
{
lean_del_object(v___x_4337_);
lean_dec(v_fst_4334_);
lean_del_object(v___x_4332_);
lean_dec(v_fst_4173_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___y_4396_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_inheritedTraceOptions_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; uint8_t v___x_4405_; 
v_inheritedTraceOptions_4402_ = lean_ctor_get(v_toCold_4397_, 11);
v___x_4403_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___x_4404_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4);
v___x_4405_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4402_, v_options_4398_, v___x_4404_);
if (v___x_4405_ == 0)
{
lean_del_object(v___x_4337_);
lean_dec(v_fst_4334_);
lean_del_object(v___x_4332_);
lean_dec(v_fst_4173_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___y_4396_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_num_4408_; lean_object* v_den_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; uint8_t v___x_4412_; 
v_num_4408_ = lean_ctor_get(v___y_4396_, 0);
v_den_4409_ = lean_ctor_get(v___y_4396_, 1);
v___x_4410_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6);
v___x_4411_ = lean_unsigned_to_nat(1u);
v___x_4412_ = lean_nat_dec_eq(v_den_4409_, v___x_4411_);
if (v___x_4412_ == 0)
{
lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
v___x_4413_ = l_Int_repr(v_num_4408_);
v___x_4414_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4415_ = lean_string_append(v___x_4413_, v___x_4414_);
v___x_4416_ = l_Nat_reprFast(v_den_4409_);
v___x_4417_ = lean_string_append(v___x_4415_, v___x_4416_);
lean_dec_ref(v___x_4416_);
v___y_4370_ = v___x_4410_;
v___y_4371_ = v___y_4396_;
v___y_4372_ = v___x_4403_;
v___y_4373_ = v___x_4417_;
goto v___jp_4369_;
}
else
{
lean_object* v___x_4418_; 
v___x_4418_ = l_Int_repr(v_num_4408_);
v___y_4370_ = v___x_4410_;
v___y_4371_ = v___y_4396_;
v___y_4372_ = v___x_4403_;
v___y_4373_ = v___x_4418_;
goto v___jp_4369_;
}
}
}
}
v___jp_4419_:
{
uint8_t v___x_4420_; 
v___x_4420_ = l_instDecidableEqRat_decEq(v_fst_4173_, v_fst_4334_);
if (v___x_4420_ == 0)
{
uint8_t v_strict_4421_; uint8_t v_strict_4422_; lean_object* v___x_4423_; 
lean_del_object(v___x_4176_);
lean_del_object(v___x_4171_);
v_strict_4421_ = lean_ctor_get_uint8(v_snd_4174_, sizeof(void*)*2);
lean_dec(v_snd_4174_);
v_strict_4422_ = lean_ctor_get_uint8(v_snd_4335_, sizeof(void*)*2);
lean_dec(v_snd_4335_);
lean_inc(v_fst_4334_);
lean_inc(v_fst_4173_);
v___x_4423_ = l_Lean_Meta_Grind_Arith_Linear_findInt_x3f(v_fst_4173_, v_strict_4421_, v_fst_4334_, v_strict_4422_, v___y_4018_);
if (lean_obj_tag(v___x_4423_) == 1)
{
lean_object* v_val_4424_; 
v_val_4424_ = lean_ctor_get(v___x_4423_, 0);
lean_inc(v_val_4424_);
lean_dec_ref_known(v___x_4423_, 1);
v___y_4396_ = v_val_4424_;
goto v___jp_4395_;
}
else
{
lean_object* v___x_4425_; 
lean_dec(v___x_4423_);
lean_inc(v_fst_4334_);
lean_inc(v_fst_4173_);
v___x_4425_ = l_Lean_Meta_Grind_Arith_Linear_findRat(v_fst_4173_, v_fst_4334_, v___y_4018_);
v___y_4396_ = v___x_4425_;
goto v___jp_4395_;
}
}
else
{
lean_object* v___x_4426_; 
lean_del_object(v___x_4337_);
lean_dec(v_snd_4335_);
lean_dec(v_fst_4334_);
lean_del_object(v___x_4332_);
v___x_4426_ = l_Lean_Meta_Grind_Arith_Linear_findDiseq_x3f(v_fst_4173_, v___y_4018_);
if (lean_obj_tag(v___x_4426_) == 1)
{
lean_object* v_val_4427_; lean_object* v___y_4428_; uint8_t v___y_4429_; 
v_val_4427_ = lean_ctor_get(v___x_4426_, 0);
lean_inc(v_val_4427_);
lean_dec_ref_known(v___x_4426_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4428_ = _res.v0;
v___y_4429_ = _res.v1;
}
if (v___y_4429_ == 0)
{
uint8_t v___x_4430_; 
v___x_4430_ = lean_unbox(v___y_4428_);
lean_dec(v___y_4428_);
if (v___x_4430_ == 0)
{
lean_dec(v_snd_4174_);
v___y_4207_ = v_val_4427_;
goto v___jp_4206_;
}
else
{
lean_object* v___y_4431_; uint8_t v___y_4432_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4431_ = _res.v0;
v___y_4432_ = _res.v1;
}
if (v___y_4432_ == 0)
{
uint8_t v___x_4433_; 
v___x_4433_ = lean_unbox(v___y_4431_);
lean_dec(v___y_4431_);
if (v___x_4433_ == 0)
{
lean_dec(v_snd_4174_);
v___y_4207_ = v_val_4427_;
goto v___jp_4206_;
}
else
{
lean_del_object(v___x_4176_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
return l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict(v_snd_4174_, v_val_4427_, v_a_4001_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
}
else
{
uint8_t v_tag_4436_; 
lean_dec(v_val_4427_);
lean_del_object(v___x_4176_);
lean_dec(v_snd_4174_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
v_tag_4436_ = 1;
struct lean_results_1 _res = {v___y_4431_, v_tag_4436_};
return _res;
}
}
}
else
{
uint8_t v_tag_4437_; 
lean_dec(v_val_4427_);
lean_del_object(v___x_4176_);
lean_dec(v_snd_4174_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
v_tag_4437_ = 1;
struct lean_results_1 _res = {v___y_4428_, v_tag_4437_};
return _res;
}
}
else
{
lean_object* v_toCold_4438_; lean_object* v_options_4439_; uint8_t v_hasTrace_4440_; 
lean_dec(v___x_4426_);
lean_del_object(v___x_4176_);
lean_dec(v_snd_4174_);
lean_del_object(v___x_4171_);
v_toCold_4438_ = lean_ctor_get(v_a_4011_, 0);
v_options_4439_ = lean_ctor_get(v_toCold_4438_, 2);
v_hasTrace_4440_ = lean_ctor_get_uint8(v_options_4439_, sizeof(void*)*1);
if (v_hasTrace_4440_ == 0)
{
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v_fst_4173_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_inheritedTraceOptions_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; uint8_t v___x_4446_; 
v_inheritedTraceOptions_4443_ = lean_ctor_get(v_toCold_4438_, 11);
v___x_4444_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___x_4445_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4);
v___x_4446_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4443_, v_options_4439_, v___x_4445_);
if (v___x_4446_ == 0)
{
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v_fst_4173_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_num_4449_; lean_object* v_den_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; uint8_t v___x_4453_; 
v_num_4449_ = lean_ctor_get(v_fst_4173_, 0);
v_den_4450_ = lean_ctor_get(v_fst_4173_, 1);
v___x_4451_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6);
v___x_4452_ = lean_unsigned_to_nat(1u);
v___x_4453_ = lean_nat_dec_eq(v_den_4450_, v___x_4452_);
if (v___x_4453_ == 0)
{
lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; 
v___x_4454_ = l_Int_repr(v_num_4449_);
v___x_4455_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4456_ = lean_string_append(v___x_4454_, v___x_4455_);
v___x_4457_ = l_Nat_reprFast(v_den_4450_);
v___x_4458_ = lean_string_append(v___x_4456_, v___x_4457_);
lean_dec_ref(v___x_4457_);
v___y_4238_ = v___x_4451_;
v___y_4239_ = v___x_4444_;
v___y_4240_ = v___x_4458_;
goto v___jp_4237_;
}
else
{
lean_object* v___x_4459_; 
v___x_4459_ = l_Int_repr(v_num_4449_);
v___y_4238_ = v___x_4451_;
v___y_4239_ = v___x_4444_;
v___y_4240_ = v___x_4459_;
goto v___jp_4237_;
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
lean_object* v_toCold_4261_; lean_object* v_options_4262_; lean_object* v_inheritedTraceOptions_4263_; uint8_t v_hasTrace_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; 
lean_del_object(v___x_4176_);
lean_dec(v_snd_4174_);
lean_del_object(v___x_4171_);
v_toCold_4261_ = lean_ctor_get(v_a_4011_, 0);
v_options_4262_ = lean_ctor_get(v_toCold_4261_, 2);
v_inheritedTraceOptions_4263_ = lean_ctor_get(v_toCold_4261_, 11);
v_hasTrace_4264_ = lean_ctor_get_uint8(v_options_4262_, sizeof(void*)*1);
lean_inc(v_fst_4173_);
v___x_4265_ = l_Rat_ceil(v_fst_4173_);
v___x_4266_ = l_Rat_ofInt(v___x_4265_);
v___x_4267_ = lean_unsigned_to_nat(1u);
v___x_4268_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0, &l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0);
v___x_4269_ = l_Rat_add(v___x_4266_, v___x_4268_);
v___x_4270_ = l_Lean_Meta_Grind_Arith_Linear_geAvoiding(v___x_4269_, v___y_4018_);
if (v_hasTrace_4264_ == 0)
{
lean_dec(v_fst_4173_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4270_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v___x_4273_; lean_object* v___y_4275_; lean_object* v___y_4276_; lean_object* v___x_4294_; uint8_t v___x_4295_; 
v___x_4273_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___x_4294_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4);
v___x_4295_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4263_, v_options_4262_, v___x_4294_);
if (v___x_4295_ == 0)
{
lean_dec(v_fst_4173_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4270_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_num_4298_; lean_object* v_den_4299_; lean_object* v___x_4300_; lean_object* v___y_4302_; uint8_t v___x_4323_; 
v_num_4298_ = lean_ctor_get(v___x_4270_, 0);
v_den_4299_ = lean_ctor_get(v___x_4270_, 1);
v___x_4300_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6);
v___x_4323_ = lean_nat_dec_eq(v_den_4299_, v___x_4267_);
if (v___x_4323_ == 0)
{
lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; 
v___x_4324_ = l_Int_repr(v_num_4298_);
v___x_4325_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4326_ = lean_string_append(v___x_4324_, v___x_4325_);
v___x_4327_ = l_Nat_reprFast(v_den_4299_);
v___x_4328_ = lean_string_append(v___x_4326_, v___x_4327_);
lean_dec_ref(v___x_4327_);
v___y_4302_ = v___x_4328_;
goto v___jp_4301_;
}
else
{
lean_object* v___x_4329_; 
v___x_4329_ = l_Int_repr(v_num_4298_);
v___y_4302_ = v___x_4329_;
goto v___jp_4301_;
}
v___jp_4301_:
{
lean_object* v_num_4303_; lean_object* v_den_4304_; lean_object* v___x_4306_; uint8_t v_isShared_4307_; uint8_t v_isSharedCheck_4322_; 
v_num_4303_ = lean_ctor_get(v_fst_4173_, 0);
v_den_4304_ = lean_ctor_get(v_fst_4173_, 1);
v_isSharedCheck_4322_ = !lean_is_exclusive(v_fst_4173_);
if (v_isSharedCheck_4322_ == 0)
{
v___x_4306_ = v_fst_4173_;
v_isShared_4307_ = v_isSharedCheck_4322_;
goto v_resetjp_4305_;
}
else
{
lean_inc(v_den_4304_);
lean_inc(v_num_4303_);
lean_dec(v_fst_4173_);
v___x_4306_ = lean_box(0);
v_isShared_4307_ = v_isSharedCheck_4322_;
goto v_resetjp_4305_;
}
v_resetjp_4305_:
{
lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4311_; 
v___x_4308_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4308_, 0, v___y_4302_);
v___x_4309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4309_, 0, v___x_4308_);
if (v_isShared_4307_ == 0)
{
lean_ctor_set_tag(v___x_4306_, 8);
lean_ctor_set(v___x_4306_, 1, v___x_4309_);
lean_ctor_set(v___x_4306_, 0, v___x_4300_);
v___x_4311_ = v___x_4306_;
goto v_reusejp_4310_;
}
else
{
lean_object* v_reuseFailAlloc_4321_; 
v_reuseFailAlloc_4321_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4321_, 0, v___x_4300_);
lean_ctor_set(v_reuseFailAlloc_4321_, 1, v___x_4309_);
v___x_4311_ = v_reuseFailAlloc_4321_;
goto v_reusejp_4310_;
}
v_reusejp_4310_:
{
lean_object* v___x_4312_; lean_object* v___x_4313_; uint8_t v___x_4314_; 
v___x_4312_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__14);
v___x_4313_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4313_, 0, v___x_4311_);
lean_ctor_set(v___x_4313_, 1, v___x_4312_);
v___x_4314_ = lean_nat_dec_eq(v_den_4304_, v___x_4267_);
if (v___x_4314_ == 0)
{
lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; 
v___x_4315_ = l_Int_repr(v_num_4303_);
lean_dec(v_num_4303_);
v___x_4316_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4317_ = lean_string_append(v___x_4315_, v___x_4316_);
v___x_4318_ = l_Nat_reprFast(v_den_4304_);
lean_dec(v_den_4304_);
v___x_4319_ = lean_string_append(v___x_4317_, v___x_4318_);
lean_dec_ref(v___x_4318_);
v___y_4275_ = v___x_4313_;
v___y_4276_ = v___x_4319_;
goto v___jp_4274_;
}
else
{
lean_object* v___x_4320_; 
lean_dec(v_den_4304_);
v___x_4320_ = l_Int_repr(v_num_4303_);
lean_dec(v_num_4303_);
v___y_4275_ = v___x_4313_;
v___y_4276_ = v___x_4320_;
goto v___jp_4274_;
}
}
}
}
}
v___jp_4274_:
{
lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; size_t v_sz_4282_; size_t v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___y_4290_; uint8_t v___y_4291_; 
v___x_4277_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4277_, 0, v___y_4276_);
v___x_4278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4278_, 0, v___x_4277_);
v___x_4279_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4279_, 0, v___y_4275_);
lean_ctor_set(v___x_4279_, 1, v___x_4278_);
v___x_4280_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1);
v___x_4281_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4281_, 0, v___x_4279_);
lean_ctor_set(v___x_4281_, 1, v___x_4280_);
v_sz_4282_ = lean_array_size(v___y_4018_);
v___x_4283_ = ((size_t)0ULL);
v___x_4284_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(v_sz_4282_, v___x_4283_, v___y_4018_);
v___x_4285_ = lean_array_to_list(v___x_4284_);
v___x_4286_ = lean_box(0);
v___x_4287_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(v___x_4285_, v___x_4286_);
v___x_4288_ = l_Lean_MessageData_ofList(v___x_4287_);
v___x_4289_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4289_, 0, v___x_4281_);
lean_ctor_set(v___x_4289_, 1, v___x_4288_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_4273_, v___x_4289_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4290_ = _res.v0;
v___y_4291_ = _res.v1;
}
if (v___y_4291_ == 0)
{
lean_dec(v___y_4290_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4270_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_dec_ref(v___x_4270_);
struct lean_results_1 _res = {v___y_4290_, v___y_4291_};
return _res;
}
}
}
}
v___jp_4178_:
{
lean_object* v___x_4183_; 
if (v_isShared_4172_ == 0)
{
lean_ctor_set_tag(v___x_4171_, 3);
lean_ctor_set(v___x_4171_, 0, v___y_4181_);
v___x_4183_ = v___x_4171_;
goto v_reusejp_4182_;
}
else
{
lean_object* v_reuseFailAlloc_4205_; 
v_reuseFailAlloc_4205_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4205_, 0, v___y_4181_);
v___x_4183_ = v_reuseFailAlloc_4205_;
goto v_reusejp_4182_;
}
v_reusejp_4182_:
{
lean_object* v___x_4184_; lean_object* v___x_4186_; 
v___x_4184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4184_, 0, v___x_4183_);
lean_inc_ref(v___x_4184_);
lean_inc_ref(v___y_4179_);
if (v_isShared_4177_ == 0)
{
lean_ctor_set_tag(v___x_4176_, 8);
lean_ctor_set(v___x_4176_, 1, v___x_4184_);
lean_ctor_set(v___x_4176_, 0, v___y_4179_);
v___x_4186_ = v___x_4176_;
goto v_reusejp_4185_;
}
else
{
lean_object* v_reuseFailAlloc_4204_; 
v_reuseFailAlloc_4204_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4204_, 0, v___y_4179_);
lean_ctor_set(v_reuseFailAlloc_4204_, 1, v___x_4184_);
v___x_4186_ = v_reuseFailAlloc_4204_;
goto v_reusejp_4185_;
}
v_reusejp_4185_:
{
lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; size_t v_sz_4192_; size_t v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___y_4200_; uint8_t v___y_4201_; 
v___x_4187_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10);
v___x_4188_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4188_, 0, v___x_4186_);
lean_ctor_set(v___x_4188_, 1, v___x_4187_);
v___x_4189_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4189_, 0, v___x_4188_);
lean_ctor_set(v___x_4189_, 1, v___x_4184_);
v___x_4190_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__12, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__12_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__12);
v___x_4191_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4189_);
lean_ctor_set(v___x_4191_, 1, v___x_4190_);
v_sz_4192_ = lean_array_size(v___y_4018_);
v___x_4193_ = ((size_t)0ULL);
v___x_4194_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(v_sz_4192_, v___x_4193_, v___y_4018_);
v___x_4195_ = lean_array_to_list(v___x_4194_);
v___x_4196_ = lean_box(0);
v___x_4197_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(v___x_4195_, v___x_4196_);
v___x_4198_ = l_Lean_MessageData_ofList(v___x_4197_);
v___x_4199_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4199_, 0, v___x_4191_);
lean_ctor_set(v___x_4199_, 1, v___x_4198_);
lean_inc(v___y_4180_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___y_4180_, v___x_4199_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4200_ = _res.v0;
v___y_4201_ = _res.v1;
}
if (v___y_4201_ == 0)
{
lean_dec(v___y_4200_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v_fst_4173_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_dec(v_fst_4173_);
struct lean_results_1 _res = {v___y_4200_, v___y_4201_};
return _res;
}
}
}
}
v___jp_4206_:
{
lean_object* v___y_4208_; uint8_t v___y_4209_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1(v___y_4207_, v_a_4001_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4208_ = _res.v0;
v___y_4209_ = _res.v1;
}
lean_dec_ref(v___y_4207_);
if (v___y_4209_ == 0)
{
lean_object* v___f_4210_; lean_object* v___x_4211_; lean_object* v___y_4212_; uint8_t v___y_4213_; 
lean_inc(v_a_4002_);
v___f_4210_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_processVar___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4210_, 0, v_a_4002_);
lean_closure_set(v___f_4210_, 1, v___y_4208_);
v___x_4211_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_4211_, v___f_4210_, v_a_4003_);
v___y_4212_ = _res.v0;
v___y_4213_ = _res.v1;
}
if (v___y_4213_ == 0)
{
lean_object* v_toCold_4214_; lean_object* v_options_4215_; uint8_t v_hasTrace_4216_; 
lean_dec(v___y_4212_);
v_toCold_4214_ = lean_ctor_get(v_a_4011_, 0);
v_options_4215_ = lean_ctor_get(v_toCold_4214_, 2);
v_hasTrace_4216_ = lean_ctor_get_uint8(v_options_4215_, sizeof(void*)*1);
if (v_hasTrace_4216_ == 0)
{
lean_del_object(v___x_4176_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v_fst_4173_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_inheritedTraceOptions_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; uint8_t v___x_4222_; 
v_inheritedTraceOptions_4219_ = lean_ctor_get(v_toCold_4214_, 11);
v___x_4220_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___x_4221_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4);
v___x_4222_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4219_, v_options_4215_, v___x_4221_);
if (v___x_4222_ == 0)
{
lean_del_object(v___x_4176_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v_fst_4173_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_num_4225_; lean_object* v_den_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; uint8_t v___x_4229_; 
v_num_4225_ = lean_ctor_get(v_fst_4173_, 0);
v_den_4226_ = lean_ctor_get(v_fst_4173_, 1);
v___x_4227_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6);
v___x_4228_ = lean_unsigned_to_nat(1u);
v___x_4229_ = lean_nat_dec_eq(v_den_4226_, v___x_4228_);
if (v___x_4229_ == 0)
{
lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; 
v___x_4230_ = l_Int_repr(v_num_4225_);
v___x_4231_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4232_ = lean_string_append(v___x_4230_, v___x_4231_);
v___x_4233_ = l_Nat_reprFast(v_den_4226_);
v___x_4234_ = lean_string_append(v___x_4232_, v___x_4233_);
lean_dec_ref(v___x_4233_);
v___y_4179_ = v___x_4227_;
v___y_4180_ = v___x_4220_;
v___y_4181_ = v___x_4234_;
goto v___jp_4178_;
}
else
{
lean_object* v___x_4235_; 
v___x_4235_ = l_Int_repr(v_num_4225_);
v___y_4179_ = v___x_4227_;
v___y_4180_ = v___x_4220_;
v___y_4181_ = v___x_4235_;
goto v___jp_4178_;
}
}
}
}
else
{
lean_del_object(v___x_4176_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
struct lean_results_1 _res = {v___y_4212_, v___y_4213_};
return _res;
}
}
else
{
uint8_t v_tag_4236_; 
lean_del_object(v___x_4176_);
lean_dec(v_fst_4173_);
lean_del_object(v___x_4171_);
lean_dec(v___y_4018_);
v_tag_4236_ = 1;
struct lean_results_1 _res = {v___y_4208_, v_tag_4236_};
return _res;
}
}
v___jp_4237_:
{
lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; size_t v_sz_4249_; size_t v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___y_4257_; uint8_t v___y_4258_; 
v___x_4241_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4241_, 0, v___y_4240_);
v___x_4242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4242_, 0, v___x_4241_);
lean_inc_ref(v___x_4242_);
lean_inc_ref(v___y_4238_);
v___x_4243_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4243_, 0, v___y_4238_);
lean_ctor_set(v___x_4243_, 1, v___x_4242_);
v___x_4244_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__10);
v___x_4245_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4245_, 0, v___x_4243_);
lean_ctor_set(v___x_4245_, 1, v___x_4244_);
v___x_4246_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4246_, 0, v___x_4245_);
lean_ctor_set(v___x_4246_, 1, v___x_4242_);
v___x_4247_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1);
v___x_4248_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4248_, 0, v___x_4246_);
lean_ctor_set(v___x_4248_, 1, v___x_4247_);
v_sz_4249_ = lean_array_size(v___y_4018_);
v___x_4250_ = ((size_t)0ULL);
v___x_4251_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(v_sz_4249_, v___x_4250_, v___y_4018_);
v___x_4252_ = lean_array_to_list(v___x_4251_);
v___x_4253_ = lean_box(0);
v___x_4254_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(v___x_4252_, v___x_4253_);
v___x_4255_ = l_Lean_MessageData_ofList(v___x_4254_);
v___x_4256_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4248_);
lean_ctor_set(v___x_4256_, 1, v___x_4255_);
lean_inc(v___y_4239_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___y_4239_, v___x_4256_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4257_ = _res.v0;
v___y_4258_ = _res.v1;
}
if (v___y_4258_ == 0)
{
lean_dec(v___y_4257_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v_fst_4173_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_dec(v_fst_4173_);
struct lean_results_1 _res = {v___y_4257_, v___y_4258_};
return _res;
}
}
}
}
}
else
{
if (!lean_is_scalar(v___y_4016_))
{
lean_object* v_val_4085_; lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4168_; 
v_val_4085_ = lean_ctor_get(v___y_4016_, 0);
v_isSharedCheck_4168_ = !lean_is_exclusive(v___y_4016_);
if (v_isSharedCheck_4168_ == 0)
{
v___x_4087_ = v___y_4016_;
v_isShared_4088_ = v_isSharedCheck_4168_;
goto v_resetjp_4086_;
}
else
{
lean_inc(v_val_4085_);
lean_dec(v___y_4016_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4168_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v_toCold_4089_; lean_object* v_options_4090_; lean_object* v_fst_4091_; lean_object* v___x_4093_; uint8_t v_isShared_4094_; uint8_t v_isSharedCheck_4166_; 
v_toCold_4089_ = lean_ctor_get(v_a_4011_, 0);
v_options_4090_ = lean_ctor_get(v_toCold_4089_, 2);
v_fst_4091_ = lean_ctor_get(v_val_4085_, 0);
v_isSharedCheck_4166_ = !lean_is_exclusive(v_val_4085_);
if (v_isSharedCheck_4166_ == 0)
{
lean_object* v_unused_4167_; 
v_unused_4167_ = lean_ctor_get(v_val_4085_, 1);
lean_dec(v_unused_4167_);
v___x_4093_ = v_val_4085_;
v_isShared_4094_ = v_isSharedCheck_4166_;
goto v_resetjp_4092_;
}
else
{
lean_inc(v_fst_4091_);
lean_dec(v_val_4085_);
v___x_4093_ = lean_box(0);
v_isShared_4094_ = v_isSharedCheck_4166_;
goto v_resetjp_4092_;
}
v_resetjp_4092_:
{
lean_object* v_inheritedTraceOptions_4095_; uint8_t v_hasTrace_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; 
v_inheritedTraceOptions_4095_ = lean_ctor_get(v_toCold_4089_, 11);
v_hasTrace_4096_ = lean_ctor_get_uint8(v_options_4090_, sizeof(void*)*1);
lean_inc(v_fst_4091_);
v___x_4097_ = l_Rat_floor(v_fst_4091_);
v___x_4098_ = l_Rat_ofInt(v___x_4097_);
v___x_4099_ = lean_unsigned_to_nat(1u);
v___x_4100_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0, &l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_geAvoiding___closed__0);
v___x_4101_ = l_Rat_sub(v___x_4098_, v___x_4100_);
v___x_4102_ = l_Lean_Meta_Grind_Arith_Linear_geAvoiding(v___x_4101_, v___y_4018_);
if (v_hasTrace_4096_ == 0)
{
lean_del_object(v___x_4093_);
lean_dec(v_fst_4091_);
lean_del_object(v___x_4087_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4102_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v___x_4105_; lean_object* v___y_4107_; lean_object* v___y_4108_; lean_object* v___x_4130_; uint8_t v___x_4131_; 
v___x_4105_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___x_4130_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4);
v___x_4131_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4095_, v_options_4090_, v___x_4130_);
if (v___x_4131_ == 0)
{
lean_del_object(v___x_4093_);
lean_dec(v_fst_4091_);
lean_del_object(v___x_4087_);
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4102_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_num_4134_; lean_object* v_den_4135_; lean_object* v___x_4136_; lean_object* v___y_4138_; uint8_t v___x_4159_; 
v_num_4134_ = lean_ctor_get(v___x_4102_, 0);
v_den_4135_ = lean_ctor_get(v___x_4102_, 1);
v___x_4136_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6);
v___x_4159_ = lean_nat_dec_eq(v_den_4135_, v___x_4099_);
if (v___x_4159_ == 0)
{
lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; 
v___x_4160_ = l_Int_repr(v_num_4134_);
v___x_4161_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4162_ = lean_string_append(v___x_4160_, v___x_4161_);
v___x_4163_ = l_Nat_reprFast(v_den_4135_);
v___x_4164_ = lean_string_append(v___x_4162_, v___x_4163_);
lean_dec_ref(v___x_4163_);
v___y_4138_ = v___x_4164_;
goto v___jp_4137_;
}
else
{
lean_object* v___x_4165_; 
v___x_4165_ = l_Int_repr(v_num_4134_);
v___y_4138_ = v___x_4165_;
goto v___jp_4137_;
}
v___jp_4137_:
{
lean_object* v_num_4139_; lean_object* v_den_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4158_; 
v_num_4139_ = lean_ctor_get(v_fst_4091_, 0);
v_den_4140_ = lean_ctor_get(v_fst_4091_, 1);
v_isSharedCheck_4158_ = !lean_is_exclusive(v_fst_4091_);
if (v_isSharedCheck_4158_ == 0)
{
v___x_4142_ = v_fst_4091_;
v_isShared_4143_ = v_isSharedCheck_4158_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_den_4140_);
lean_inc(v_num_4139_);
lean_dec(v_fst_4091_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4158_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4147_; 
v___x_4144_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4144_, 0, v___y_4138_);
v___x_4145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4145_, 0, v___x_4144_);
if (v_isShared_4143_ == 0)
{
lean_ctor_set_tag(v___x_4142_, 8);
lean_ctor_set(v___x_4142_, 1, v___x_4145_);
lean_ctor_set(v___x_4142_, 0, v___x_4136_);
v___x_4147_ = v___x_4142_;
goto v_reusejp_4146_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v___x_4136_);
lean_ctor_set(v_reuseFailAlloc_4157_, 1, v___x_4145_);
v___x_4147_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4146_;
}
v_reusejp_4146_:
{
lean_object* v___x_4148_; lean_object* v___x_4149_; uint8_t v___x_4150_; 
v___x_4148_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__8);
v___x_4149_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4149_, 0, v___x_4147_);
lean_ctor_set(v___x_4149_, 1, v___x_4148_);
v___x_4150_ = lean_nat_dec_eq(v_den_4140_, v___x_4099_);
if (v___x_4150_ == 0)
{
lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; 
v___x_4151_ = l_Int_repr(v_num_4139_);
lean_dec(v_num_4139_);
v___x_4152_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4153_ = lean_string_append(v___x_4151_, v___x_4152_);
v___x_4154_ = l_Nat_reprFast(v_den_4140_);
lean_dec(v_den_4140_);
v___x_4155_ = lean_string_append(v___x_4153_, v___x_4154_);
lean_dec_ref(v___x_4154_);
v___y_4107_ = v___x_4149_;
v___y_4108_ = v___x_4155_;
goto v___jp_4106_;
}
else
{
lean_object* v___x_4156_; 
lean_dec(v_den_4140_);
v___x_4156_ = l_Int_repr(v_num_4139_);
lean_dec(v_num_4139_);
v___y_4107_ = v___x_4149_;
v___y_4108_ = v___x_4156_;
goto v___jp_4106_;
}
}
}
}
}
v___jp_4106_:
{
lean_object* v___x_4110_; 
if (v_isShared_4088_ == 0)
{
lean_ctor_set_tag(v___x_4087_, 3);
lean_ctor_set(v___x_4087_, 0, v___y_4108_);
v___x_4110_ = v___x_4087_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v___y_4108_);
v___x_4110_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
lean_object* v___x_4111_; lean_object* v___x_4113_; 
v___x_4111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4111_, 0, v___x_4110_);
if (v_isShared_4094_ == 0)
{
lean_ctor_set_tag(v___x_4093_, 8);
lean_ctor_set(v___x_4093_, 1, v___x_4111_);
lean_ctor_set(v___x_4093_, 0, v___y_4107_);
v___x_4113_ = v___x_4093_;
goto v_reusejp_4112_;
}
else
{
lean_object* v_reuseFailAlloc_4128_; 
v_reuseFailAlloc_4128_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4128_, 0, v___y_4107_);
lean_ctor_set(v_reuseFailAlloc_4128_, 1, v___x_4111_);
v___x_4113_ = v_reuseFailAlloc_4128_;
goto v_reusejp_4112_;
}
v_reusejp_4112_:
{
lean_object* v___x_4114_; lean_object* v___x_4115_; size_t v_sz_4116_; size_t v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v___y_4124_; uint8_t v___y_4125_; 
v___x_4114_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1);
v___x_4115_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4115_, 0, v___x_4113_);
lean_ctor_set(v___x_4115_, 1, v___x_4114_);
v_sz_4116_ = lean_array_size(v___y_4018_);
v___x_4117_ = ((size_t)0ULL);
v___x_4118_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(v_sz_4116_, v___x_4117_, v___y_4018_);
v___x_4119_ = lean_array_to_list(v___x_4118_);
v___x_4120_ = lean_box(0);
v___x_4121_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(v___x_4119_, v___x_4120_);
v___x_4122_ = l_Lean_MessageData_ofList(v___x_4121_);
v___x_4123_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4123_, 0, v___x_4115_);
lean_ctor_set(v___x_4123_, 1, v___x_4122_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_4105_, v___x_4123_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4124_ = _res.v0;
v___y_4125_ = _res.v1;
}
if (v___y_4125_ == 0)
{
lean_dec(v___y_4124_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4102_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_dec_ref(v___x_4102_);
struct lean_results_1 _res = {v___y_4124_, v___y_4125_};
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
lean_object* v_toCold_4042_; lean_object* v_options_4043_; lean_object* v_inheritedTraceOptions_4044_; uint8_t v_hasTrace_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; 
v_toCold_4042_ = lean_ctor_get(v_a_4011_, 0);
v_options_4043_ = lean_ctor_get(v_toCold_4042_, 2);
v_inheritedTraceOptions_4044_ = lean_ctor_get(v_toCold_4042_, 11);
v_hasTrace_4045_ = lean_ctor_get_uint8(v_options_4043_, sizeof(void*)*1);
v___x_4046_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2);
v___x_4047_ = l_Lean_Meta_Grind_Arith_Linear_geAvoiding(v___x_4046_, v___y_4018_);
if (v_hasTrace_4045_ == 0)
{
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4047_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v___x_4050_; lean_object* v___x_4051_; uint8_t v___x_4052_; 
v___x_4050_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___x_4051_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__4);
v___x_4052_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4044_, v_options_4043_, v___x_4051_);
if (v___x_4052_ == 0)
{
lean_dec(v___y_4018_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4047_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_object* v_num_4055_; lean_object* v_den_4056_; lean_object* v___x_4057_; lean_object* v___y_4059_; lean_object* v___x_4077_; uint8_t v___x_4078_; 
v_num_4055_ = lean_ctor_get(v___x_4047_, 0);
v_den_4056_ = lean_ctor_get(v___x_4047_, 1);
v___x_4057_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__6);
v___x_4077_ = lean_unsigned_to_nat(1u);
v___x_4078_ = lean_nat_dec_eq(v_den_4056_, v___x_4077_);
if (v___x_4078_ == 0)
{
lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; 
v___x_4079_ = l_Int_repr(v_num_4055_);
v___x_4080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__11));
v___x_4081_ = lean_string_append(v___x_4079_, v___x_4080_);
v___x_4082_ = l_Nat_reprFast(v_den_4056_);
v___x_4083_ = lean_string_append(v___x_4081_, v___x_4082_);
lean_dec_ref(v___x_4082_);
v___y_4059_ = v___x_4083_;
goto v___jp_4058_;
}
else
{
lean_object* v___x_4084_; 
v___x_4084_ = l_Int_repr(v_num_4055_);
v___y_4059_ = v___x_4084_;
goto v___jp_4058_;
}
v___jp_4058_:
{
lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; size_t v_sz_4065_; size_t v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___y_4073_; uint8_t v___y_4074_; 
v___x_4060_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4060_, 0, v___y_4059_);
v___x_4061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4061_, 0, v___x_4060_);
v___x_4062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4062_, 0, v___x_4057_);
lean_ctor_set(v___x_4062_, 1, v___x_4061_);
v___x_4063_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1);
v___x_4064_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4064_, 0, v___x_4062_);
lean_ctor_set(v___x_4064_, 1, v___x_4063_);
v_sz_4065_ = lean_array_size(v___y_4018_);
v___x_4066_ = ((size_t)0ULL);
v___x_4067_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(v_sz_4065_, v___x_4066_, v___y_4018_);
v___x_4068_ = lean_array_to_list(v___x_4067_);
v___x_4069_ = lean_box(0);
v___x_4070_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(v___x_4068_, v___x_4069_);
v___x_4071_ = l_Lean_MessageData_ofList(v___x_4070_);
v___x_4072_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4072_, 0, v___x_4064_);
lean_ctor_set(v___x_4072_, 1, v___x_4071_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_4050_, v___x_4072_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4073_ = _res.v0;
v___y_4074_ = _res.v1;
}
if (v___y_4074_ == 0)
{
lean_dec(v___y_4073_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___x_4047_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_dec_ref(v___x_4047_);
struct lean_results_1 _res = {v___y_4073_, v___y_4074_};
return _res;
}
}
}
}
}
}
v___jp_4020_:
{
lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; size_t v_sz_4030_; size_t v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___y_4038_; uint8_t v___y_4039_; 
v___x_4025_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4025_, 0, v___y_4024_);
v___x_4026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4026_, 0, v___x_4025_);
v___x_4027_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4027_, 0, v___y_4021_);
lean_ctor_set(v___x_4027_, 1, v___x_4026_);
v___x_4028_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__1);
v___x_4029_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4029_, 0, v___x_4027_);
lean_ctor_set(v___x_4029_, 1, v___x_4028_);
v_sz_4030_ = lean_array_size(v___y_4018_);
v___x_4031_ = ((size_t)0ULL);
v___x_4032_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__0(v_sz_4030_, v___x_4031_, v___y_4018_);
v___x_4033_ = lean_array_to_list(v___x_4032_);
v___x_4034_ = lean_box(0);
v___x_4035_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(v___x_4033_, v___x_4034_);
v___x_4036_ = l_Lean_MessageData_ofList(v___x_4035_);
v___x_4037_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4037_, 0, v___x_4029_);
lean_ctor_set(v___x_4037_, 1, v___x_4036_);
lean_inc(v___y_4023_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___y_4023_, v___x_4037_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
v___y_4038_ = _res.v0;
v___y_4039_ = _res.v1;
}
if (v___y_4039_ == 0)
{
lean_dec(v___y_4038_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_setAssignment(v_x_4000_, v___y_4022_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
}
else
{
lean_dec_ref(v___y_4022_);
struct lean_results_1 _res = {v___y_4038_, v___y_4039_};
return _res;
}
}
}
else
{
uint8_t v_tag_4474_; 
lean_dec(v___y_4016_);
lean_dec(v___y_4014_);
v_tag_4474_ = 1;
struct lean_results_1 _res = {v___y_4018_, v_tag_4474_};
return _res;
}
}
else
{
uint8_t v_tag_4475_; 
lean_dec(v___y_4014_);
v_tag_4475_ = 1;
struct lean_results_1 _res = {v___y_4016_, v_tag_4475_};
return _res;
}
}
else
{
uint8_t v_tag_4476_; 
v_tag_4476_ = 1;
struct lean_results_1 _res = {v___y_4014_, v_tag_4476_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_processVar___boxed(lean_object* v_x_4477_, lean_object* v_a_4478_, lean_object* v_a_4479_, lean_object* v_a_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_, lean_object* v_a_4483_, lean_object* v_a_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_){
_start:
{
lean_object* v_res_4491_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_processVar(v_x_4477_, v_a_4478_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_, v_a_4483_, v_a_4484_, v_a_4485_, v_a_4486_, v_a_4487_, v_a_4488_, v_a_4489_);
v_res_4491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4491_, 0, _res.v0);
}
lean_dec(v_a_4489_);
lean_dec_ref(v_a_4488_);
lean_dec(v_a_4487_);
lean_dec_ref(v_a_4486_);
lean_dec(v_a_4485_);
lean_dec_ref(v_a_4484_);
lean_dec(v_a_4483_);
lean_dec_ref(v_a_4482_);
lean_dec(v_a_4481_);
lean_dec(v_a_4480_);
lean_dec(v_a_4479_);
lean_dec(v_a_4478_);
lean_dec(v_x_4477_);
return v_res_4491_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasAssignment(lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_, lean_object* v_a_4495_, lean_object* v_a_4496_, lean_object* v_a_4497_, lean_object* v_a_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_){
_start:
{
lean_object* v___y_4504_; uint8_t v___y_4505_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_4492_, v_a_4493_, v_a_4494_, v_a_4495_, v_a_4496_, v_a_4497_, v_a_4498_, v_a_4499_, v_a_4500_, v_a_4501_, v_a_4502_);
v___y_4504_ = _res.v0;
v___y_4505_ = _res.v1;
}
if (v___y_4505_ == 0)
{
lean_object* v___y_4506_; uint8_t v___y_4507_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_4492_, v_a_4493_, v_a_4494_, v_a_4495_, v_a_4496_, v_a_4497_, v_a_4498_, v_a_4499_, v_a_4500_, v_a_4501_, v_a_4502_);
v___y_4506_ = _res.v0;
v___y_4507_ = _res.v1;
}
if (v___y_4507_ == 0)
{
lean_object* v_vars_4508_; lean_object* v_assignment_4509_; lean_object* v_size_4510_; lean_object* v_size_4511_; uint8_t v___x_4512_; uint8_t v_tag_4513_; lean_object* v___x_4514_; 
v_vars_4508_ = lean_ctor_get(v___y_4504_, 30);
lean_inc_ref(v_vars_4508_);
lean_dec(v___y_4504_);
v_assignment_4509_ = lean_ctor_get(v___y_4506_, 35);
lean_inc_ref(v_assignment_4509_);
lean_dec(v___y_4506_);
v_size_4510_ = lean_ctor_get(v_vars_4508_, 2);
lean_inc(v_size_4510_);
lean_dec_ref(v_vars_4508_);
v_size_4511_ = lean_ctor_get(v_assignment_4509_, 2);
lean_inc(v_size_4511_);
lean_dec_ref(v_assignment_4509_);
v___x_4512_ = lean_nat_dec_eq(v_size_4510_, v_size_4511_);
lean_dec(v_size_4511_);
lean_dec(v_size_4510_);
v_tag_4513_ = 0;
v___x_4514_ = lean_box(v___x_4512_);
struct lean_results_1 _res = {v___x_4514_, v_tag_4513_};
return _res;
}
else
{
uint8_t v_tag_4515_; 
lean_dec(v___y_4504_);
v_tag_4515_ = 1;
struct lean_results_1 _res = {v___y_4506_, v_tag_4515_};
return _res;
}
}
else
{
uint8_t v_tag_4516_; 
v_tag_4516_ = 1;
struct lean_results_1 _res = {v___y_4504_, v_tag_4516_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasAssignment___boxed(lean_object* v_a_4517_, lean_object* v_a_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_){
_start:
{
lean_object* v_res_4529_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasAssignment(v_a_4517_, v_a_4518_, v_a_4519_, v_a_4520_, v_a_4521_, v_a_4522_, v_a_4523_, v_a_4524_, v_a_4525_, v_a_4526_, v_a_4527_);
v_res_4529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4529_, 0, _res.v0);
}
lean_dec(v_a_4527_);
lean_dec_ref(v_a_4526_);
lean_dec(v_a_4525_);
lean_dec_ref(v_a_4524_);
lean_dec(v_a_4523_);
lean_dec_ref(v_a_4522_);
lean_dec(v_a_4521_);
lean_dec_ref(v_a_4520_);
lean_dec(v_a_4519_);
lean_dec(v_a_4518_);
lean_dec(v_a_4517_);
return v_res_4529_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__0(void){
_start:
{
lean_object* v___x_4530_; 
v___x_4530_ = l_instMonadEIO___redArg();
return v___x_4530_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3(lean_object* v_msg_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_){
_start:
{
lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v_toApplicative_4551_; lean_object* v___x_4553_; uint8_t v_isShared_4554_; uint8_t v_isSharedCheck_4620_; 
v___x_4549_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__0);
v___x_4550_ = l_StateRefT_x27_instMonad___redArg(v___x_4549_);
v_toApplicative_4551_ = lean_ctor_get(v___x_4550_, 0);
v_isSharedCheck_4620_ = !lean_is_exclusive(v___x_4550_);
if (v_isSharedCheck_4620_ == 0)
{
lean_object* v_unused_4621_; 
v_unused_4621_ = lean_ctor_get(v___x_4550_, 1);
lean_dec(v_unused_4621_);
v___x_4553_ = v___x_4550_;
v_isShared_4554_ = v_isSharedCheck_4620_;
goto v_resetjp_4552_;
}
else
{
lean_inc(v_toApplicative_4551_);
lean_dec(v___x_4550_);
v___x_4553_ = lean_box(0);
v_isShared_4554_ = v_isSharedCheck_4620_;
goto v_resetjp_4552_;
}
v_resetjp_4552_:
{
lean_object* v_toFunctor_4555_; lean_object* v_toSeq_4556_; lean_object* v_toSeqLeft_4557_; lean_object* v_toSeqRight_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4618_; 
v_toFunctor_4555_ = lean_ctor_get(v_toApplicative_4551_, 0);
v_toSeq_4556_ = lean_ctor_get(v_toApplicative_4551_, 2);
v_toSeqLeft_4557_ = lean_ctor_get(v_toApplicative_4551_, 3);
v_toSeqRight_4558_ = lean_ctor_get(v_toApplicative_4551_, 4);
v_isSharedCheck_4618_ = !lean_is_exclusive(v_toApplicative_4551_);
if (v_isSharedCheck_4618_ == 0)
{
lean_object* v_unused_4619_; 
v_unused_4619_ = lean_ctor_get(v_toApplicative_4551_, 1);
lean_dec(v_unused_4619_);
v___x_4560_ = v_toApplicative_4551_;
v_isShared_4561_ = v_isSharedCheck_4618_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_toSeqRight_4558_);
lean_inc(v_toSeqLeft_4557_);
lean_inc(v_toSeq_4556_);
lean_inc(v_toFunctor_4555_);
lean_dec(v_toApplicative_4551_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4618_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
lean_object* v___f_4562_; lean_object* v___f_4563_; lean_object* v___f_4564_; lean_object* v___f_4565_; lean_object* v___x_4566_; lean_object* v___f_4567_; lean_object* v___f_4568_; lean_object* v___f_4569_; lean_object* v___x_4571_; 
v___f_4562_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__1));
v___f_4563_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__2));
lean_inc_ref(v_toFunctor_4555_);
v___f_4564_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4564_, 0, v_toFunctor_4555_);
v___f_4565_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4565_, 0, v_toFunctor_4555_);
v___x_4566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4566_, 0, v___f_4564_);
lean_ctor_set(v___x_4566_, 1, v___f_4565_);
v___f_4567_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4567_, 0, v_toSeqRight_4558_);
v___f_4568_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4568_, 0, v_toSeqLeft_4557_);
v___f_4569_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4569_, 0, v_toSeq_4556_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v___f_4567_);
lean_ctor_set(v___x_4560_, 3, v___f_4568_);
lean_ctor_set(v___x_4560_, 2, v___f_4569_);
lean_ctor_set(v___x_4560_, 1, v___f_4562_);
lean_ctor_set(v___x_4560_, 0, v___x_4566_);
v___x_4571_ = v___x_4560_;
goto v_reusejp_4570_;
}
else
{
lean_object* v_reuseFailAlloc_4617_; 
v_reuseFailAlloc_4617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4617_, 0, v___x_4566_);
lean_ctor_set(v_reuseFailAlloc_4617_, 1, v___f_4562_);
lean_ctor_set(v_reuseFailAlloc_4617_, 2, v___f_4569_);
lean_ctor_set(v_reuseFailAlloc_4617_, 3, v___f_4568_);
lean_ctor_set(v_reuseFailAlloc_4617_, 4, v___f_4567_);
v___x_4571_ = v_reuseFailAlloc_4617_;
goto v_reusejp_4570_;
}
v_reusejp_4570_:
{
lean_object* v___x_4573_; 
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 1, v___f_4563_);
lean_ctor_set(v___x_4553_, 0, v___x_4571_);
v___x_4573_ = v___x_4553_;
goto v_reusejp_4572_;
}
else
{
lean_object* v_reuseFailAlloc_4616_; 
v_reuseFailAlloc_4616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4616_, 0, v___x_4571_);
lean_ctor_set(v_reuseFailAlloc_4616_, 1, v___f_4563_);
v___x_4573_ = v_reuseFailAlloc_4616_;
goto v_reusejp_4572_;
}
v_reusejp_4572_:
{
lean_object* v___x_4574_; lean_object* v_toApplicative_4575_; lean_object* v___x_4577_; uint8_t v_isShared_4578_; uint8_t v_isSharedCheck_4614_; 
v___x_4574_ = l_StateRefT_x27_instMonad___redArg(v___x_4573_);
v_toApplicative_4575_ = lean_ctor_get(v___x_4574_, 0);
v_isSharedCheck_4614_ = !lean_is_exclusive(v___x_4574_);
if (v_isSharedCheck_4614_ == 0)
{
lean_object* v_unused_4615_; 
v_unused_4615_ = lean_ctor_get(v___x_4574_, 1);
lean_dec(v_unused_4615_);
v___x_4577_ = v___x_4574_;
v_isShared_4578_ = v_isSharedCheck_4614_;
goto v_resetjp_4576_;
}
else
{
lean_inc(v_toApplicative_4575_);
lean_dec(v___x_4574_);
v___x_4577_ = lean_box(0);
v_isShared_4578_ = v_isSharedCheck_4614_;
goto v_resetjp_4576_;
}
v_resetjp_4576_:
{
lean_object* v_toFunctor_4579_; lean_object* v_toSeq_4580_; lean_object* v_toSeqLeft_4581_; lean_object* v_toSeqRight_4582_; lean_object* v___x_4584_; uint8_t v_isShared_4585_; uint8_t v_isSharedCheck_4612_; 
v_toFunctor_4579_ = lean_ctor_get(v_toApplicative_4575_, 0);
v_toSeq_4580_ = lean_ctor_get(v_toApplicative_4575_, 2);
v_toSeqLeft_4581_ = lean_ctor_get(v_toApplicative_4575_, 3);
v_toSeqRight_4582_ = lean_ctor_get(v_toApplicative_4575_, 4);
v_isSharedCheck_4612_ = !lean_is_exclusive(v_toApplicative_4575_);
if (v_isSharedCheck_4612_ == 0)
{
lean_object* v_unused_4613_; 
v_unused_4613_ = lean_ctor_get(v_toApplicative_4575_, 1);
lean_dec(v_unused_4613_);
v___x_4584_ = v_toApplicative_4575_;
v_isShared_4585_ = v_isSharedCheck_4612_;
goto v_resetjp_4583_;
}
else
{
lean_inc(v_toSeqRight_4582_);
lean_inc(v_toSeqLeft_4581_);
lean_inc(v_toSeq_4580_);
lean_inc(v_toFunctor_4579_);
lean_dec(v_toApplicative_4575_);
v___x_4584_ = lean_box(0);
v_isShared_4585_ = v_isSharedCheck_4612_;
goto v_resetjp_4583_;
}
v_resetjp_4583_:
{
lean_object* v___f_4586_; lean_object* v___f_4587_; lean_object* v___f_4588_; lean_object* v___f_4589_; lean_object* v___x_4590_; lean_object* v___f_4591_; lean_object* v___f_4592_; lean_object* v___f_4593_; lean_object* v___x_4595_; 
v___f_4586_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__3));
v___f_4587_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___closed__4));
lean_inc_ref(v_toFunctor_4579_);
v___f_4588_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4588_, 0, v_toFunctor_4579_);
v___f_4589_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4589_, 0, v_toFunctor_4579_);
v___x_4590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4590_, 0, v___f_4588_);
lean_ctor_set(v___x_4590_, 1, v___f_4589_);
v___f_4591_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4591_, 0, v_toSeqRight_4582_);
v___f_4592_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4592_, 0, v_toSeqLeft_4581_);
v___f_4593_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4593_, 0, v_toSeq_4580_);
if (v_isShared_4585_ == 0)
{
lean_ctor_set(v___x_4584_, 4, v___f_4591_);
lean_ctor_set(v___x_4584_, 3, v___f_4592_);
lean_ctor_set(v___x_4584_, 2, v___f_4593_);
lean_ctor_set(v___x_4584_, 1, v___f_4586_);
lean_ctor_set(v___x_4584_, 0, v___x_4590_);
v___x_4595_ = v___x_4584_;
goto v_reusejp_4594_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v___x_4590_);
lean_ctor_set(v_reuseFailAlloc_4611_, 1, v___f_4586_);
lean_ctor_set(v_reuseFailAlloc_4611_, 2, v___f_4593_);
lean_ctor_set(v_reuseFailAlloc_4611_, 3, v___f_4592_);
lean_ctor_set(v_reuseFailAlloc_4611_, 4, v___f_4591_);
v___x_4595_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4594_;
}
v_reusejp_4594_:
{
lean_object* v___x_4597_; 
if (v_isShared_4578_ == 0)
{
lean_ctor_set(v___x_4577_, 1, v___f_4587_);
lean_ctor_set(v___x_4577_, 0, v___x_4595_);
v___x_4597_ = v___x_4577_;
goto v_reusejp_4596_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v___x_4595_);
lean_ctor_set(v_reuseFailAlloc_4610_, 1, v___f_4587_);
v___x_4597_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4596_;
}
v_reusejp_4596_:
{
lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_29408__overap_4608_; lean_object* v___x_4609_; 
v___x_4598_ = l_StateRefT_x27_instMonad___redArg(v___x_4597_);
v___x_4599_ = l_ReaderT_instMonad___redArg(v___x_4598_);
v___x_4600_ = l_StateRefT_x27_instMonad___redArg(v___x_4599_);
v___x_4601_ = l_ReaderT_instMonad___redArg(v___x_4600_);
v___x_4602_ = l_ReaderT_instMonad___redArg(v___x_4601_);
v___x_4603_ = l_StateRefT_x27_instMonad___redArg(v___x_4602_);
v___x_4604_ = l_ReaderT_instMonad___redArg(v___x_4603_);
v___x_4605_ = l_StateRefT_x27_instMonad___redArg(v___x_4604_);
v___x_4606_ = l_Lean_Meta_Grind_Arith_Linear_instInhabitedCase_default;
v___x_4607_ = l_instInhabitedOfMonad___redArg(v___x_4605_, v___x_4606_);
v___x_29408__overap_4608_ = lean_panic_fn_borrowed(v___x_4607_, v_msg_4535_);
lean_dec(v___x_4607_);
lean_inc(v___y_4547_);
lean_inc_ref(v___y_4546_);
lean_inc(v___y_4545_);
lean_inc_ref(v___y_4544_);
lean_inc(v___y_4543_);
lean_inc_ref(v___y_4542_);
lean_inc(v___y_4541_);
lean_inc_ref(v___y_4540_);
lean_inc(v___y_4539_);
lean_inc(v___y_4538_);
lean_inc(v___y_4537_);
lean_inc(v___y_4536_);
v___x_4609_ = lean_apply_13(v___x_29408__overap_4608_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_, v___y_4547_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4609_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4609_);
lean_dec_ref(v___x_4609_);
return _res;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3___boxed(lean_object* v_msg_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_, lean_object* v___y_4628_, lean_object* v___y_4629_, lean_object* v___y_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_){
_start:
{
lean_object* v_res_4636_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3(v_msg_4622_, v___y_4623_, v___y_4624_, v___y_4625_, v___y_4626_, v___y_4627_, v___y_4628_, v___y_4629_, v___y_4630_, v___y_4631_, v___y_4632_, v___y_4633_, v___y_4634_);
v_res_4636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4636_, 0, _res.v0);
}
lean_dec(v___y_4634_);
lean_dec_ref(v___y_4633_);
lean_dec(v___y_4632_);
lean_dec_ref(v___y_4631_);
lean_dec(v___y_4630_);
lean_dec_ref(v___y_4629_);
lean_dec(v___y_4628_);
lean_dec_ref(v___y_4627_);
lean_dec(v___y_4626_);
lean_dec(v___y_4625_);
lean_dec(v___y_4624_);
lean_dec(v___y_4623_);
return v_res_4636_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___redArg(lean_object* v_k_4637_, lean_object* v_t_4638_){
_start:
{
if (!lean_is_scalar(v_t_4638_))
{
lean_object* v_k_4639_; lean_object* v_l_4640_; lean_object* v_r_4641_; uint8_t v___x_4642_; 
v_k_4639_ = lean_ctor_get(v_t_4638_, 1);
v_l_4640_ = lean_ctor_get(v_t_4638_, 3);
v_r_4641_ = lean_ctor_get(v_t_4638_, 4);
v___x_4642_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4637_, v_k_4639_);
switch(v___x_4642_)
{
case 0:
{
v_t_4638_ = v_l_4640_;
goto _start;
}
case 1:
{
uint8_t v___x_4644_; 
v___x_4644_ = 1;
return v___x_4644_;
}
case 2:
{
v_t_4638_ = v_r_4641_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_4646_; 
v___x_4646_ = 0;
return v___x_4646_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___redArg___boxed(lean_object* v_k_4647_, lean_object* v_t_4648_){
_start:
{
uint8_t v_res_4649_; lean_object* v_r_4650_; 
v_res_4649_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___redArg(v_k_4647_, v_t_4648_);
lean_dec(v_t_4648_);
lean_dec(v_k_4647_);
v_r_4650_ = lean_box(v_res_4649_);
return v_r_4650_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; 
v___x_4658_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1));
v___x_4659_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
v___x_4660_ = l_Lean_Name_append(v___x_4659_, v___x_4658_);
return v___x_4660_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_4662_; lean_object* v___x_4663_; 
v___x_4662_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__3));
v___x_4663_ = l_Lean_stringToMessageData(v___x_4662_);
return v___x_4663_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0(lean_object* v___x_4664_, lean_object* v_decVars_4665_, lean_object* v___x_4666_, lean_object* v_size_4667_, lean_object* v___x_4668_, lean_object* v_____r_4669_, lean_object* v___y_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_, lean_object* v___y_4677_, lean_object* v___y_4678_, lean_object* v___y_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_){
_start:
{
lean_object* v___x_4686_; lean_object* v___y_4688_; lean_object* v_cases_4722_; lean_object* v_size_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; uint8_t v___x_4726_; 
v___x_4686_ = lean_st_ref_get(v___y_4670_);
v_cases_4722_ = lean_ctor_get(v___x_4686_, 0);
lean_inc_ref(v_cases_4722_);
lean_dec(v___x_4686_);
v_size_4723_ = lean_ctor_get(v_cases_4722_, 2);
v___x_4724_ = lean_unsigned_to_nat(1u);
v___x_4725_ = lean_nat_sub(v_size_4667_, v___x_4724_);
v___x_4726_ = lean_nat_dec_lt(v___x_4725_, v_size_4723_);
if (v___x_4726_ == 0)
{
lean_object* v___x_4727_; 
lean_dec(v___x_4725_);
lean_dec_ref(v_cases_4722_);
v___x_4727_ = l_outOfBounds___redArg(v___x_4668_);
v___y_4688_ = v___x_4727_;
goto v___jp_4687_;
}
else
{
lean_object* v___x_4728_; 
v___x_4728_ = l_Lean_PersistentArray_get_x21___redArg(v___x_4668_, v_cases_4722_, v___x_4725_);
lean_dec(v___x_4725_);
lean_dec_ref(v_cases_4722_);
v___y_4688_ = v___x_4728_;
goto v___jp_4687_;
}
v___jp_4683_:
{
lean_object* v___x_4684_; uint8_t v_tag_4685_; 
v___x_4684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4684_, 0, v___x_4664_);
v_tag_4685_ = 0;
struct lean_results_1 _res = {v___x_4684_, v_tag_4685_};
return _res;
}
v___jp_4687_:
{
lean_object* v___x_4689_; lean_object* v_cases_4690_; lean_object* v_decVars_4691_; lean_object* v___x_4693_; uint8_t v_isShared_4694_; uint8_t v_isSharedCheck_4721_; 
v___x_4689_ = lean_st_ref_take(v___y_4670_);
v_cases_4690_ = lean_ctor_get(v___x_4689_, 0);
v_decVars_4691_ = lean_ctor_get(v___x_4689_, 1);
v_isSharedCheck_4721_ = !lean_is_exclusive(v___x_4689_);
if (v_isSharedCheck_4721_ == 0)
{
v___x_4693_ = v___x_4689_;
v_isShared_4694_ = v_isSharedCheck_4721_;
goto v_resetjp_4692_;
}
else
{
lean_inc(v_decVars_4691_);
lean_inc(v_cases_4690_);
lean_dec(v___x_4689_);
v___x_4693_ = lean_box(0);
v_isShared_4694_ = v_isSharedCheck_4721_;
goto v_resetjp_4692_;
}
v_resetjp_4692_:
{
lean_object* v___x_4695_; lean_object* v___x_4697_; 
v___x_4695_ = l_Lean_PersistentArray_pop___redArg(v_cases_4690_);
if (v_isShared_4694_ == 0)
{
lean_ctor_set(v___x_4693_, 0, v___x_4695_);
v___x_4697_ = v___x_4693_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4720_; 
v_reuseFailAlloc_4720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4720_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4720_, 1, v_decVars_4691_);
v___x_4697_ = v_reuseFailAlloc_4720_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
lean_object* v___x_4698_; lean_object* v_fvarId_4699_; uint8_t v___x_4700_; 
v___x_4698_ = lean_st_ref_put(v___y_4670_, v___x_4697_);
v_fvarId_4699_ = lean_ctor_get(v___y_4688_, 1);
v___x_4700_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___redArg(v_fvarId_4699_, v_decVars_4665_);
if (v___x_4700_ == 0)
{
lean_object* v_toCold_4701_; lean_object* v_options_4702_; uint8_t v_hasTrace_4703_; 
lean_inc(v_fvarId_4699_);
lean_dec_ref(v___y_4688_);
v_toCold_4701_ = lean_ctor_get(v___y_4680_, 0);
v_options_4702_ = lean_ctor_get(v_toCold_4701_, 2);
v_hasTrace_4703_ = lean_ctor_get_uint8(v_options_4702_, sizeof(void*)*1);
if (v_hasTrace_4703_ == 0)
{
lean_dec(v_fvarId_4699_);
goto v___jp_4683_;
}
else
{
lean_object* v_inheritedTraceOptions_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; uint8_t v___x_4707_; 
v_inheritedTraceOptions_4704_ = lean_ctor_get(v_toCold_4701_, 11);
v___x_4705_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1));
v___x_4706_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2);
v___x_4707_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4704_, v_options_4702_, v___x_4706_);
if (v___x_4707_ == 0)
{
lean_dec(v_fvarId_4699_);
goto v___jp_4683_;
}
else
{
lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___y_4711_; uint8_t v___y_4712_; 
v___x_4708_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__4, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__4);
v___x_4709_ = l_Lean_MessageData_ofName(v_fvarId_4699_);
v___x_4710_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4710_, 0, v___x_4708_);
lean_ctor_set(v___x_4710_, 1, v___x_4709_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_4705_, v___x_4710_, v___y_4678_, v___y_4679_, v___y_4680_, v___y_4681_);
v___y_4711_ = _res.v0;
v___y_4712_ = _res.v1;
}
if (v___y_4712_ == 0)
{
lean_object* v___x_4713_; uint8_t v_tag_4714_; 
lean_dec(v___y_4711_);
v___x_4713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4713_, 0, v___x_4664_);
v_tag_4714_ = 0;
struct lean_results_1 _res = {v___x_4713_, v_tag_4714_};
return _res;
}
else
{
uint8_t v_tag_4715_; 
lean_dec_ref(v___x_4664_);
v_tag_4715_ = 1;
struct lean_results_1 _res = {v___y_4711_, v_tag_4715_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; uint8_t v_tag_4719_; 
lean_dec_ref(v___x_4664_);
v___x_4716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4716_, 0, v___y_4688_);
v___x_4717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4717_, 0, v___x_4716_);
lean_ctor_set(v___x_4717_, 1, v___x_4666_);
v___x_4718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4718_, 0, v___x_4717_);
v_tag_4719_ = 0;
struct lean_results_1 _res = {v___x_4718_, v_tag_4719_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_4729_ = _args[0];
lean_object* v_decVars_4730_ = _args[1];
lean_object* v___x_4731_ = _args[2];
lean_object* v_size_4732_ = _args[3];
lean_object* v___x_4733_ = _args[4];
lean_object* v_____r_4734_ = _args[5];
lean_object* v___y_4735_ = _args[6];
lean_object* v___y_4736_ = _args[7];
lean_object* v___y_4737_ = _args[8];
lean_object* v___y_4738_ = _args[9];
lean_object* v___y_4739_ = _args[10];
lean_object* v___y_4740_ = _args[11];
lean_object* v___y_4741_ = _args[12];
lean_object* v___y_4742_ = _args[13];
lean_object* v___y_4743_ = _args[14];
lean_object* v___y_4744_ = _args[15];
lean_object* v___y_4745_ = _args[16];
lean_object* v___y_4746_ = _args[17];
lean_object* v___y_4747_ = _args[18];
_start:
{
lean_object* v_res_4748_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0(v___x_4729_, v_decVars_4730_, v___x_4731_, v_size_4732_, v___x_4733_, v_____r_4734_, v___y_4735_, v___y_4736_, v___y_4737_, v___y_4738_, v___y_4739_, v___y_4740_, v___y_4741_, v___y_4742_, v___y_4743_, v___y_4744_, v___y_4745_, v___y_4746_);
v_res_4748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4748_, 0, _res.v0);
}
lean_dec(v___y_4746_);
lean_dec_ref(v___y_4745_);
lean_dec(v___y_4744_);
lean_dec_ref(v___y_4743_);
lean_dec(v___y_4742_);
lean_dec_ref(v___y_4741_);
lean_dec(v___y_4740_);
lean_dec_ref(v___y_4739_);
lean_dec(v___y_4738_);
lean_dec(v___y_4737_);
lean_dec(v___y_4736_);
lean_dec(v___y_4735_);
lean_dec_ref(v___x_4733_);
lean_dec(v_size_4732_);
lean_dec(v_decVars_4730_);
return v_res_4748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(lean_object* v_msg_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_){
_start:
{
lean_object* v_ref_4755_; lean_object* v___y_4756_; uint8_t v___y_4757_; lean_object* v___x_4758_; uint8_t v_tag_4759_; 
v_ref_4755_ = lean_ctor_get(v___y_4752_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__1_spec__2(v_msg_4749_, v___y_4750_, v___y_4751_, v___y_4752_, v___y_4753_);
v___y_4756_ = _res.v0;
v___y_4757_ = _res.v1;
}
lean_inc(v_ref_4755_);
v___x_4758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4758_, 0, v_ref_4755_);
lean_ctor_set(v___x_4758_, 1, v___y_4756_);
v_tag_4759_ = 1;
struct lean_results_1 _res = {v___x_4758_, v_tag_4759_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg___boxed(lean_object* v_msg_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_, lean_object* v___y_4763_, lean_object* v___y_4764_, lean_object* v___y_4765_){
_start:
{
lean_object* v_res_4766_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(v_msg_4760_, v___y_4761_, v___y_4762_, v___y_4763_, v___y_4764_);
v_res_4766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4766_, 0, _res.v0);
}
lean_dec(v___y_4764_);
lean_dec_ref(v___y_4763_);
lean_dec(v___y_4762_);
lean_dec_ref(v___y_4761_);
return v_res_4766_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_4771_; lean_object* v___x_4772_; 
v___x_4771_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__1));
v___x_4772_ = l_Lean_stringToMessageData(v___x_4771_);
return v___x_4772_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg(lean_object* v_decVars_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_){
_start:
{
lean_object* v___y_4788_; lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; lean_object* v_cases_4800_; lean_object* v_size_4801_; lean_object* v___x_4802_; uint8_t v___x_4803_; 
v___x_4796_ = lean_box(0);
v___x_4797_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__0));
v___x_4798_ = l_Lean_Meta_Grind_Arith_Linear_instInhabitedCase_default;
v___x_4799_ = lean_st_ref_get(v___y_4774_);
v_cases_4800_ = lean_ctor_get(v___x_4799_, 0);
lean_inc_ref(v_cases_4800_);
lean_dec(v___x_4799_);
v_size_4801_ = lean_ctor_get(v_cases_4800_, 2);
lean_inc(v_size_4801_);
lean_dec_ref(v_cases_4800_);
v___x_4802_ = lean_unsigned_to_nat(0u);
v___x_4803_ = lean_nat_dec_lt(v___x_4802_, v_size_4801_);
if (v___x_4803_ == 0)
{
lean_object* v___x_4804_; lean_object* v___y_4805_; uint8_t v___y_4806_; 
v___x_4804_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(v___x_4804_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_);
v___y_4805_ = _res.v0;
v___y_4806_ = _res.v1;
}
if (v___y_4806_ == 0)
{
lean_object* v___x_4807_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0(v___x_4797_, v_decVars_4773_, v___x_4796_, v_size_4801_, v___x_4798_, v___y_4805_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_);
v___x_4807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4807_, 0, _res.v0);
}
lean_dec(v_size_4801_);
v___y_4788_ = v___x_4807_;
goto v___jp_4787_;
}
else
{
uint8_t v_tag_4808_; 
lean_dec(v_size_4801_);
v_tag_4808_ = 1;
struct lean_results_1 _res = {v___y_4805_, v_tag_4808_};
return _res;
}
}
else
{
lean_object* v___x_4809_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0(v___x_4797_, v_decVars_4773_, v___x_4796_, v_size_4801_, v___x_4798_, v___x_4796_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_);
v___x_4809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4809_, 0, _res.v0);
}
lean_dec(v_size_4801_);
v___y_4788_ = v___x_4809_;
goto v___jp_4787_;
}
v___jp_4787_:
{
if (lean_ptr_tag(v___y_4788_) == 0)
{
lean_object* v_a_4789_; 
v_a_4789_ = lean_ctor_get(v___y_4788_, 0);
lean_inc(v_a_4789_);
lean_dec_ref_known(v___y_4788_, 1);
if (lean_obj_tag(v_a_4789_) == 0)
{
lean_object* v_a_4790_; uint8_t v_tag_4791_; 
v_a_4790_ = lean_ctor_get(v_a_4789_, 0);
lean_inc(v_a_4790_);
lean_dec_ref_known(v_a_4789_, 1);
v_tag_4791_ = 0;
struct lean_results_1 _res = {v_a_4790_, v_tag_4791_};
return _res;
}
else
{
lean_dec_ref_known(v_a_4789_, 1);
goto _start;
}
}
else
{
lean_object* v_a_4794_; uint8_t v_tag_4795_; 
v_a_4794_ = lean_ctor_get(v___y_4788_, 0);
lean_inc(v_a_4794_);
lean_dec_ref_known(v___y_4788_, 1);
v_tag_4795_ = 1;
struct lean_results_1 _res = {v_a_4794_, v_tag_4795_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___boxed(lean_object* v_decVars_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_){
_start:
{
lean_object* v_res_4824_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg(v_decVars_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_, v___y_4822_);
v_res_4824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4824_, 0, _res.v0);
}
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
lean_dec(v___y_4820_);
lean_dec_ref(v___y_4819_);
lean_dec(v___y_4818_);
lean_dec_ref(v___y_4817_);
lean_dec(v___y_4816_);
lean_dec_ref(v___y_4815_);
lean_dec(v___y_4814_);
lean_dec(v___y_4813_);
lean_dec(v___y_4812_);
lean_dec(v___y_4811_);
lean_dec(v_decVars_4810_);
return v_res_4824_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__3(void){
_start:
{
lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4830_; lean_object* v___x_4831_; lean_object* v___x_4832_; lean_object* v___x_4833_; 
v___x_4828_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__2));
v___x_4829_ = lean_unsigned_to_nat(2u);
v___x_4830_ = lean_unsigned_to_nat(224u);
v___x_4831_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__1));
v___x_4832_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__0));
v___x_4833_ = l_mkPanicMessageWithDecl(v___x_4832_, v___x_4831_, v___x_4830_, v___x_4829_, v___x_4828_);
return v___x_4833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase(lean_object* v_decVars_4834_, lean_object* v_a_4835_, lean_object* v_a_4836_, lean_object* v_a_4837_, lean_object* v_a_4838_, lean_object* v_a_4839_, lean_object* v_a_4840_, lean_object* v_a_4841_, lean_object* v_a_4842_, lean_object* v_a_4843_, lean_object* v_a_4844_, lean_object* v_a_4845_, lean_object* v_a_4846_){
_start:
{
lean_object* v___y_4848_; uint8_t v___y_4849_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg(v_decVars_4834_, v_a_4835_, v_a_4836_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_, v_a_4843_, v_a_4844_, v_a_4845_, v_a_4846_);
v___y_4848_ = _res.v0;
v___y_4849_ = _res.v1;
}
if (v___y_4849_ == 0)
{
lean_object* v_fst_4850_; 
v_fst_4850_ = lean_ctor_get(v___y_4848_, 0);
lean_inc(v_fst_4850_);
lean_dec(v___y_4848_);
if (!lean_is_scalar(v_fst_4850_))
{
lean_object* v_val_4854_; uint8_t v_tag_4855_; 
v_val_4854_ = lean_ctor_get(v_fst_4850_, 0);
lean_inc(v_val_4854_);
lean_dec_ref_known(v_fst_4850_, 1);
v_tag_4855_ = 0;
struct lean_results_1 _res = {v_val_4854_, v_tag_4855_};
return _res;
}
else
{
lean_object* v___x_4851_; 
v___x_4851_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__3(v___x_4851_, v_a_4835_, v_a_4836_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_, v_a_4843_, v_a_4844_, v_a_4845_, v_a_4846_);
}
}
else
{
uint8_t v_tag_4856_; 
v_tag_4856_ = 1;
struct lean_results_1 _res = {v___y_4848_, v_tag_4856_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase___boxed(lean_object* v_decVars_4857_, lean_object* v_a_4858_, lean_object* v_a_4859_, lean_object* v_a_4860_, lean_object* v_a_4861_, lean_object* v_a_4862_, lean_object* v_a_4863_, lean_object* v_a_4864_, lean_object* v_a_4865_, lean_object* v_a_4866_, lean_object* v_a_4867_, lean_object* v_a_4868_, lean_object* v_a_4869_, lean_object* v_a_4870_){
_start:
{
lean_object* v_res_4871_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase(v_decVars_4857_, v_a_4858_, v_a_4859_, v_a_4860_, v_a_4861_, v_a_4862_, v_a_4863_, v_a_4864_, v_a_4865_, v_a_4866_, v_a_4867_, v_a_4868_, v_a_4869_);
v_res_4871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4871_, 0, _res.v0);
}
lean_dec(v_a_4869_);
lean_dec_ref(v_a_4868_);
lean_dec(v_a_4867_);
lean_dec_ref(v_a_4866_);
lean_dec(v_a_4865_);
lean_dec_ref(v_a_4864_);
lean_dec(v_a_4863_);
lean_dec_ref(v_a_4862_);
lean_dec(v_a_4861_);
lean_dec(v_a_4860_);
lean_dec(v_a_4859_);
lean_dec(v_a_4858_);
lean_dec(v_decVars_4857_);
return v_res_4871_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0(lean_object* v_00_u03b2_4872_, lean_object* v_k_4873_, lean_object* v_t_4874_){
_start:
{
uint8_t v___x_4875_; 
v___x_4875_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___redArg(v_k_4873_, v_t_4874_);
return v___x_4875_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0___boxed(lean_object* v_00_u03b2_4876_, lean_object* v_k_4877_, lean_object* v_t_4878_){
_start:
{
uint8_t v_res_4879_; lean_object* v_r_4880_; 
v_res_4879_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__0(v_00_u03b2_4876_, v_k_4877_, v_t_4878_);
lean_dec(v_t_4878_);
lean_dec(v_k_4877_);
v_r_4880_ = lean_box(v_res_4879_);
return v_r_4880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1(lean_object* v_00_u03b1_4881_, lean_object* v_msg_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_, lean_object* v___y_4888_, lean_object* v___y_4889_, lean_object* v___y_4890_, lean_object* v___y_4891_, lean_object* v___y_4892_, lean_object* v___y_4893_, lean_object* v___y_4894_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(v_msg_4882_, v___y_4891_, v___y_4892_, v___y_4893_, v___y_4894_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___boxed(lean_object* v_00_u03b1_4898_, lean_object* v_msg_4899_, lean_object* v___y_4900_, lean_object* v___y_4901_, lean_object* v___y_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_, lean_object* v___y_4908_, lean_object* v___y_4909_, lean_object* v___y_4910_, lean_object* v___y_4911_, lean_object* v___y_4912_){
_start:
{
lean_object* v_res_4913_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1(v_00_u03b1_4898_, v_msg_4899_, v___y_4900_, v___y_4901_, v___y_4902_, v___y_4903_, v___y_4904_, v___y_4905_, v___y_4906_, v___y_4907_, v___y_4908_, v___y_4909_, v___y_4910_, v___y_4911_);
v_res_4913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4913_, 0, _res.v0);
}
lean_dec(v___y_4911_);
lean_dec_ref(v___y_4910_);
lean_dec(v___y_4909_);
lean_dec_ref(v___y_4908_);
lean_dec(v___y_4907_);
lean_dec_ref(v___y_4906_);
lean_dec(v___y_4905_);
lean_dec_ref(v___y_4904_);
lean_dec(v___y_4903_);
lean_dec(v___y_4902_);
lean_dec(v___y_4901_);
lean_dec(v___y_4900_);
return v_res_4913_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2(lean_object* v_decVars_4914_, lean_object* v_inst_4915_, lean_object* v_a_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_, lean_object* v___y_4920_, lean_object* v___y_4921_, lean_object* v___y_4922_, lean_object* v___y_4923_, lean_object* v___y_4924_, lean_object* v___y_4925_, lean_object* v___y_4926_, lean_object* v___y_4927_, lean_object* v___y_4928_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg(v_decVars_4914_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_, v___y_4925_, v___y_4926_, v___y_4927_, v___y_4928_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___boxed(lean_object* v_decVars_4932_, lean_object* v_inst_4933_, lean_object* v_a_4934_, lean_object* v___y_4935_, lean_object* v___y_4936_, lean_object* v___y_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_, lean_object* v___y_4943_, lean_object* v___y_4944_, lean_object* v___y_4945_, lean_object* v___y_4946_, lean_object* v___y_4947_){
_start:
{
lean_object* v_res_4948_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2(v_decVars_4932_, v_inst_4933_, v_a_4934_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_, v___y_4943_, v___y_4944_, v___y_4945_, v___y_4946_);
v_res_4948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4948_, 0, _res.v0);
}
lean_dec(v___y_4946_);
lean_dec_ref(v___y_4945_);
lean_dec(v___y_4944_);
lean_dec_ref(v___y_4943_);
lean_dec(v___y_4942_);
lean_dec_ref(v___y_4941_);
lean_dec(v___y_4940_);
lean_dec_ref(v___y_4939_);
lean_dec(v___y_4938_);
lean_dec(v___y_4937_);
lean_dec(v___y_4936_);
lean_dec(v___y_4935_);
lean_dec_ref(v_a_4934_);
lean_dec(v_decVars_4932_);
return v_res_4948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0(lean_object* v_cls_4949_, lean_object* v_____do__lift_4950_, lean_object* v___y_4951_, lean_object* v___y_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_, lean_object* v___y_4955_, lean_object* v___y_4956_, lean_object* v___y_4957_, lean_object* v___y_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_){
_start:
{
lean_object* v_toCold_4964_; lean_object* v_options_4965_; uint8_t v_hasTrace_4966_; 
v_toCold_4964_ = lean_ctor_get(v___y_4961_, 0);
v_options_4965_ = lean_ctor_get(v_toCold_4964_, 2);
v_hasTrace_4966_ = lean_ctor_get_uint8(v_options_4965_, sizeof(void*)*1);
if (v_hasTrace_4966_ == 0)
{
uint8_t v_tag_4967_; lean_object* v___x_4968_; 
lean_dec(v_cls_4949_);
v_tag_4967_ = 0;
v___x_4968_ = lean_box(v_hasTrace_4966_);
struct lean_results_1 _res = {v___x_4968_, v_tag_4967_};
return _res;
}
else
{
lean_object* v___x_4969_; lean_object* v___x_4970_; uint8_t v___x_4971_; uint8_t v_tag_4972_; lean_object* v___x_4973_; 
v___x_4969_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
v___x_4970_ = l_Lean_Name_append(v___x_4969_, v_cls_4949_);
v___x_4971_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_4950_, v_options_4965_, v___x_4970_);
lean_dec(v___x_4970_);
v_tag_4972_ = 0;
v___x_4973_ = lean_box(v___x_4971_);
struct lean_results_1 _res = {v___x_4973_, v_tag_4972_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0___boxed(lean_object* v_cls_4974_, lean_object* v_____do__lift_4975_, lean_object* v___y_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_, lean_object* v___y_4979_, lean_object* v___y_4980_, lean_object* v___y_4981_, lean_object* v___y_4982_, lean_object* v___y_4983_, lean_object* v___y_4984_, lean_object* v___y_4985_, lean_object* v___y_4986_, lean_object* v___y_4987_, lean_object* v___y_4988_){
_start:
{
lean_object* v_res_4989_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0(v_cls_4974_, v_____do__lift_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_, v___y_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_);
v_res_4989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4989_, 0, _res.v0);
}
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
lean_dec(v___y_4976_);
lean_dec_ref(v_____do__lift_4975_);
return v_res_4989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__1(lean_object* v___y_4990_, lean_object* v_a_4991_, lean_object* v_s_4992_){
_start:
{
lean_object* v_structs_4993_; lean_object* v_typeIdOf_4994_; lean_object* v_exprToStructId_4995_; lean_object* v_exprToStructIdEntries_4996_; lean_object* v_forbiddenNatModules_4997_; lean_object* v_natStructs_4998_; lean_object* v_natTypeIdOf_4999_; lean_object* v_exprToNatStructId_5000_; lean_object* v___x_5001_; uint8_t v___x_5002_; 
v_structs_4993_ = lean_ctor_get(v_s_4992_, 0);
v_typeIdOf_4994_ = lean_ctor_get(v_s_4992_, 1);
v_exprToStructId_4995_ = lean_ctor_get(v_s_4992_, 2);
v_exprToStructIdEntries_4996_ = lean_ctor_get(v_s_4992_, 3);
v_forbiddenNatModules_4997_ = lean_ctor_get(v_s_4992_, 4);
v_natStructs_4998_ = lean_ctor_get(v_s_4992_, 5);
v_natTypeIdOf_4999_ = lean_ctor_get(v_s_4992_, 6);
v_exprToNatStructId_5000_ = lean_ctor_get(v_s_4992_, 7);
v___x_5001_ = lean_array_get_size(v_structs_4993_);
v___x_5002_ = lean_nat_dec_lt(v___y_4990_, v___x_5001_);
if (v___x_5002_ == 0)
{
lean_dec_ref(v_a_4991_);
return v_s_4992_;
}
else
{
lean_object* v___x_5004_; uint8_t v_isShared_5005_; uint8_t v_isSharedCheck_5013_; 
lean_inc_ref(v_exprToNatStructId_5000_);
lean_inc_ref(v_natTypeIdOf_4999_);
lean_inc_ref(v_natStructs_4998_);
lean_inc_ref(v_forbiddenNatModules_4997_);
lean_inc_ref(v_exprToStructIdEntries_4996_);
lean_inc_ref(v_exprToStructId_4995_);
lean_inc_ref(v_typeIdOf_4994_);
lean_inc_ref(v_structs_4993_);
v_isSharedCheck_5013_ = !lean_is_exclusive(v_s_4992_);
if (v_isSharedCheck_5013_ == 0)
{
lean_object* v_unused_5014_; lean_object* v_unused_5015_; lean_object* v_unused_5016_; lean_object* v_unused_5017_; lean_object* v_unused_5018_; lean_object* v_unused_5019_; lean_object* v_unused_5020_; lean_object* v_unused_5021_; 
v_unused_5014_ = lean_ctor_get(v_s_4992_, 7);
lean_dec(v_unused_5014_);
v_unused_5015_ = lean_ctor_get(v_s_4992_, 6);
lean_dec(v_unused_5015_);
v_unused_5016_ = lean_ctor_get(v_s_4992_, 5);
lean_dec(v_unused_5016_);
v_unused_5017_ = lean_ctor_get(v_s_4992_, 4);
lean_dec(v_unused_5017_);
v_unused_5018_ = lean_ctor_get(v_s_4992_, 3);
lean_dec(v_unused_5018_);
v_unused_5019_ = lean_ctor_get(v_s_4992_, 2);
lean_dec(v_unused_5019_);
v_unused_5020_ = lean_ctor_get(v_s_4992_, 1);
lean_dec(v_unused_5020_);
v_unused_5021_ = lean_ctor_get(v_s_4992_, 0);
lean_dec(v_unused_5021_);
v___x_5004_ = v_s_4992_;
v_isShared_5005_ = v_isSharedCheck_5013_;
goto v_resetjp_5003_;
}
else
{
lean_dec(v_s_4992_);
v___x_5004_ = lean_box(0);
v_isShared_5005_ = v_isSharedCheck_5013_;
goto v_resetjp_5003_;
}
v_resetjp_5003_:
{
lean_object* v_saved_5006_; lean_object* v___x_5007_; lean_object* v_xs_x27_5008_; lean_object* v___x_5009_; lean_object* v___x_5011_; 
v_saved_5006_ = lean_ctor_get(v_a_4991_, 2);
lean_inc_ref(v_saved_5006_);
lean_dec_ref(v_a_4991_);
v___x_5007_ = lean_box(0);
v_xs_x27_5008_ = lean_array_fset(v_structs_4993_, v___y_4990_, v___x_5007_);
v___x_5009_ = lean_array_fset(v_xs_x27_5008_, v___y_4990_, v_saved_5006_);
if (v_isShared_5005_ == 0)
{
lean_ctor_set(v___x_5004_, 0, v___x_5009_);
v___x_5011_ = v___x_5004_;
goto v_reusejp_5010_;
}
else
{
lean_object* v_reuseFailAlloc_5012_; 
v_reuseFailAlloc_5012_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_5012_, 0, v___x_5009_);
lean_ctor_set(v_reuseFailAlloc_5012_, 1, v_typeIdOf_4994_);
lean_ctor_set(v_reuseFailAlloc_5012_, 2, v_exprToStructId_4995_);
lean_ctor_set(v_reuseFailAlloc_5012_, 3, v_exprToStructIdEntries_4996_);
lean_ctor_set(v_reuseFailAlloc_5012_, 4, v_forbiddenNatModules_4997_);
lean_ctor_set(v_reuseFailAlloc_5012_, 5, v_natStructs_4998_);
lean_ctor_set(v_reuseFailAlloc_5012_, 6, v_natTypeIdOf_4999_);
lean_ctor_set(v_reuseFailAlloc_5012_, 7, v_exprToNatStructId_5000_);
v___x_5011_ = v_reuseFailAlloc_5012_;
goto v_reusejp_5010_;
}
v_reusejp_5010_:
{
return v___x_5011_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__1___boxed(lean_object* v___y_5022_, lean_object* v_a_5023_, lean_object* v_s_5024_){
_start:
{
lean_object* v_res_5025_; 
v_res_5025_ = l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__1(v___y_5022_, v_a_5023_, v_s_5024_);
lean_dec(v___y_5022_);
return v_res_5025_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__4(lean_object* v_a_5026_, lean_object* v_a_5027_){
_start:
{
if (!lean_is_scalar(v_a_5026_))
{
lean_object* v_head_5029_; lean_object* v_tail_5030_; lean_object* v___x_5032_; uint8_t v_isShared_5033_; uint8_t v_isSharedCheck_5038_; 
v_head_5029_ = lean_ctor_get(v_a_5026_, 0);
v_tail_5030_ = lean_ctor_get(v_a_5026_, 1);
v_isSharedCheck_5038_ = !lean_is_exclusive(v_a_5026_);
if (v_isSharedCheck_5038_ == 0)
{
v___x_5032_ = v_a_5026_;
v_isShared_5033_ = v_isSharedCheck_5038_;
goto v_resetjp_5031_;
}
else
{
lean_inc(v_tail_5030_);
lean_inc(v_head_5029_);
lean_dec(v_a_5026_);
v___x_5032_ = lean_box(0);
v_isShared_5033_ = v_isSharedCheck_5038_;
goto v_resetjp_5031_;
}
v_resetjp_5031_:
{
lean_object* v___x_5035_; 
if (v_isShared_5033_ == 0)
{
lean_ctor_set(v___x_5032_, 1, v_a_5027_);
v___x_5035_ = v___x_5032_;
goto v_reusejp_5034_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_head_5029_);
lean_ctor_set(v_reuseFailAlloc_5037_, 1, v_a_5027_);
v___x_5035_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5034_;
}
v_reusejp_5034_:
{
v_a_5026_ = v_tail_5030_;
v_a_5027_ = v___x_5035_;
goto _start;
}
}
}
else
{
lean_object* v___x_5028_; 
v___x_5028_ = l_List_reverse___redArg(v_a_5027_);
return v___x_5028_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__6(lean_object* v_a_5039_, lean_object* v_a_5040_){
_start:
{
if (!lean_is_scalar(v_a_5039_))
{
lean_object* v_head_5042_; lean_object* v_tail_5043_; lean_object* v___x_5045_; uint8_t v_isShared_5046_; uint8_t v_isSharedCheck_5052_; 
v_head_5042_ = lean_ctor_get(v_a_5039_, 0);
v_tail_5043_ = lean_ctor_get(v_a_5039_, 1);
v_isSharedCheck_5052_ = !lean_is_exclusive(v_a_5039_);
if (v_isSharedCheck_5052_ == 0)
{
v___x_5045_ = v_a_5039_;
v_isShared_5046_ = v_isSharedCheck_5052_;
goto v_resetjp_5044_;
}
else
{
lean_inc(v_tail_5043_);
lean_inc(v_head_5042_);
lean_dec(v_a_5039_);
v___x_5045_ = lean_box(0);
v_isShared_5046_ = v_isSharedCheck_5052_;
goto v_resetjp_5044_;
}
v_resetjp_5044_:
{
lean_object* v_fvarId_5047_; lean_object* v___x_5049_; 
v_fvarId_5047_ = lean_ctor_get(v_head_5042_, 1);
lean_inc(v_fvarId_5047_);
lean_dec(v_head_5042_);
if (v_isShared_5046_ == 0)
{
lean_ctor_set(v___x_5045_, 1, v_a_5040_);
lean_ctor_set(v___x_5045_, 0, v_fvarId_5047_);
v___x_5049_ = v___x_5045_;
goto v_reusejp_5048_;
}
else
{
lean_object* v_reuseFailAlloc_5051_; 
v_reuseFailAlloc_5051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5051_, 0, v_fvarId_5047_);
lean_ctor_set(v_reuseFailAlloc_5051_, 1, v_a_5040_);
v___x_5049_ = v_reuseFailAlloc_5051_;
goto v_reusejp_5048_;
}
v_reusejp_5048_:
{
v_a_5039_ = v_tail_5043_;
v_a_5040_ = v___x_5049_;
goto _start;
}
}
}
else
{
lean_object* v___x_5041_; 
v___x_5041_ = l_List_reverse___redArg(v_a_5040_);
return v___x_5041_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__1_spec__1(lean_object* v_init_5053_, lean_object* v_x_5054_){
_start:
{
if (!lean_is_scalar(v_x_5054_))
{
lean_object* v_k_5055_; lean_object* v_l_5056_; lean_object* v_r_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; 
v_k_5055_ = lean_ctor_get(v_x_5054_, 1);
lean_inc(v_k_5055_);
v_l_5056_ = lean_ctor_get(v_x_5054_, 3);
lean_inc(v_l_5056_);
v_r_5057_ = lean_ctor_get(v_x_5054_, 4);
lean_inc(v_r_5057_);
lean_dec_ref_known(v_x_5054_, 5);
v___x_5058_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__1_spec__1(v_init_5053_, v_l_5056_);
v___x_5059_ = lean_array_push(v___x_5058_, v_k_5055_);
v_init_5053_ = v___x_5059_;
v_x_5054_ = v_r_5057_;
goto _start;
}
else
{
return v_init_5053_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg(lean_object* v_k_5061_, lean_object* v_t_5062_){
_start:
{
if (!lean_is_scalar(v_t_5062_))
{
lean_object* v_k_5063_; lean_object* v_v_5064_; lean_object* v_l_5065_; lean_object* v_r_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5693_; 
v_k_5063_ = lean_ctor_get(v_t_5062_, 1);
v_v_5064_ = lean_ctor_get(v_t_5062_, 2);
v_l_5065_ = lean_ctor_get(v_t_5062_, 3);
v_r_5066_ = lean_ctor_get(v_t_5062_, 4);
v_isSharedCheck_5693_ = !lean_is_exclusive(v_t_5062_);
if (v_isSharedCheck_5693_ == 0)
{
lean_object* v_unused_5694_; 
v_unused_5694_ = lean_ctor_get(v_t_5062_, 0);
lean_dec(v_unused_5694_);
v___x_5068_ = v_t_5062_;
v_isShared_5069_ = v_isSharedCheck_5693_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_r_5066_);
lean_inc(v_l_5065_);
lean_inc(v_v_5064_);
lean_inc(v_k_5063_);
lean_dec(v_t_5062_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5693_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
uint8_t v___x_5070_; 
v___x_5070_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_5061_, v_k_5063_);
switch(v___x_5070_)
{
case 0:
{
lean_object* v_impl_5071_; lean_object* v___x_5072_; 
v_impl_5071_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg(v_k_5061_, v_l_5065_);
v___x_5072_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_5071_))
{
if (!lean_is_scalar(v_r_5066_))
{
lean_object* v_size_5073_; lean_object* v_size_5074_; lean_object* v_k_5075_; lean_object* v_v_5076_; lean_object* v_l_5077_; lean_object* v_r_5078_; lean_object* v___x_5079_; lean_object* v___x_5080_; uint8_t v___x_5081_; 
v_size_5073_ = lean_ctor_get(v_impl_5071_, 0);
v_size_5074_ = lean_ctor_get(v_r_5066_, 0);
v_k_5075_ = lean_ctor_get(v_r_5066_, 1);
v_v_5076_ = lean_ctor_get(v_r_5066_, 2);
v_l_5077_ = lean_ctor_get(v_r_5066_, 3);
lean_inc(v_l_5077_);
v_r_5078_ = lean_ctor_get(v_r_5066_, 4);
v___x_5079_ = lean_unsigned_to_nat(3u);
v___x_5080_ = lean_nat_mul(v___x_5079_, v_size_5073_);
v___x_5081_ = lean_nat_dec_lt(v___x_5080_, v_size_5074_);
lean_dec(v___x_5080_);
if (v___x_5081_ == 0)
{
lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5085_; 
lean_dec(v_l_5077_);
v___x_5082_ = lean_nat_add(v___x_5072_, v_size_5073_);
v___x_5083_ = lean_nat_add(v___x_5082_, v_size_5074_);
lean_dec(v___x_5082_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 3, v_impl_5071_);
lean_ctor_set(v___x_5068_, 0, v___x_5083_);
v___x_5085_ = v___x_5068_;
goto v_reusejp_5084_;
}
else
{
lean_object* v_reuseFailAlloc_5086_; 
v_reuseFailAlloc_5086_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5086_, 0, v___x_5083_);
lean_ctor_set(v_reuseFailAlloc_5086_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5086_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5086_, 3, v_impl_5071_);
lean_ctor_set(v_reuseFailAlloc_5086_, 4, v_r_5066_);
v___x_5085_ = v_reuseFailAlloc_5086_;
goto v_reusejp_5084_;
}
v_reusejp_5084_:
{
return v___x_5085_;
}
}
else
{
lean_object* v___x_5088_; uint8_t v_isShared_5089_; uint8_t v_isSharedCheck_5141_; 
lean_inc(v_r_5078_);
lean_inc(v_v_5076_);
lean_inc(v_k_5075_);
lean_inc(v_size_5074_);
v_isSharedCheck_5141_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5141_ == 0)
{
lean_object* v_unused_5142_; lean_object* v_unused_5143_; lean_object* v_unused_5144_; lean_object* v_unused_5145_; lean_object* v_unused_5146_; 
v_unused_5142_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5142_);
v_unused_5143_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5143_);
v_unused_5144_ = lean_ctor_get(v_r_5066_, 2);
lean_dec(v_unused_5144_);
v_unused_5145_ = lean_ctor_get(v_r_5066_, 1);
lean_dec(v_unused_5145_);
v_unused_5146_ = lean_ctor_get(v_r_5066_, 0);
lean_dec(v_unused_5146_);
v___x_5088_ = v_r_5066_;
v_isShared_5089_ = v_isSharedCheck_5141_;
goto v_resetjp_5087_;
}
else
{
lean_dec(v_r_5066_);
v___x_5088_ = lean_box(0);
v_isShared_5089_ = v_isSharedCheck_5141_;
goto v_resetjp_5087_;
}
v_resetjp_5087_:
{
lean_object* v_size_5090_; lean_object* v_k_5091_; lean_object* v_v_5092_; lean_object* v_l_5093_; lean_object* v_r_5094_; lean_object* v_size_5095_; lean_object* v___x_5096_; lean_object* v___x_5097_; uint8_t v___x_5098_; 
v_size_5090_ = lean_ctor_get(v_l_5077_, 0);
v_k_5091_ = lean_ctor_get(v_l_5077_, 1);
v_v_5092_ = lean_ctor_get(v_l_5077_, 2);
v_l_5093_ = lean_ctor_get(v_l_5077_, 3);
v_r_5094_ = lean_ctor_get(v_l_5077_, 4);
v_size_5095_ = lean_ctor_get(v_r_5078_, 0);
v___x_5096_ = lean_unsigned_to_nat(2u);
v___x_5097_ = lean_nat_mul(v___x_5096_, v_size_5095_);
v___x_5098_ = lean_nat_dec_lt(v_size_5090_, v___x_5097_);
lean_dec(v___x_5097_);
if (v___x_5098_ == 0)
{
lean_object* v___x_5100_; uint8_t v_isShared_5101_; uint8_t v_isSharedCheck_5126_; 
lean_inc(v_r_5094_);
lean_inc(v_l_5093_);
lean_inc(v_v_5092_);
lean_inc(v_k_5091_);
v_isSharedCheck_5126_ = !lean_is_exclusive(v_l_5077_);
if (v_isSharedCheck_5126_ == 0)
{
lean_object* v_unused_5127_; lean_object* v_unused_5128_; lean_object* v_unused_5129_; lean_object* v_unused_5130_; lean_object* v_unused_5131_; 
v_unused_5127_ = lean_ctor_get(v_l_5077_, 4);
lean_dec(v_unused_5127_);
v_unused_5128_ = lean_ctor_get(v_l_5077_, 3);
lean_dec(v_unused_5128_);
v_unused_5129_ = lean_ctor_get(v_l_5077_, 2);
lean_dec(v_unused_5129_);
v_unused_5130_ = lean_ctor_get(v_l_5077_, 1);
lean_dec(v_unused_5130_);
v_unused_5131_ = lean_ctor_get(v_l_5077_, 0);
lean_dec(v_unused_5131_);
v___x_5100_ = v_l_5077_;
v_isShared_5101_ = v_isSharedCheck_5126_;
goto v_resetjp_5099_;
}
else
{
lean_dec(v_l_5077_);
v___x_5100_ = lean_box(0);
v_isShared_5101_ = v_isSharedCheck_5126_;
goto v_resetjp_5099_;
}
v_resetjp_5099_:
{
lean_object* v___x_5102_; lean_object* v___x_5103_; lean_object* v___y_5105_; lean_object* v___y_5106_; lean_object* v___y_5107_; lean_object* v___y_5116_; 
v___x_5102_ = lean_nat_add(v___x_5072_, v_size_5073_);
v___x_5103_ = lean_nat_add(v___x_5102_, v_size_5074_);
lean_dec(v_size_5074_);
if (!lean_is_scalar(v_l_5093_))
{
lean_object* v_size_5124_; 
v_size_5124_ = lean_ctor_get(v_l_5093_, 0);
lean_inc(v_size_5124_);
v___y_5116_ = v_size_5124_;
goto v___jp_5115_;
}
else
{
lean_object* v___x_5125_; 
v___x_5125_ = lean_unsigned_to_nat(0u);
v___y_5116_ = v___x_5125_;
goto v___jp_5115_;
}
v___jp_5104_:
{
lean_object* v___x_5108_; lean_object* v___x_5110_; 
v___x_5108_ = lean_nat_add(v___y_5106_, v___y_5107_);
lean_dec(v___y_5107_);
lean_dec(v___y_5106_);
if (v_isShared_5101_ == 0)
{
lean_ctor_set(v___x_5100_, 4, v_r_5078_);
lean_ctor_set(v___x_5100_, 3, v_r_5094_);
lean_ctor_set(v___x_5100_, 2, v_v_5076_);
lean_ctor_set(v___x_5100_, 1, v_k_5075_);
lean_ctor_set(v___x_5100_, 0, v___x_5108_);
v___x_5110_ = v___x_5100_;
goto v_reusejp_5109_;
}
else
{
lean_object* v_reuseFailAlloc_5114_; 
v_reuseFailAlloc_5114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5114_, 0, v___x_5108_);
lean_ctor_set(v_reuseFailAlloc_5114_, 1, v_k_5075_);
lean_ctor_set(v_reuseFailAlloc_5114_, 2, v_v_5076_);
lean_ctor_set(v_reuseFailAlloc_5114_, 3, v_r_5094_);
lean_ctor_set(v_reuseFailAlloc_5114_, 4, v_r_5078_);
v___x_5110_ = v_reuseFailAlloc_5114_;
goto v_reusejp_5109_;
}
v_reusejp_5109_:
{
lean_object* v___x_5112_; 
if (v_isShared_5089_ == 0)
{
lean_ctor_set(v___x_5088_, 4, v___x_5110_);
lean_ctor_set(v___x_5088_, 3, v___y_5105_);
lean_ctor_set(v___x_5088_, 2, v_v_5092_);
lean_ctor_set(v___x_5088_, 1, v_k_5091_);
lean_ctor_set(v___x_5088_, 0, v___x_5103_);
v___x_5112_ = v___x_5088_;
goto v_reusejp_5111_;
}
else
{
lean_object* v_reuseFailAlloc_5113_; 
v_reuseFailAlloc_5113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5113_, 0, v___x_5103_);
lean_ctor_set(v_reuseFailAlloc_5113_, 1, v_k_5091_);
lean_ctor_set(v_reuseFailAlloc_5113_, 2, v_v_5092_);
lean_ctor_set(v_reuseFailAlloc_5113_, 3, v___y_5105_);
lean_ctor_set(v_reuseFailAlloc_5113_, 4, v___x_5110_);
v___x_5112_ = v_reuseFailAlloc_5113_;
goto v_reusejp_5111_;
}
v_reusejp_5111_:
{
return v___x_5112_;
}
}
}
v___jp_5115_:
{
lean_object* v___x_5117_; lean_object* v___x_5119_; 
v___x_5117_ = lean_nat_add(v___x_5102_, v___y_5116_);
lean_dec(v___y_5116_);
lean_dec(v___x_5102_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_l_5093_);
lean_ctor_set(v___x_5068_, 3, v_impl_5071_);
lean_ctor_set(v___x_5068_, 0, v___x_5117_);
v___x_5119_ = v___x_5068_;
goto v_reusejp_5118_;
}
else
{
lean_object* v_reuseFailAlloc_5123_; 
v_reuseFailAlloc_5123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5123_, 0, v___x_5117_);
lean_ctor_set(v_reuseFailAlloc_5123_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5123_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5123_, 3, v_impl_5071_);
lean_ctor_set(v_reuseFailAlloc_5123_, 4, v_l_5093_);
v___x_5119_ = v_reuseFailAlloc_5123_;
goto v_reusejp_5118_;
}
v_reusejp_5118_:
{
lean_object* v___x_5120_; 
v___x_5120_ = lean_nat_add(v___x_5072_, v_size_5095_);
if (!lean_is_scalar(v_r_5094_))
{
lean_object* v_size_5121_; 
v_size_5121_ = lean_ctor_get(v_r_5094_, 0);
lean_inc(v_size_5121_);
v___y_5105_ = v___x_5119_;
v___y_5106_ = v___x_5120_;
v___y_5107_ = v_size_5121_;
goto v___jp_5104_;
}
else
{
lean_object* v___x_5122_; 
v___x_5122_ = lean_unsigned_to_nat(0u);
v___y_5105_ = v___x_5119_;
v___y_5106_ = v___x_5120_;
v___y_5107_ = v___x_5122_;
goto v___jp_5104_;
}
}
}
}
}
else
{
lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; lean_object* v___x_5136_; 
v___x_5132_ = lean_nat_add(v___x_5072_, v_size_5073_);
v___x_5133_ = lean_nat_add(v___x_5132_, v_size_5074_);
lean_dec(v_size_5074_);
v___x_5134_ = lean_nat_add(v___x_5132_, v_size_5090_);
lean_dec(v___x_5132_);
if (v_isShared_5089_ == 0)
{
lean_ctor_set(v___x_5088_, 4, v_l_5077_);
lean_ctor_set(v___x_5088_, 3, v_impl_5071_);
lean_ctor_set(v___x_5088_, 2, v_v_5064_);
lean_ctor_set(v___x_5088_, 1, v_k_5063_);
lean_ctor_set(v___x_5088_, 0, v___x_5134_);
v___x_5136_ = v___x_5088_;
goto v_reusejp_5135_;
}
else
{
lean_object* v_reuseFailAlloc_5140_; 
v_reuseFailAlloc_5140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5140_, 0, v___x_5134_);
lean_ctor_set(v_reuseFailAlloc_5140_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5140_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5140_, 3, v_impl_5071_);
lean_ctor_set(v_reuseFailAlloc_5140_, 4, v_l_5077_);
v___x_5136_ = v_reuseFailAlloc_5140_;
goto v_reusejp_5135_;
}
v_reusejp_5135_:
{
lean_object* v___x_5138_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_r_5078_);
lean_ctor_set(v___x_5068_, 3, v___x_5136_);
lean_ctor_set(v___x_5068_, 2, v_v_5076_);
lean_ctor_set(v___x_5068_, 1, v_k_5075_);
lean_ctor_set(v___x_5068_, 0, v___x_5133_);
v___x_5138_ = v___x_5068_;
goto v_reusejp_5137_;
}
else
{
lean_object* v_reuseFailAlloc_5139_; 
v_reuseFailAlloc_5139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5139_, 0, v___x_5133_);
lean_ctor_set(v_reuseFailAlloc_5139_, 1, v_k_5075_);
lean_ctor_set(v_reuseFailAlloc_5139_, 2, v_v_5076_);
lean_ctor_set(v_reuseFailAlloc_5139_, 3, v___x_5136_);
lean_ctor_set(v_reuseFailAlloc_5139_, 4, v_r_5078_);
v___x_5138_ = v_reuseFailAlloc_5139_;
goto v_reusejp_5137_;
}
v_reusejp_5137_:
{
return v___x_5138_;
}
}
}
}
}
}
else
{
lean_object* v_size_5147_; lean_object* v___x_5148_; lean_object* v___x_5150_; 
v_size_5147_ = lean_ctor_get(v_impl_5071_, 0);
v___x_5148_ = lean_nat_add(v___x_5072_, v_size_5147_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 3, v_impl_5071_);
lean_ctor_set(v___x_5068_, 0, v___x_5148_);
v___x_5150_ = v___x_5068_;
goto v_reusejp_5149_;
}
else
{
lean_object* v_reuseFailAlloc_5151_; 
v_reuseFailAlloc_5151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5151_, 0, v___x_5148_);
lean_ctor_set(v_reuseFailAlloc_5151_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5151_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5151_, 3, v_impl_5071_);
lean_ctor_set(v_reuseFailAlloc_5151_, 4, v_r_5066_);
v___x_5150_ = v_reuseFailAlloc_5151_;
goto v_reusejp_5149_;
}
v_reusejp_5149_:
{
return v___x_5150_;
}
}
}
else
{
if (!lean_is_scalar(v_r_5066_))
{
lean_object* v_l_5152_; 
v_l_5152_ = lean_ctor_get(v_r_5066_, 3);
lean_inc(v_l_5152_);
if (!lean_is_scalar(v_l_5152_))
{
lean_object* v_r_5153_; 
v_r_5153_ = lean_ctor_get(v_r_5066_, 4);
lean_inc(v_r_5153_);
if (!lean_is_scalar(v_r_5153_))
{
lean_object* v_size_5154_; lean_object* v_k_5155_; lean_object* v_v_5156_; lean_object* v___x_5158_; uint8_t v_isShared_5159_; uint8_t v_isSharedCheck_5169_; 
v_size_5154_ = lean_ctor_get(v_r_5066_, 0);
v_k_5155_ = lean_ctor_get(v_r_5066_, 1);
v_v_5156_ = lean_ctor_get(v_r_5066_, 2);
v_isSharedCheck_5169_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5169_ == 0)
{
lean_object* v_unused_5170_; lean_object* v_unused_5171_; 
v_unused_5170_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5170_);
v_unused_5171_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5171_);
v___x_5158_ = v_r_5066_;
v_isShared_5159_ = v_isSharedCheck_5169_;
goto v_resetjp_5157_;
}
else
{
lean_inc(v_v_5156_);
lean_inc(v_k_5155_);
lean_inc(v_size_5154_);
lean_dec(v_r_5066_);
v___x_5158_ = lean_box(0);
v_isShared_5159_ = v_isSharedCheck_5169_;
goto v_resetjp_5157_;
}
v_resetjp_5157_:
{
lean_object* v_size_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; lean_object* v___x_5164_; 
v_size_5160_ = lean_ctor_get(v_l_5152_, 0);
v___x_5161_ = lean_nat_add(v___x_5072_, v_size_5154_);
lean_dec(v_size_5154_);
v___x_5162_ = lean_nat_add(v___x_5072_, v_size_5160_);
if (v_isShared_5159_ == 0)
{
lean_ctor_set(v___x_5158_, 4, v_l_5152_);
lean_ctor_set(v___x_5158_, 3, v_impl_5071_);
lean_ctor_set(v___x_5158_, 2, v_v_5064_);
lean_ctor_set(v___x_5158_, 1, v_k_5063_);
lean_ctor_set(v___x_5158_, 0, v___x_5162_);
v___x_5164_ = v___x_5158_;
goto v_reusejp_5163_;
}
else
{
lean_object* v_reuseFailAlloc_5168_; 
v_reuseFailAlloc_5168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5168_, 0, v___x_5162_);
lean_ctor_set(v_reuseFailAlloc_5168_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5168_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5168_, 3, v_impl_5071_);
lean_ctor_set(v_reuseFailAlloc_5168_, 4, v_l_5152_);
v___x_5164_ = v_reuseFailAlloc_5168_;
goto v_reusejp_5163_;
}
v_reusejp_5163_:
{
lean_object* v___x_5166_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_r_5153_);
lean_ctor_set(v___x_5068_, 3, v___x_5164_);
lean_ctor_set(v___x_5068_, 2, v_v_5156_);
lean_ctor_set(v___x_5068_, 1, v_k_5155_);
lean_ctor_set(v___x_5068_, 0, v___x_5161_);
v___x_5166_ = v___x_5068_;
goto v_reusejp_5165_;
}
else
{
lean_object* v_reuseFailAlloc_5167_; 
v_reuseFailAlloc_5167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5167_, 0, v___x_5161_);
lean_ctor_set(v_reuseFailAlloc_5167_, 1, v_k_5155_);
lean_ctor_set(v_reuseFailAlloc_5167_, 2, v_v_5156_);
lean_ctor_set(v_reuseFailAlloc_5167_, 3, v___x_5164_);
lean_ctor_set(v_reuseFailAlloc_5167_, 4, v_r_5153_);
v___x_5166_ = v_reuseFailAlloc_5167_;
goto v_reusejp_5165_;
}
v_reusejp_5165_:
{
return v___x_5166_;
}
}
}
}
else
{
lean_object* v_k_5172_; lean_object* v_v_5173_; lean_object* v___x_5175_; uint8_t v_isShared_5176_; uint8_t v_isSharedCheck_5196_; 
v_k_5172_ = lean_ctor_get(v_r_5066_, 1);
v_v_5173_ = lean_ctor_get(v_r_5066_, 2);
v_isSharedCheck_5196_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5196_ == 0)
{
lean_object* v_unused_5197_; lean_object* v_unused_5198_; lean_object* v_unused_5199_; 
v_unused_5197_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5197_);
v_unused_5198_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5198_);
v_unused_5199_ = lean_ctor_get(v_r_5066_, 0);
lean_dec(v_unused_5199_);
v___x_5175_ = v_r_5066_;
v_isShared_5176_ = v_isSharedCheck_5196_;
goto v_resetjp_5174_;
}
else
{
lean_inc(v_v_5173_);
lean_inc(v_k_5172_);
lean_dec(v_r_5066_);
v___x_5175_ = lean_box(0);
v_isShared_5176_ = v_isSharedCheck_5196_;
goto v_resetjp_5174_;
}
v_resetjp_5174_:
{
lean_object* v_k_5177_; lean_object* v_v_5178_; lean_object* v___x_5180_; uint8_t v_isShared_5181_; uint8_t v_isSharedCheck_5192_; 
v_k_5177_ = lean_ctor_get(v_l_5152_, 1);
v_v_5178_ = lean_ctor_get(v_l_5152_, 2);
v_isSharedCheck_5192_ = !lean_is_exclusive(v_l_5152_);
if (v_isSharedCheck_5192_ == 0)
{
lean_object* v_unused_5193_; lean_object* v_unused_5194_; lean_object* v_unused_5195_; 
v_unused_5193_ = lean_ctor_get(v_l_5152_, 4);
lean_dec(v_unused_5193_);
v_unused_5194_ = lean_ctor_get(v_l_5152_, 3);
lean_dec(v_unused_5194_);
v_unused_5195_ = lean_ctor_get(v_l_5152_, 0);
lean_dec(v_unused_5195_);
v___x_5180_ = v_l_5152_;
v_isShared_5181_ = v_isSharedCheck_5192_;
goto v_resetjp_5179_;
}
else
{
lean_inc(v_v_5178_);
lean_inc(v_k_5177_);
lean_dec(v_l_5152_);
v___x_5180_ = lean_box(0);
v_isShared_5181_ = v_isSharedCheck_5192_;
goto v_resetjp_5179_;
}
v_resetjp_5179_:
{
lean_object* v___x_5182_; lean_object* v___x_5184_; 
v___x_5182_ = lean_unsigned_to_nat(3u);
if (v_isShared_5181_ == 0)
{
lean_ctor_set(v___x_5180_, 4, v_r_5153_);
lean_ctor_set(v___x_5180_, 3, v_r_5153_);
lean_ctor_set(v___x_5180_, 2, v_v_5064_);
lean_ctor_set(v___x_5180_, 1, v_k_5063_);
lean_ctor_set(v___x_5180_, 0, v___x_5072_);
v___x_5184_ = v___x_5180_;
goto v_reusejp_5183_;
}
else
{
lean_object* v_reuseFailAlloc_5191_; 
v_reuseFailAlloc_5191_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5191_, 0, v___x_5072_);
lean_ctor_set(v_reuseFailAlloc_5191_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5191_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5191_, 3, v_r_5153_);
lean_ctor_set(v_reuseFailAlloc_5191_, 4, v_r_5153_);
v___x_5184_ = v_reuseFailAlloc_5191_;
goto v_reusejp_5183_;
}
v_reusejp_5183_:
{
lean_object* v___x_5186_; 
if (v_isShared_5176_ == 0)
{
lean_ctor_set(v___x_5175_, 3, v_r_5153_);
lean_ctor_set(v___x_5175_, 0, v___x_5072_);
v___x_5186_ = v___x_5175_;
goto v_reusejp_5185_;
}
else
{
lean_object* v_reuseFailAlloc_5190_; 
v_reuseFailAlloc_5190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5190_, 0, v___x_5072_);
lean_ctor_set(v_reuseFailAlloc_5190_, 1, v_k_5172_);
lean_ctor_set(v_reuseFailAlloc_5190_, 2, v_v_5173_);
lean_ctor_set(v_reuseFailAlloc_5190_, 3, v_r_5153_);
lean_ctor_set(v_reuseFailAlloc_5190_, 4, v_r_5153_);
v___x_5186_ = v_reuseFailAlloc_5190_;
goto v_reusejp_5185_;
}
v_reusejp_5185_:
{
lean_object* v___x_5188_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v___x_5186_);
lean_ctor_set(v___x_5068_, 3, v___x_5184_);
lean_ctor_set(v___x_5068_, 2, v_v_5178_);
lean_ctor_set(v___x_5068_, 1, v_k_5177_);
lean_ctor_set(v___x_5068_, 0, v___x_5182_);
v___x_5188_ = v___x_5068_;
goto v_reusejp_5187_;
}
else
{
lean_object* v_reuseFailAlloc_5189_; 
v_reuseFailAlloc_5189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5189_, 0, v___x_5182_);
lean_ctor_set(v_reuseFailAlloc_5189_, 1, v_k_5177_);
lean_ctor_set(v_reuseFailAlloc_5189_, 2, v_v_5178_);
lean_ctor_set(v_reuseFailAlloc_5189_, 3, v___x_5184_);
lean_ctor_set(v_reuseFailAlloc_5189_, 4, v___x_5186_);
v___x_5188_ = v_reuseFailAlloc_5189_;
goto v_reusejp_5187_;
}
v_reusejp_5187_:
{
return v___x_5188_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_5200_; 
v_r_5200_ = lean_ctor_get(v_r_5066_, 4);
lean_inc(v_r_5200_);
if (!lean_is_scalar(v_r_5200_))
{
lean_object* v_k_5201_; lean_object* v_v_5202_; lean_object* v___x_5204_; uint8_t v_isShared_5205_; uint8_t v_isSharedCheck_5213_; 
v_k_5201_ = lean_ctor_get(v_r_5066_, 1);
v_v_5202_ = lean_ctor_get(v_r_5066_, 2);
v_isSharedCheck_5213_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5213_ == 0)
{
lean_object* v_unused_5214_; lean_object* v_unused_5215_; lean_object* v_unused_5216_; 
v_unused_5214_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5214_);
v_unused_5215_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5215_);
v_unused_5216_ = lean_ctor_get(v_r_5066_, 0);
lean_dec(v_unused_5216_);
v___x_5204_ = v_r_5066_;
v_isShared_5205_ = v_isSharedCheck_5213_;
goto v_resetjp_5203_;
}
else
{
lean_inc(v_v_5202_);
lean_inc(v_k_5201_);
lean_dec(v_r_5066_);
v___x_5204_ = lean_box(0);
v_isShared_5205_ = v_isSharedCheck_5213_;
goto v_resetjp_5203_;
}
v_resetjp_5203_:
{
lean_object* v___x_5206_; lean_object* v___x_5208_; 
v___x_5206_ = lean_unsigned_to_nat(3u);
if (v_isShared_5205_ == 0)
{
lean_ctor_set(v___x_5204_, 4, v_l_5152_);
lean_ctor_set(v___x_5204_, 2, v_v_5064_);
lean_ctor_set(v___x_5204_, 1, v_k_5063_);
lean_ctor_set(v___x_5204_, 0, v___x_5072_);
v___x_5208_ = v___x_5204_;
goto v_reusejp_5207_;
}
else
{
lean_object* v_reuseFailAlloc_5212_; 
v_reuseFailAlloc_5212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5212_, 0, v___x_5072_);
lean_ctor_set(v_reuseFailAlloc_5212_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5212_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5212_, 3, v_l_5152_);
lean_ctor_set(v_reuseFailAlloc_5212_, 4, v_l_5152_);
v___x_5208_ = v_reuseFailAlloc_5212_;
goto v_reusejp_5207_;
}
v_reusejp_5207_:
{
lean_object* v___x_5210_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_r_5200_);
lean_ctor_set(v___x_5068_, 3, v___x_5208_);
lean_ctor_set(v___x_5068_, 2, v_v_5202_);
lean_ctor_set(v___x_5068_, 1, v_k_5201_);
lean_ctor_set(v___x_5068_, 0, v___x_5206_);
v___x_5210_ = v___x_5068_;
goto v_reusejp_5209_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v___x_5206_);
lean_ctor_set(v_reuseFailAlloc_5211_, 1, v_k_5201_);
lean_ctor_set(v_reuseFailAlloc_5211_, 2, v_v_5202_);
lean_ctor_set(v_reuseFailAlloc_5211_, 3, v___x_5208_);
lean_ctor_set(v_reuseFailAlloc_5211_, 4, v_r_5200_);
v___x_5210_ = v_reuseFailAlloc_5211_;
goto v_reusejp_5209_;
}
v_reusejp_5209_:
{
return v___x_5210_;
}
}
}
}
else
{
lean_object* v_size_5217_; lean_object* v_k_5218_; lean_object* v_v_5219_; lean_object* v___x_5221_; uint8_t v_isShared_5222_; uint8_t v_isSharedCheck_5230_; 
v_size_5217_ = lean_ctor_get(v_r_5066_, 0);
v_k_5218_ = lean_ctor_get(v_r_5066_, 1);
v_v_5219_ = lean_ctor_get(v_r_5066_, 2);
v_isSharedCheck_5230_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5230_ == 0)
{
lean_object* v_unused_5231_; lean_object* v_unused_5232_; 
v_unused_5231_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5231_);
v_unused_5232_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5232_);
v___x_5221_ = v_r_5066_;
v_isShared_5222_ = v_isSharedCheck_5230_;
goto v_resetjp_5220_;
}
else
{
lean_inc(v_v_5219_);
lean_inc(v_k_5218_);
lean_inc(v_size_5217_);
lean_dec(v_r_5066_);
v___x_5221_ = lean_box(0);
v_isShared_5222_ = v_isSharedCheck_5230_;
goto v_resetjp_5220_;
}
v_resetjp_5220_:
{
lean_object* v___x_5224_; 
if (v_isShared_5222_ == 0)
{
lean_ctor_set(v___x_5221_, 3, v_r_5200_);
v___x_5224_ = v___x_5221_;
goto v_reusejp_5223_;
}
else
{
lean_object* v_reuseFailAlloc_5229_; 
v_reuseFailAlloc_5229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5229_, 0, v_size_5217_);
lean_ctor_set(v_reuseFailAlloc_5229_, 1, v_k_5218_);
lean_ctor_set(v_reuseFailAlloc_5229_, 2, v_v_5219_);
lean_ctor_set(v_reuseFailAlloc_5229_, 3, v_r_5200_);
lean_ctor_set(v_reuseFailAlloc_5229_, 4, v_r_5200_);
v___x_5224_ = v_reuseFailAlloc_5229_;
goto v_reusejp_5223_;
}
v_reusejp_5223_:
{
lean_object* v___x_5225_; lean_object* v___x_5227_; 
v___x_5225_ = lean_unsigned_to_nat(2u);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v___x_5224_);
lean_ctor_set(v___x_5068_, 3, v_r_5200_);
lean_ctor_set(v___x_5068_, 0, v___x_5225_);
v___x_5227_ = v___x_5068_;
goto v_reusejp_5226_;
}
else
{
lean_object* v_reuseFailAlloc_5228_; 
v_reuseFailAlloc_5228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5228_, 0, v___x_5225_);
lean_ctor_set(v_reuseFailAlloc_5228_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5228_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5228_, 3, v_r_5200_);
lean_ctor_set(v_reuseFailAlloc_5228_, 4, v___x_5224_);
v___x_5227_ = v_reuseFailAlloc_5228_;
goto v_reusejp_5226_;
}
v_reusejp_5226_:
{
return v___x_5227_;
}
}
}
}
}
}
else
{
lean_object* v___x_5234_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 3, v_r_5066_);
lean_ctor_set(v___x_5068_, 0, v___x_5072_);
v___x_5234_ = v___x_5068_;
goto v_reusejp_5233_;
}
else
{
lean_object* v_reuseFailAlloc_5235_; 
v_reuseFailAlloc_5235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5235_, 0, v___x_5072_);
lean_ctor_set(v_reuseFailAlloc_5235_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5235_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5235_, 3, v_r_5066_);
lean_ctor_set(v_reuseFailAlloc_5235_, 4, v_r_5066_);
v___x_5234_ = v_reuseFailAlloc_5235_;
goto v_reusejp_5233_;
}
v_reusejp_5233_:
{
return v___x_5234_;
}
}
}
}
case 1:
{
lean_del_object(v___x_5068_);
lean_dec(v_v_5064_);
lean_dec(v_k_5063_);
if (!lean_is_scalar(v_l_5065_))
{
if (!lean_is_scalar(v_r_5066_))
{
lean_object* v_size_5236_; lean_object* v_k_5237_; lean_object* v_v_5238_; lean_object* v_l_5239_; lean_object* v_r_5240_; lean_object* v_size_5241_; lean_object* v_k_5242_; lean_object* v_v_5243_; lean_object* v_l_5244_; lean_object* v_r_5245_; lean_object* v___x_5246_; uint8_t v___x_5247_; 
v_size_5236_ = lean_ctor_get(v_l_5065_, 0);
v_k_5237_ = lean_ctor_get(v_l_5065_, 1);
v_v_5238_ = lean_ctor_get(v_l_5065_, 2);
v_l_5239_ = lean_ctor_get(v_l_5065_, 3);
v_r_5240_ = lean_ctor_get(v_l_5065_, 4);
lean_inc(v_r_5240_);
v_size_5241_ = lean_ctor_get(v_r_5066_, 0);
v_k_5242_ = lean_ctor_get(v_r_5066_, 1);
v_v_5243_ = lean_ctor_get(v_r_5066_, 2);
v_l_5244_ = lean_ctor_get(v_r_5066_, 3);
lean_inc(v_l_5244_);
v_r_5245_ = lean_ctor_get(v_r_5066_, 4);
v___x_5246_ = lean_unsigned_to_nat(1u);
v___x_5247_ = lean_nat_dec_lt(v_size_5236_, v_size_5241_);
if (v___x_5247_ == 0)
{
lean_object* v___x_5249_; uint8_t v_isShared_5250_; uint8_t v_isSharedCheck_5383_; 
lean_inc(v_l_5239_);
lean_inc(v_v_5238_);
lean_inc(v_k_5237_);
v_isSharedCheck_5383_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5383_ == 0)
{
lean_object* v_unused_5384_; lean_object* v_unused_5385_; lean_object* v_unused_5386_; lean_object* v_unused_5387_; lean_object* v_unused_5388_; 
v_unused_5384_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5384_);
v_unused_5385_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5385_);
v_unused_5386_ = lean_ctor_get(v_l_5065_, 2);
lean_dec(v_unused_5386_);
v_unused_5387_ = lean_ctor_get(v_l_5065_, 1);
lean_dec(v_unused_5387_);
v_unused_5388_ = lean_ctor_get(v_l_5065_, 0);
lean_dec(v_unused_5388_);
v___x_5249_ = v_l_5065_;
v_isShared_5250_ = v_isSharedCheck_5383_;
goto v_resetjp_5248_;
}
else
{
lean_dec(v_l_5065_);
v___x_5249_ = lean_box(0);
v_isShared_5250_ = v_isSharedCheck_5383_;
goto v_resetjp_5248_;
}
v_resetjp_5248_:
{
lean_object* v___x_5251_; lean_object* v_tree_5252_; 
v___x_5251_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_5237_, v_v_5238_, v_l_5239_, v_r_5240_);
v_tree_5252_ = lean_ctor_get(v___x_5251_, 2);
if (!lean_is_scalar(v_tree_5252_))
{
lean_object* v_k_5253_; lean_object* v_v_5254_; lean_object* v_size_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; uint8_t v___x_5258_; 
lean_inc_ref(v_tree_5252_);
v_k_5253_ = lean_ctor_get(v___x_5251_, 0);
lean_inc(v_k_5253_);
v_v_5254_ = lean_ctor_get(v___x_5251_, 1);
lean_inc(v_v_5254_);
lean_dec_ref(v___x_5251_);
v_size_5255_ = lean_ctor_get(v_tree_5252_, 0);
v___x_5256_ = lean_unsigned_to_nat(3u);
v___x_5257_ = lean_nat_mul(v___x_5256_, v_size_5255_);
v___x_5258_ = lean_nat_dec_lt(v___x_5257_, v_size_5241_);
lean_dec(v___x_5257_);
if (v___x_5258_ == 0)
{
lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5262_; 
lean_dec(v_l_5244_);
v___x_5259_ = lean_nat_add(v___x_5246_, v_size_5255_);
v___x_5260_ = lean_nat_add(v___x_5259_, v_size_5241_);
lean_dec(v___x_5259_);
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 4, v_r_5066_);
lean_ctor_set(v___x_5249_, 3, v_tree_5252_);
lean_ctor_set(v___x_5249_, 2, v_v_5254_);
lean_ctor_set(v___x_5249_, 1, v_k_5253_);
lean_ctor_set(v___x_5249_, 0, v___x_5260_);
v___x_5262_ = v___x_5249_;
goto v_reusejp_5261_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v___x_5260_);
lean_ctor_set(v_reuseFailAlloc_5263_, 1, v_k_5253_);
lean_ctor_set(v_reuseFailAlloc_5263_, 2, v_v_5254_);
lean_ctor_set(v_reuseFailAlloc_5263_, 3, v_tree_5252_);
lean_ctor_set(v_reuseFailAlloc_5263_, 4, v_r_5066_);
v___x_5262_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5261_;
}
v_reusejp_5261_:
{
return v___x_5262_;
}
}
else
{
lean_object* v___x_5265_; uint8_t v_isShared_5266_; uint8_t v_isSharedCheck_5318_; 
lean_inc(v_r_5245_);
lean_inc(v_v_5243_);
lean_inc(v_k_5242_);
lean_inc(v_size_5241_);
v_isSharedCheck_5318_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5318_ == 0)
{
lean_object* v_unused_5319_; lean_object* v_unused_5320_; lean_object* v_unused_5321_; lean_object* v_unused_5322_; lean_object* v_unused_5323_; 
v_unused_5319_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5319_);
v_unused_5320_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5320_);
v_unused_5321_ = lean_ctor_get(v_r_5066_, 2);
lean_dec(v_unused_5321_);
v_unused_5322_ = lean_ctor_get(v_r_5066_, 1);
lean_dec(v_unused_5322_);
v_unused_5323_ = lean_ctor_get(v_r_5066_, 0);
lean_dec(v_unused_5323_);
v___x_5265_ = v_r_5066_;
v_isShared_5266_ = v_isSharedCheck_5318_;
goto v_resetjp_5264_;
}
else
{
lean_dec(v_r_5066_);
v___x_5265_ = lean_box(0);
v_isShared_5266_ = v_isSharedCheck_5318_;
goto v_resetjp_5264_;
}
v_resetjp_5264_:
{
lean_object* v_size_5267_; lean_object* v_k_5268_; lean_object* v_v_5269_; lean_object* v_l_5270_; lean_object* v_r_5271_; lean_object* v_size_5272_; lean_object* v___x_5273_; lean_object* v___x_5274_; uint8_t v___x_5275_; 
v_size_5267_ = lean_ctor_get(v_l_5244_, 0);
v_k_5268_ = lean_ctor_get(v_l_5244_, 1);
v_v_5269_ = lean_ctor_get(v_l_5244_, 2);
v_l_5270_ = lean_ctor_get(v_l_5244_, 3);
v_r_5271_ = lean_ctor_get(v_l_5244_, 4);
v_size_5272_ = lean_ctor_get(v_r_5245_, 0);
v___x_5273_ = lean_unsigned_to_nat(2u);
v___x_5274_ = lean_nat_mul(v___x_5273_, v_size_5272_);
v___x_5275_ = lean_nat_dec_lt(v_size_5267_, v___x_5274_);
lean_dec(v___x_5274_);
if (v___x_5275_ == 0)
{
lean_object* v___x_5277_; uint8_t v_isShared_5278_; uint8_t v_isSharedCheck_5303_; 
lean_inc(v_r_5271_);
lean_inc(v_l_5270_);
lean_inc(v_v_5269_);
lean_inc(v_k_5268_);
v_isSharedCheck_5303_ = !lean_is_exclusive(v_l_5244_);
if (v_isSharedCheck_5303_ == 0)
{
lean_object* v_unused_5304_; lean_object* v_unused_5305_; lean_object* v_unused_5306_; lean_object* v_unused_5307_; lean_object* v_unused_5308_; 
v_unused_5304_ = lean_ctor_get(v_l_5244_, 4);
lean_dec(v_unused_5304_);
v_unused_5305_ = lean_ctor_get(v_l_5244_, 3);
lean_dec(v_unused_5305_);
v_unused_5306_ = lean_ctor_get(v_l_5244_, 2);
lean_dec(v_unused_5306_);
v_unused_5307_ = lean_ctor_get(v_l_5244_, 1);
lean_dec(v_unused_5307_);
v_unused_5308_ = lean_ctor_get(v_l_5244_, 0);
lean_dec(v_unused_5308_);
v___x_5277_ = v_l_5244_;
v_isShared_5278_ = v_isSharedCheck_5303_;
goto v_resetjp_5276_;
}
else
{
lean_dec(v_l_5244_);
v___x_5277_ = lean_box(0);
v_isShared_5278_ = v_isSharedCheck_5303_;
goto v_resetjp_5276_;
}
v_resetjp_5276_:
{
lean_object* v___x_5279_; lean_object* v___x_5280_; lean_object* v___y_5282_; lean_object* v___y_5283_; lean_object* v___y_5284_; lean_object* v___y_5293_; 
v___x_5279_ = lean_nat_add(v___x_5246_, v_size_5255_);
v___x_5280_ = lean_nat_add(v___x_5279_, v_size_5241_);
lean_dec(v_size_5241_);
if (!lean_is_scalar(v_l_5270_))
{
lean_object* v_size_5301_; 
v_size_5301_ = lean_ctor_get(v_l_5270_, 0);
lean_inc(v_size_5301_);
v___y_5293_ = v_size_5301_;
goto v___jp_5292_;
}
else
{
lean_object* v___x_5302_; 
v___x_5302_ = lean_unsigned_to_nat(0u);
v___y_5293_ = v___x_5302_;
goto v___jp_5292_;
}
v___jp_5281_:
{
lean_object* v___x_5285_; lean_object* v___x_5287_; 
v___x_5285_ = lean_nat_add(v___y_5283_, v___y_5284_);
lean_dec(v___y_5284_);
lean_dec(v___y_5283_);
if (v_isShared_5278_ == 0)
{
lean_ctor_set(v___x_5277_, 4, v_r_5245_);
lean_ctor_set(v___x_5277_, 3, v_r_5271_);
lean_ctor_set(v___x_5277_, 2, v_v_5243_);
lean_ctor_set(v___x_5277_, 1, v_k_5242_);
lean_ctor_set(v___x_5277_, 0, v___x_5285_);
v___x_5287_ = v___x_5277_;
goto v_reusejp_5286_;
}
else
{
lean_object* v_reuseFailAlloc_5291_; 
v_reuseFailAlloc_5291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5291_, 0, v___x_5285_);
lean_ctor_set(v_reuseFailAlloc_5291_, 1, v_k_5242_);
lean_ctor_set(v_reuseFailAlloc_5291_, 2, v_v_5243_);
lean_ctor_set(v_reuseFailAlloc_5291_, 3, v_r_5271_);
lean_ctor_set(v_reuseFailAlloc_5291_, 4, v_r_5245_);
v___x_5287_ = v_reuseFailAlloc_5291_;
goto v_reusejp_5286_;
}
v_reusejp_5286_:
{
lean_object* v___x_5289_; 
if (v_isShared_5266_ == 0)
{
lean_ctor_set(v___x_5265_, 4, v___x_5287_);
lean_ctor_set(v___x_5265_, 3, v___y_5282_);
lean_ctor_set(v___x_5265_, 2, v_v_5269_);
lean_ctor_set(v___x_5265_, 1, v_k_5268_);
lean_ctor_set(v___x_5265_, 0, v___x_5280_);
v___x_5289_ = v___x_5265_;
goto v_reusejp_5288_;
}
else
{
lean_object* v_reuseFailAlloc_5290_; 
v_reuseFailAlloc_5290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5290_, 0, v___x_5280_);
lean_ctor_set(v_reuseFailAlloc_5290_, 1, v_k_5268_);
lean_ctor_set(v_reuseFailAlloc_5290_, 2, v_v_5269_);
lean_ctor_set(v_reuseFailAlloc_5290_, 3, v___y_5282_);
lean_ctor_set(v_reuseFailAlloc_5290_, 4, v___x_5287_);
v___x_5289_ = v_reuseFailAlloc_5290_;
goto v_reusejp_5288_;
}
v_reusejp_5288_:
{
return v___x_5289_;
}
}
}
v___jp_5292_:
{
lean_object* v___x_5294_; lean_object* v___x_5296_; 
v___x_5294_ = lean_nat_add(v___x_5279_, v___y_5293_);
lean_dec(v___y_5293_);
lean_dec(v___x_5279_);
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 4, v_l_5270_);
lean_ctor_set(v___x_5249_, 3, v_tree_5252_);
lean_ctor_set(v___x_5249_, 2, v_v_5254_);
lean_ctor_set(v___x_5249_, 1, v_k_5253_);
lean_ctor_set(v___x_5249_, 0, v___x_5294_);
v___x_5296_ = v___x_5249_;
goto v_reusejp_5295_;
}
else
{
lean_object* v_reuseFailAlloc_5300_; 
v_reuseFailAlloc_5300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5300_, 0, v___x_5294_);
lean_ctor_set(v_reuseFailAlloc_5300_, 1, v_k_5253_);
lean_ctor_set(v_reuseFailAlloc_5300_, 2, v_v_5254_);
lean_ctor_set(v_reuseFailAlloc_5300_, 3, v_tree_5252_);
lean_ctor_set(v_reuseFailAlloc_5300_, 4, v_l_5270_);
v___x_5296_ = v_reuseFailAlloc_5300_;
goto v_reusejp_5295_;
}
v_reusejp_5295_:
{
lean_object* v___x_5297_; 
v___x_5297_ = lean_nat_add(v___x_5246_, v_size_5272_);
if (!lean_is_scalar(v_r_5271_))
{
lean_object* v_size_5298_; 
v_size_5298_ = lean_ctor_get(v_r_5271_, 0);
lean_inc(v_size_5298_);
v___y_5282_ = v___x_5296_;
v___y_5283_ = v___x_5297_;
v___y_5284_ = v_size_5298_;
goto v___jp_5281_;
}
else
{
lean_object* v___x_5299_; 
v___x_5299_ = lean_unsigned_to_nat(0u);
v___y_5282_ = v___x_5296_;
v___y_5283_ = v___x_5297_;
v___y_5284_ = v___x_5299_;
goto v___jp_5281_;
}
}
}
}
}
else
{
lean_object* v___x_5309_; lean_object* v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5313_; 
v___x_5309_ = lean_nat_add(v___x_5246_, v_size_5255_);
v___x_5310_ = lean_nat_add(v___x_5309_, v_size_5241_);
lean_dec(v_size_5241_);
v___x_5311_ = lean_nat_add(v___x_5309_, v_size_5267_);
lean_dec(v___x_5309_);
if (v_isShared_5266_ == 0)
{
lean_ctor_set(v___x_5265_, 4, v_l_5244_);
lean_ctor_set(v___x_5265_, 3, v_tree_5252_);
lean_ctor_set(v___x_5265_, 2, v_v_5254_);
lean_ctor_set(v___x_5265_, 1, v_k_5253_);
lean_ctor_set(v___x_5265_, 0, v___x_5311_);
v___x_5313_ = v___x_5265_;
goto v_reusejp_5312_;
}
else
{
lean_object* v_reuseFailAlloc_5317_; 
v_reuseFailAlloc_5317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5317_, 0, v___x_5311_);
lean_ctor_set(v_reuseFailAlloc_5317_, 1, v_k_5253_);
lean_ctor_set(v_reuseFailAlloc_5317_, 2, v_v_5254_);
lean_ctor_set(v_reuseFailAlloc_5317_, 3, v_tree_5252_);
lean_ctor_set(v_reuseFailAlloc_5317_, 4, v_l_5244_);
v___x_5313_ = v_reuseFailAlloc_5317_;
goto v_reusejp_5312_;
}
v_reusejp_5312_:
{
lean_object* v___x_5315_; 
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 4, v_r_5245_);
lean_ctor_set(v___x_5249_, 3, v___x_5313_);
lean_ctor_set(v___x_5249_, 2, v_v_5243_);
lean_ctor_set(v___x_5249_, 1, v_k_5242_);
lean_ctor_set(v___x_5249_, 0, v___x_5310_);
v___x_5315_ = v___x_5249_;
goto v_reusejp_5314_;
}
else
{
lean_object* v_reuseFailAlloc_5316_; 
v_reuseFailAlloc_5316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5316_, 0, v___x_5310_);
lean_ctor_set(v_reuseFailAlloc_5316_, 1, v_k_5242_);
lean_ctor_set(v_reuseFailAlloc_5316_, 2, v_v_5243_);
lean_ctor_set(v_reuseFailAlloc_5316_, 3, v___x_5313_);
lean_ctor_set(v_reuseFailAlloc_5316_, 4, v_r_5245_);
v___x_5315_ = v_reuseFailAlloc_5316_;
goto v_reusejp_5314_;
}
v_reusejp_5314_:
{
return v___x_5315_;
}
}
}
}
}
}
else
{
lean_object* v___x_5325_; uint8_t v_isShared_5326_; uint8_t v_isSharedCheck_5377_; 
lean_inc(v_r_5245_);
lean_inc(v_v_5243_);
lean_inc(v_k_5242_);
lean_inc(v_size_5241_);
v_isSharedCheck_5377_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5377_ == 0)
{
lean_object* v_unused_5378_; lean_object* v_unused_5379_; lean_object* v_unused_5380_; lean_object* v_unused_5381_; lean_object* v_unused_5382_; 
v_unused_5378_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5378_);
v_unused_5379_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5379_);
v_unused_5380_ = lean_ctor_get(v_r_5066_, 2);
lean_dec(v_unused_5380_);
v_unused_5381_ = lean_ctor_get(v_r_5066_, 1);
lean_dec(v_unused_5381_);
v_unused_5382_ = lean_ctor_get(v_r_5066_, 0);
lean_dec(v_unused_5382_);
v___x_5325_ = v_r_5066_;
v_isShared_5326_ = v_isSharedCheck_5377_;
goto v_resetjp_5324_;
}
else
{
lean_dec(v_r_5066_);
v___x_5325_ = lean_box(0);
v_isShared_5326_ = v_isSharedCheck_5377_;
goto v_resetjp_5324_;
}
v_resetjp_5324_:
{
if (!lean_is_scalar(v_l_5244_))
{
if (!lean_is_scalar(v_r_5245_))
{
lean_object* v_k_5327_; lean_object* v_v_5328_; lean_object* v_size_5329_; lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5333_; 
lean_inc(v_tree_5252_);
v_k_5327_ = lean_ctor_get(v___x_5251_, 0);
lean_inc(v_k_5327_);
v_v_5328_ = lean_ctor_get(v___x_5251_, 1);
lean_inc(v_v_5328_);
lean_dec_ref(v___x_5251_);
v_size_5329_ = lean_ctor_get(v_l_5244_, 0);
v___x_5330_ = lean_nat_add(v___x_5246_, v_size_5241_);
lean_dec(v_size_5241_);
v___x_5331_ = lean_nat_add(v___x_5246_, v_size_5329_);
if (v_isShared_5326_ == 0)
{
lean_ctor_set(v___x_5325_, 4, v_l_5244_);
lean_ctor_set(v___x_5325_, 3, v_tree_5252_);
lean_ctor_set(v___x_5325_, 2, v_v_5328_);
lean_ctor_set(v___x_5325_, 1, v_k_5327_);
lean_ctor_set(v___x_5325_, 0, v___x_5331_);
v___x_5333_ = v___x_5325_;
goto v_reusejp_5332_;
}
else
{
lean_object* v_reuseFailAlloc_5337_; 
v_reuseFailAlloc_5337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5337_, 0, v___x_5331_);
lean_ctor_set(v_reuseFailAlloc_5337_, 1, v_k_5327_);
lean_ctor_set(v_reuseFailAlloc_5337_, 2, v_v_5328_);
lean_ctor_set(v_reuseFailAlloc_5337_, 3, v_tree_5252_);
lean_ctor_set(v_reuseFailAlloc_5337_, 4, v_l_5244_);
v___x_5333_ = v_reuseFailAlloc_5337_;
goto v_reusejp_5332_;
}
v_reusejp_5332_:
{
lean_object* v___x_5335_; 
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 4, v_r_5245_);
lean_ctor_set(v___x_5249_, 3, v___x_5333_);
lean_ctor_set(v___x_5249_, 2, v_v_5243_);
lean_ctor_set(v___x_5249_, 1, v_k_5242_);
lean_ctor_set(v___x_5249_, 0, v___x_5330_);
v___x_5335_ = v___x_5249_;
goto v_reusejp_5334_;
}
else
{
lean_object* v_reuseFailAlloc_5336_; 
v_reuseFailAlloc_5336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5336_, 0, v___x_5330_);
lean_ctor_set(v_reuseFailAlloc_5336_, 1, v_k_5242_);
lean_ctor_set(v_reuseFailAlloc_5336_, 2, v_v_5243_);
lean_ctor_set(v_reuseFailAlloc_5336_, 3, v___x_5333_);
lean_ctor_set(v_reuseFailAlloc_5336_, 4, v_r_5245_);
v___x_5335_ = v_reuseFailAlloc_5336_;
goto v_reusejp_5334_;
}
v_reusejp_5334_:
{
return v___x_5335_;
}
}
}
else
{
lean_object* v_k_5338_; lean_object* v_v_5339_; lean_object* v_k_5340_; lean_object* v_v_5341_; lean_object* v___x_5343_; uint8_t v_isShared_5344_; uint8_t v_isSharedCheck_5355_; 
lean_dec(v_size_5241_);
v_k_5338_ = lean_ctor_get(v___x_5251_, 0);
lean_inc(v_k_5338_);
v_v_5339_ = lean_ctor_get(v___x_5251_, 1);
lean_inc(v_v_5339_);
lean_dec_ref(v___x_5251_);
v_k_5340_ = lean_ctor_get(v_l_5244_, 1);
v_v_5341_ = lean_ctor_get(v_l_5244_, 2);
v_isSharedCheck_5355_ = !lean_is_exclusive(v_l_5244_);
if (v_isSharedCheck_5355_ == 0)
{
lean_object* v_unused_5356_; lean_object* v_unused_5357_; lean_object* v_unused_5358_; 
v_unused_5356_ = lean_ctor_get(v_l_5244_, 4);
lean_dec(v_unused_5356_);
v_unused_5357_ = lean_ctor_get(v_l_5244_, 3);
lean_dec(v_unused_5357_);
v_unused_5358_ = lean_ctor_get(v_l_5244_, 0);
lean_dec(v_unused_5358_);
v___x_5343_ = v_l_5244_;
v_isShared_5344_ = v_isSharedCheck_5355_;
goto v_resetjp_5342_;
}
else
{
lean_inc(v_v_5341_);
lean_inc(v_k_5340_);
lean_dec(v_l_5244_);
v___x_5343_ = lean_box(0);
v_isShared_5344_ = v_isSharedCheck_5355_;
goto v_resetjp_5342_;
}
v_resetjp_5342_:
{
lean_object* v___x_5345_; lean_object* v___x_5347_; 
v___x_5345_ = lean_unsigned_to_nat(3u);
if (v_isShared_5344_ == 0)
{
lean_ctor_set(v___x_5343_, 4, v_r_5245_);
lean_ctor_set(v___x_5343_, 3, v_r_5245_);
lean_ctor_set(v___x_5343_, 2, v_v_5339_);
lean_ctor_set(v___x_5343_, 1, v_k_5338_);
lean_ctor_set(v___x_5343_, 0, v___x_5246_);
v___x_5347_ = v___x_5343_;
goto v_reusejp_5346_;
}
else
{
lean_object* v_reuseFailAlloc_5354_; 
v_reuseFailAlloc_5354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5354_, 0, v___x_5246_);
lean_ctor_set(v_reuseFailAlloc_5354_, 1, v_k_5338_);
lean_ctor_set(v_reuseFailAlloc_5354_, 2, v_v_5339_);
lean_ctor_set(v_reuseFailAlloc_5354_, 3, v_r_5245_);
lean_ctor_set(v_reuseFailAlloc_5354_, 4, v_r_5245_);
v___x_5347_ = v_reuseFailAlloc_5354_;
goto v_reusejp_5346_;
}
v_reusejp_5346_:
{
lean_object* v___x_5349_; 
if (v_isShared_5326_ == 0)
{
lean_ctor_set(v___x_5325_, 3, v_r_5245_);
lean_ctor_set(v___x_5325_, 0, v___x_5246_);
v___x_5349_ = v___x_5325_;
goto v_reusejp_5348_;
}
else
{
lean_object* v_reuseFailAlloc_5353_; 
v_reuseFailAlloc_5353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5353_, 0, v___x_5246_);
lean_ctor_set(v_reuseFailAlloc_5353_, 1, v_k_5242_);
lean_ctor_set(v_reuseFailAlloc_5353_, 2, v_v_5243_);
lean_ctor_set(v_reuseFailAlloc_5353_, 3, v_r_5245_);
lean_ctor_set(v_reuseFailAlloc_5353_, 4, v_r_5245_);
v___x_5349_ = v_reuseFailAlloc_5353_;
goto v_reusejp_5348_;
}
v_reusejp_5348_:
{
lean_object* v___x_5351_; 
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 4, v___x_5349_);
lean_ctor_set(v___x_5249_, 3, v___x_5347_);
lean_ctor_set(v___x_5249_, 2, v_v_5341_);
lean_ctor_set(v___x_5249_, 1, v_k_5340_);
lean_ctor_set(v___x_5249_, 0, v___x_5345_);
v___x_5351_ = v___x_5249_;
goto v_reusejp_5350_;
}
else
{
lean_object* v_reuseFailAlloc_5352_; 
v_reuseFailAlloc_5352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5352_, 0, v___x_5345_);
lean_ctor_set(v_reuseFailAlloc_5352_, 1, v_k_5340_);
lean_ctor_set(v_reuseFailAlloc_5352_, 2, v_v_5341_);
lean_ctor_set(v_reuseFailAlloc_5352_, 3, v___x_5347_);
lean_ctor_set(v_reuseFailAlloc_5352_, 4, v___x_5349_);
v___x_5351_ = v_reuseFailAlloc_5352_;
goto v_reusejp_5350_;
}
v_reusejp_5350_:
{
return v___x_5351_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_5245_))
{
lean_object* v_k_5359_; lean_object* v_v_5360_; lean_object* v___x_5361_; lean_object* v___x_5363_; 
lean_dec(v_size_5241_);
v_k_5359_ = lean_ctor_get(v___x_5251_, 0);
lean_inc(v_k_5359_);
v_v_5360_ = lean_ctor_get(v___x_5251_, 1);
lean_inc(v_v_5360_);
lean_dec_ref(v___x_5251_);
v___x_5361_ = lean_unsigned_to_nat(3u);
if (v_isShared_5326_ == 0)
{
lean_ctor_set(v___x_5325_, 4, v_l_5244_);
lean_ctor_set(v___x_5325_, 2, v_v_5360_);
lean_ctor_set(v___x_5325_, 1, v_k_5359_);
lean_ctor_set(v___x_5325_, 0, v___x_5246_);
v___x_5363_ = v___x_5325_;
goto v_reusejp_5362_;
}
else
{
lean_object* v_reuseFailAlloc_5367_; 
v_reuseFailAlloc_5367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5367_, 0, v___x_5246_);
lean_ctor_set(v_reuseFailAlloc_5367_, 1, v_k_5359_);
lean_ctor_set(v_reuseFailAlloc_5367_, 2, v_v_5360_);
lean_ctor_set(v_reuseFailAlloc_5367_, 3, v_l_5244_);
lean_ctor_set(v_reuseFailAlloc_5367_, 4, v_l_5244_);
v___x_5363_ = v_reuseFailAlloc_5367_;
goto v_reusejp_5362_;
}
v_reusejp_5362_:
{
lean_object* v___x_5365_; 
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 4, v_r_5245_);
lean_ctor_set(v___x_5249_, 3, v___x_5363_);
lean_ctor_set(v___x_5249_, 2, v_v_5243_);
lean_ctor_set(v___x_5249_, 1, v_k_5242_);
lean_ctor_set(v___x_5249_, 0, v___x_5361_);
v___x_5365_ = v___x_5249_;
goto v_reusejp_5364_;
}
else
{
lean_object* v_reuseFailAlloc_5366_; 
v_reuseFailAlloc_5366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5366_, 0, v___x_5361_);
lean_ctor_set(v_reuseFailAlloc_5366_, 1, v_k_5242_);
lean_ctor_set(v_reuseFailAlloc_5366_, 2, v_v_5243_);
lean_ctor_set(v_reuseFailAlloc_5366_, 3, v___x_5363_);
lean_ctor_set(v_reuseFailAlloc_5366_, 4, v_r_5245_);
v___x_5365_ = v_reuseFailAlloc_5366_;
goto v_reusejp_5364_;
}
v_reusejp_5364_:
{
return v___x_5365_;
}
}
}
else
{
lean_object* v_k_5368_; lean_object* v_v_5369_; lean_object* v___x_5371_; 
v_k_5368_ = lean_ctor_get(v___x_5251_, 0);
lean_inc(v_k_5368_);
v_v_5369_ = lean_ctor_get(v___x_5251_, 1);
lean_inc(v_v_5369_);
lean_dec_ref(v___x_5251_);
if (v_isShared_5326_ == 0)
{
lean_ctor_set(v___x_5325_, 3, v_r_5245_);
v___x_5371_ = v___x_5325_;
goto v_reusejp_5370_;
}
else
{
lean_object* v_reuseFailAlloc_5376_; 
v_reuseFailAlloc_5376_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5376_, 0, v_size_5241_);
lean_ctor_set(v_reuseFailAlloc_5376_, 1, v_k_5242_);
lean_ctor_set(v_reuseFailAlloc_5376_, 2, v_v_5243_);
lean_ctor_set(v_reuseFailAlloc_5376_, 3, v_r_5245_);
lean_ctor_set(v_reuseFailAlloc_5376_, 4, v_r_5245_);
v___x_5371_ = v_reuseFailAlloc_5376_;
goto v_reusejp_5370_;
}
v_reusejp_5370_:
{
lean_object* v___x_5372_; lean_object* v___x_5374_; 
v___x_5372_ = lean_unsigned_to_nat(2u);
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 4, v___x_5371_);
lean_ctor_set(v___x_5249_, 3, v_r_5245_);
lean_ctor_set(v___x_5249_, 2, v_v_5369_);
lean_ctor_set(v___x_5249_, 1, v_k_5368_);
lean_ctor_set(v___x_5249_, 0, v___x_5372_);
v___x_5374_ = v___x_5249_;
goto v_reusejp_5373_;
}
else
{
lean_object* v_reuseFailAlloc_5375_; 
v_reuseFailAlloc_5375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5375_, 0, v___x_5372_);
lean_ctor_set(v_reuseFailAlloc_5375_, 1, v_k_5368_);
lean_ctor_set(v_reuseFailAlloc_5375_, 2, v_v_5369_);
lean_ctor_set(v_reuseFailAlloc_5375_, 3, v_r_5245_);
lean_ctor_set(v_reuseFailAlloc_5375_, 4, v___x_5371_);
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
}
}
}
}
else
{
lean_object* v___x_5390_; uint8_t v_isShared_5391_; uint8_t v_isSharedCheck_5532_; 
lean_inc(v_r_5245_);
lean_inc(v_v_5243_);
lean_inc(v_k_5242_);
v_isSharedCheck_5532_ = !lean_is_exclusive(v_r_5066_);
if (v_isSharedCheck_5532_ == 0)
{
lean_object* v_unused_5533_; lean_object* v_unused_5534_; lean_object* v_unused_5535_; lean_object* v_unused_5536_; lean_object* v_unused_5537_; 
v_unused_5533_ = lean_ctor_get(v_r_5066_, 4);
lean_dec(v_unused_5533_);
v_unused_5534_ = lean_ctor_get(v_r_5066_, 3);
lean_dec(v_unused_5534_);
v_unused_5535_ = lean_ctor_get(v_r_5066_, 2);
lean_dec(v_unused_5535_);
v_unused_5536_ = lean_ctor_get(v_r_5066_, 1);
lean_dec(v_unused_5536_);
v_unused_5537_ = lean_ctor_get(v_r_5066_, 0);
lean_dec(v_unused_5537_);
v___x_5390_ = v_r_5066_;
v_isShared_5391_ = v_isSharedCheck_5532_;
goto v_resetjp_5389_;
}
else
{
lean_dec(v_r_5066_);
v___x_5390_ = lean_box(0);
v_isShared_5391_ = v_isSharedCheck_5532_;
goto v_resetjp_5389_;
}
v_resetjp_5389_:
{
lean_object* v___x_5392_; lean_object* v_tree_5393_; 
v___x_5392_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_5242_, v_v_5243_, v_l_5244_, v_r_5245_);
v_tree_5393_ = lean_ctor_get(v___x_5392_, 2);
if (!lean_is_scalar(v_tree_5393_))
{
lean_object* v_k_5394_; lean_object* v_v_5395_; lean_object* v_size_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; uint8_t v___x_5399_; 
lean_inc_ref(v_tree_5393_);
v_k_5394_ = lean_ctor_get(v___x_5392_, 0);
lean_inc(v_k_5394_);
v_v_5395_ = lean_ctor_get(v___x_5392_, 1);
lean_inc(v_v_5395_);
lean_dec_ref(v___x_5392_);
v_size_5396_ = lean_ctor_get(v_tree_5393_, 0);
v___x_5397_ = lean_unsigned_to_nat(3u);
v___x_5398_ = lean_nat_mul(v___x_5397_, v_size_5396_);
v___x_5399_ = lean_nat_dec_lt(v___x_5398_, v_size_5236_);
lean_dec(v___x_5398_);
if (v___x_5399_ == 0)
{
lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5403_; 
lean_dec(v_r_5240_);
v___x_5400_ = lean_nat_add(v___x_5246_, v_size_5236_);
v___x_5401_ = lean_nat_add(v___x_5400_, v_size_5396_);
lean_dec(v___x_5400_);
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 4, v_tree_5393_);
lean_ctor_set(v___x_5390_, 3, v_l_5065_);
lean_ctor_set(v___x_5390_, 2, v_v_5395_);
lean_ctor_set(v___x_5390_, 1, v_k_5394_);
lean_ctor_set(v___x_5390_, 0, v___x_5401_);
v___x_5403_ = v___x_5390_;
goto v_reusejp_5402_;
}
else
{
lean_object* v_reuseFailAlloc_5404_; 
v_reuseFailAlloc_5404_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5404_, 0, v___x_5401_);
lean_ctor_set(v_reuseFailAlloc_5404_, 1, v_k_5394_);
lean_ctor_set(v_reuseFailAlloc_5404_, 2, v_v_5395_);
lean_ctor_set(v_reuseFailAlloc_5404_, 3, v_l_5065_);
lean_ctor_set(v_reuseFailAlloc_5404_, 4, v_tree_5393_);
v___x_5403_ = v_reuseFailAlloc_5404_;
goto v_reusejp_5402_;
}
v_reusejp_5402_:
{
return v___x_5403_;
}
}
else
{
lean_object* v___x_5406_; uint8_t v_isShared_5407_; uint8_t v_isSharedCheck_5461_; 
lean_inc(v_l_5239_);
lean_inc(v_v_5238_);
lean_inc(v_k_5237_);
lean_inc(v_size_5236_);
v_isSharedCheck_5461_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5461_ == 0)
{
lean_object* v_unused_5462_; lean_object* v_unused_5463_; lean_object* v_unused_5464_; lean_object* v_unused_5465_; lean_object* v_unused_5466_; 
v_unused_5462_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5462_);
v_unused_5463_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5463_);
v_unused_5464_ = lean_ctor_get(v_l_5065_, 2);
lean_dec(v_unused_5464_);
v_unused_5465_ = lean_ctor_get(v_l_5065_, 1);
lean_dec(v_unused_5465_);
v_unused_5466_ = lean_ctor_get(v_l_5065_, 0);
lean_dec(v_unused_5466_);
v___x_5406_ = v_l_5065_;
v_isShared_5407_ = v_isSharedCheck_5461_;
goto v_resetjp_5405_;
}
else
{
lean_dec(v_l_5065_);
v___x_5406_ = lean_box(0);
v_isShared_5407_ = v_isSharedCheck_5461_;
goto v_resetjp_5405_;
}
v_resetjp_5405_:
{
lean_object* v_size_5408_; lean_object* v_size_5409_; lean_object* v_k_5410_; lean_object* v_v_5411_; lean_object* v_l_5412_; lean_object* v_r_5413_; lean_object* v___x_5414_; lean_object* v___x_5415_; uint8_t v___x_5416_; 
v_size_5408_ = lean_ctor_get(v_l_5239_, 0);
v_size_5409_ = lean_ctor_get(v_r_5240_, 0);
v_k_5410_ = lean_ctor_get(v_r_5240_, 1);
v_v_5411_ = lean_ctor_get(v_r_5240_, 2);
v_l_5412_ = lean_ctor_get(v_r_5240_, 3);
v_r_5413_ = lean_ctor_get(v_r_5240_, 4);
v___x_5414_ = lean_unsigned_to_nat(2u);
v___x_5415_ = lean_nat_mul(v___x_5414_, v_size_5408_);
v___x_5416_ = lean_nat_dec_lt(v_size_5409_, v___x_5415_);
lean_dec(v___x_5415_);
if (v___x_5416_ == 0)
{
lean_object* v___x_5418_; uint8_t v_isShared_5419_; uint8_t v_isSharedCheck_5445_; 
lean_inc(v_r_5413_);
lean_inc(v_l_5412_);
lean_inc(v_v_5411_);
lean_inc(v_k_5410_);
v_isSharedCheck_5445_ = !lean_is_exclusive(v_r_5240_);
if (v_isSharedCheck_5445_ == 0)
{
lean_object* v_unused_5446_; lean_object* v_unused_5447_; lean_object* v_unused_5448_; lean_object* v_unused_5449_; lean_object* v_unused_5450_; 
v_unused_5446_ = lean_ctor_get(v_r_5240_, 4);
lean_dec(v_unused_5446_);
v_unused_5447_ = lean_ctor_get(v_r_5240_, 3);
lean_dec(v_unused_5447_);
v_unused_5448_ = lean_ctor_get(v_r_5240_, 2);
lean_dec(v_unused_5448_);
v_unused_5449_ = lean_ctor_get(v_r_5240_, 1);
lean_dec(v_unused_5449_);
v_unused_5450_ = lean_ctor_get(v_r_5240_, 0);
lean_dec(v_unused_5450_);
v___x_5418_ = v_r_5240_;
v_isShared_5419_ = v_isSharedCheck_5445_;
goto v_resetjp_5417_;
}
else
{
lean_dec(v_r_5240_);
v___x_5418_ = lean_box(0);
v_isShared_5419_ = v_isSharedCheck_5445_;
goto v_resetjp_5417_;
}
v_resetjp_5417_:
{
lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___y_5423_; lean_object* v___y_5424_; lean_object* v___y_5425_; lean_object* v___x_5433_; lean_object* v___y_5435_; 
v___x_5420_ = lean_nat_add(v___x_5246_, v_size_5236_);
lean_dec(v_size_5236_);
v___x_5421_ = lean_nat_add(v___x_5420_, v_size_5396_);
lean_dec(v___x_5420_);
v___x_5433_ = lean_nat_add(v___x_5246_, v_size_5408_);
if (!lean_is_scalar(v_l_5412_))
{
lean_object* v_size_5443_; 
v_size_5443_ = lean_ctor_get(v_l_5412_, 0);
lean_inc(v_size_5443_);
v___y_5435_ = v_size_5443_;
goto v___jp_5434_;
}
else
{
lean_object* v___x_5444_; 
v___x_5444_ = lean_unsigned_to_nat(0u);
v___y_5435_ = v___x_5444_;
goto v___jp_5434_;
}
v___jp_5422_:
{
lean_object* v___x_5426_; lean_object* v___x_5428_; 
v___x_5426_ = lean_nat_add(v___y_5423_, v___y_5425_);
lean_dec(v___y_5425_);
lean_dec(v___y_5423_);
if (v_isShared_5419_ == 0)
{
lean_ctor_set(v___x_5418_, 4, v_tree_5393_);
lean_ctor_set(v___x_5418_, 3, v_r_5413_);
lean_ctor_set(v___x_5418_, 2, v_v_5395_);
lean_ctor_set(v___x_5418_, 1, v_k_5394_);
lean_ctor_set(v___x_5418_, 0, v___x_5426_);
v___x_5428_ = v___x_5418_;
goto v_reusejp_5427_;
}
else
{
lean_object* v_reuseFailAlloc_5432_; 
v_reuseFailAlloc_5432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5432_, 0, v___x_5426_);
lean_ctor_set(v_reuseFailAlloc_5432_, 1, v_k_5394_);
lean_ctor_set(v_reuseFailAlloc_5432_, 2, v_v_5395_);
lean_ctor_set(v_reuseFailAlloc_5432_, 3, v_r_5413_);
lean_ctor_set(v_reuseFailAlloc_5432_, 4, v_tree_5393_);
v___x_5428_ = v_reuseFailAlloc_5432_;
goto v_reusejp_5427_;
}
v_reusejp_5427_:
{
lean_object* v___x_5430_; 
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 4, v___x_5428_);
lean_ctor_set(v___x_5390_, 3, v___y_5424_);
lean_ctor_set(v___x_5390_, 2, v_v_5411_);
lean_ctor_set(v___x_5390_, 1, v_k_5410_);
lean_ctor_set(v___x_5390_, 0, v___x_5421_);
v___x_5430_ = v___x_5390_;
goto v_reusejp_5429_;
}
else
{
lean_object* v_reuseFailAlloc_5431_; 
v_reuseFailAlloc_5431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5431_, 0, v___x_5421_);
lean_ctor_set(v_reuseFailAlloc_5431_, 1, v_k_5410_);
lean_ctor_set(v_reuseFailAlloc_5431_, 2, v_v_5411_);
lean_ctor_set(v_reuseFailAlloc_5431_, 3, v___y_5424_);
lean_ctor_set(v_reuseFailAlloc_5431_, 4, v___x_5428_);
v___x_5430_ = v_reuseFailAlloc_5431_;
goto v_reusejp_5429_;
}
v_reusejp_5429_:
{
return v___x_5430_;
}
}
}
v___jp_5434_:
{
lean_object* v___x_5436_; lean_object* v___x_5438_; 
v___x_5436_ = lean_nat_add(v___x_5433_, v___y_5435_);
lean_dec(v___y_5435_);
lean_dec(v___x_5433_);
if (v_isShared_5407_ == 0)
{
lean_ctor_set(v___x_5406_, 4, v_l_5412_);
lean_ctor_set(v___x_5406_, 0, v___x_5436_);
v___x_5438_ = v___x_5406_;
goto v_reusejp_5437_;
}
else
{
lean_object* v_reuseFailAlloc_5442_; 
v_reuseFailAlloc_5442_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5442_, 0, v___x_5436_);
lean_ctor_set(v_reuseFailAlloc_5442_, 1, v_k_5237_);
lean_ctor_set(v_reuseFailAlloc_5442_, 2, v_v_5238_);
lean_ctor_set(v_reuseFailAlloc_5442_, 3, v_l_5239_);
lean_ctor_set(v_reuseFailAlloc_5442_, 4, v_l_5412_);
v___x_5438_ = v_reuseFailAlloc_5442_;
goto v_reusejp_5437_;
}
v_reusejp_5437_:
{
lean_object* v___x_5439_; 
v___x_5439_ = lean_nat_add(v___x_5246_, v_size_5396_);
if (!lean_is_scalar(v_r_5413_))
{
lean_object* v_size_5440_; 
v_size_5440_ = lean_ctor_get(v_r_5413_, 0);
lean_inc(v_size_5440_);
v___y_5423_ = v___x_5439_;
v___y_5424_ = v___x_5438_;
v___y_5425_ = v_size_5440_;
goto v___jp_5422_;
}
else
{
lean_object* v___x_5441_; 
v___x_5441_ = lean_unsigned_to_nat(0u);
v___y_5423_ = v___x_5439_;
v___y_5424_ = v___x_5438_;
v___y_5425_ = v___x_5441_;
goto v___jp_5422_;
}
}
}
}
}
else
{
lean_object* v___x_5451_; lean_object* v___x_5452_; lean_object* v___x_5453_; lean_object* v___x_5454_; lean_object* v___x_5456_; 
v___x_5451_ = lean_nat_add(v___x_5246_, v_size_5236_);
lean_dec(v_size_5236_);
v___x_5452_ = lean_nat_add(v___x_5451_, v_size_5396_);
lean_dec(v___x_5451_);
v___x_5453_ = lean_nat_add(v___x_5246_, v_size_5396_);
v___x_5454_ = lean_nat_add(v___x_5453_, v_size_5409_);
lean_dec(v___x_5453_);
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 4, v_tree_5393_);
lean_ctor_set(v___x_5390_, 3, v_r_5240_);
lean_ctor_set(v___x_5390_, 2, v_v_5395_);
lean_ctor_set(v___x_5390_, 1, v_k_5394_);
lean_ctor_set(v___x_5390_, 0, v___x_5454_);
v___x_5456_ = v___x_5390_;
goto v_reusejp_5455_;
}
else
{
lean_object* v_reuseFailAlloc_5460_; 
v_reuseFailAlloc_5460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5460_, 0, v___x_5454_);
lean_ctor_set(v_reuseFailAlloc_5460_, 1, v_k_5394_);
lean_ctor_set(v_reuseFailAlloc_5460_, 2, v_v_5395_);
lean_ctor_set(v_reuseFailAlloc_5460_, 3, v_r_5240_);
lean_ctor_set(v_reuseFailAlloc_5460_, 4, v_tree_5393_);
v___x_5456_ = v_reuseFailAlloc_5460_;
goto v_reusejp_5455_;
}
v_reusejp_5455_:
{
lean_object* v___x_5458_; 
if (v_isShared_5407_ == 0)
{
lean_ctor_set(v___x_5406_, 4, v___x_5456_);
lean_ctor_set(v___x_5406_, 0, v___x_5452_);
v___x_5458_ = v___x_5406_;
goto v_reusejp_5457_;
}
else
{
lean_object* v_reuseFailAlloc_5459_; 
v_reuseFailAlloc_5459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5459_, 0, v___x_5452_);
lean_ctor_set(v_reuseFailAlloc_5459_, 1, v_k_5237_);
lean_ctor_set(v_reuseFailAlloc_5459_, 2, v_v_5238_);
lean_ctor_set(v_reuseFailAlloc_5459_, 3, v_l_5239_);
lean_ctor_set(v_reuseFailAlloc_5459_, 4, v___x_5456_);
v___x_5458_ = v_reuseFailAlloc_5459_;
goto v_reusejp_5457_;
}
v_reusejp_5457_:
{
return v___x_5458_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_5239_))
{
lean_object* v___x_5468_; uint8_t v_isShared_5469_; uint8_t v_isSharedCheck_5490_; 
lean_inc_ref(v_l_5239_);
lean_inc(v_v_5238_);
lean_inc(v_k_5237_);
lean_inc(v_size_5236_);
v_isSharedCheck_5490_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5490_ == 0)
{
lean_object* v_unused_5491_; lean_object* v_unused_5492_; lean_object* v_unused_5493_; lean_object* v_unused_5494_; lean_object* v_unused_5495_; 
v_unused_5491_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5491_);
v_unused_5492_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5492_);
v_unused_5493_ = lean_ctor_get(v_l_5065_, 2);
lean_dec(v_unused_5493_);
v_unused_5494_ = lean_ctor_get(v_l_5065_, 1);
lean_dec(v_unused_5494_);
v_unused_5495_ = lean_ctor_get(v_l_5065_, 0);
lean_dec(v_unused_5495_);
v___x_5468_ = v_l_5065_;
v_isShared_5469_ = v_isSharedCheck_5490_;
goto v_resetjp_5467_;
}
else
{
lean_dec(v_l_5065_);
v___x_5468_ = lean_box(0);
v_isShared_5469_ = v_isSharedCheck_5490_;
goto v_resetjp_5467_;
}
v_resetjp_5467_:
{
if (!lean_is_scalar(v_r_5240_))
{
lean_object* v_k_5470_; lean_object* v_v_5471_; lean_object* v_size_5472_; lean_object* v___x_5473_; lean_object* v___x_5474_; lean_object* v___x_5476_; 
lean_inc(v_tree_5393_);
v_k_5470_ = lean_ctor_get(v___x_5392_, 0);
lean_inc(v_k_5470_);
v_v_5471_ = lean_ctor_get(v___x_5392_, 1);
lean_inc(v_v_5471_);
lean_dec_ref(v___x_5392_);
v_size_5472_ = lean_ctor_get(v_r_5240_, 0);
v___x_5473_ = lean_nat_add(v___x_5246_, v_size_5236_);
lean_dec(v_size_5236_);
v___x_5474_ = lean_nat_add(v___x_5246_, v_size_5472_);
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 4, v_tree_5393_);
lean_ctor_set(v___x_5390_, 3, v_r_5240_);
lean_ctor_set(v___x_5390_, 2, v_v_5471_);
lean_ctor_set(v___x_5390_, 1, v_k_5470_);
lean_ctor_set(v___x_5390_, 0, v___x_5474_);
v___x_5476_ = v___x_5390_;
goto v_reusejp_5475_;
}
else
{
lean_object* v_reuseFailAlloc_5480_; 
v_reuseFailAlloc_5480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5480_, 0, v___x_5474_);
lean_ctor_set(v_reuseFailAlloc_5480_, 1, v_k_5470_);
lean_ctor_set(v_reuseFailAlloc_5480_, 2, v_v_5471_);
lean_ctor_set(v_reuseFailAlloc_5480_, 3, v_r_5240_);
lean_ctor_set(v_reuseFailAlloc_5480_, 4, v_tree_5393_);
v___x_5476_ = v_reuseFailAlloc_5480_;
goto v_reusejp_5475_;
}
v_reusejp_5475_:
{
lean_object* v___x_5478_; 
if (v_isShared_5469_ == 0)
{
lean_ctor_set(v___x_5468_, 4, v___x_5476_);
lean_ctor_set(v___x_5468_, 0, v___x_5473_);
v___x_5478_ = v___x_5468_;
goto v_reusejp_5477_;
}
else
{
lean_object* v_reuseFailAlloc_5479_; 
v_reuseFailAlloc_5479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5479_, 0, v___x_5473_);
lean_ctor_set(v_reuseFailAlloc_5479_, 1, v_k_5237_);
lean_ctor_set(v_reuseFailAlloc_5479_, 2, v_v_5238_);
lean_ctor_set(v_reuseFailAlloc_5479_, 3, v_l_5239_);
lean_ctor_set(v_reuseFailAlloc_5479_, 4, v___x_5476_);
v___x_5478_ = v_reuseFailAlloc_5479_;
goto v_reusejp_5477_;
}
v_reusejp_5477_:
{
return v___x_5478_;
}
}
}
else
{
lean_object* v_k_5481_; lean_object* v_v_5482_; lean_object* v___x_5483_; lean_object* v___x_5485_; 
lean_dec(v_size_5236_);
v_k_5481_ = lean_ctor_get(v___x_5392_, 0);
lean_inc(v_k_5481_);
v_v_5482_ = lean_ctor_get(v___x_5392_, 1);
lean_inc(v_v_5482_);
lean_dec_ref(v___x_5392_);
v___x_5483_ = lean_unsigned_to_nat(3u);
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 4, v_r_5240_);
lean_ctor_set(v___x_5390_, 3, v_r_5240_);
lean_ctor_set(v___x_5390_, 2, v_v_5482_);
lean_ctor_set(v___x_5390_, 1, v_k_5481_);
lean_ctor_set(v___x_5390_, 0, v___x_5246_);
v___x_5485_ = v___x_5390_;
goto v_reusejp_5484_;
}
else
{
lean_object* v_reuseFailAlloc_5489_; 
v_reuseFailAlloc_5489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5489_, 0, v___x_5246_);
lean_ctor_set(v_reuseFailAlloc_5489_, 1, v_k_5481_);
lean_ctor_set(v_reuseFailAlloc_5489_, 2, v_v_5482_);
lean_ctor_set(v_reuseFailAlloc_5489_, 3, v_r_5240_);
lean_ctor_set(v_reuseFailAlloc_5489_, 4, v_r_5240_);
v___x_5485_ = v_reuseFailAlloc_5489_;
goto v_reusejp_5484_;
}
v_reusejp_5484_:
{
lean_object* v___x_5487_; 
if (v_isShared_5469_ == 0)
{
lean_ctor_set(v___x_5468_, 4, v___x_5485_);
lean_ctor_set(v___x_5468_, 0, v___x_5483_);
v___x_5487_ = v___x_5468_;
goto v_reusejp_5486_;
}
else
{
lean_object* v_reuseFailAlloc_5488_; 
v_reuseFailAlloc_5488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5488_, 0, v___x_5483_);
lean_ctor_set(v_reuseFailAlloc_5488_, 1, v_k_5237_);
lean_ctor_set(v_reuseFailAlloc_5488_, 2, v_v_5238_);
lean_ctor_set(v_reuseFailAlloc_5488_, 3, v_l_5239_);
lean_ctor_set(v_reuseFailAlloc_5488_, 4, v___x_5485_);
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
if (!lean_is_scalar(v_r_5240_))
{
lean_object* v___x_5497_; uint8_t v_isShared_5498_; uint8_t v_isSharedCheck_5520_; 
lean_inc(v_l_5239_);
lean_inc(v_v_5238_);
lean_inc(v_k_5237_);
v_isSharedCheck_5520_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5520_ == 0)
{
lean_object* v_unused_5521_; lean_object* v_unused_5522_; lean_object* v_unused_5523_; lean_object* v_unused_5524_; lean_object* v_unused_5525_; 
v_unused_5521_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5521_);
v_unused_5522_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5522_);
v_unused_5523_ = lean_ctor_get(v_l_5065_, 2);
lean_dec(v_unused_5523_);
v_unused_5524_ = lean_ctor_get(v_l_5065_, 1);
lean_dec(v_unused_5524_);
v_unused_5525_ = lean_ctor_get(v_l_5065_, 0);
lean_dec(v_unused_5525_);
v___x_5497_ = v_l_5065_;
v_isShared_5498_ = v_isSharedCheck_5520_;
goto v_resetjp_5496_;
}
else
{
lean_dec(v_l_5065_);
v___x_5497_ = lean_box(0);
v_isShared_5498_ = v_isSharedCheck_5520_;
goto v_resetjp_5496_;
}
v_resetjp_5496_:
{
lean_object* v_k_5499_; lean_object* v_v_5500_; lean_object* v_k_5501_; lean_object* v_v_5502_; lean_object* v___x_5504_; uint8_t v_isShared_5505_; uint8_t v_isSharedCheck_5516_; 
v_k_5499_ = lean_ctor_get(v___x_5392_, 0);
lean_inc(v_k_5499_);
v_v_5500_ = lean_ctor_get(v___x_5392_, 1);
lean_inc(v_v_5500_);
lean_dec_ref(v___x_5392_);
v_k_5501_ = lean_ctor_get(v_r_5240_, 1);
v_v_5502_ = lean_ctor_get(v_r_5240_, 2);
v_isSharedCheck_5516_ = !lean_is_exclusive(v_r_5240_);
if (v_isSharedCheck_5516_ == 0)
{
lean_object* v_unused_5517_; lean_object* v_unused_5518_; lean_object* v_unused_5519_; 
v_unused_5517_ = lean_ctor_get(v_r_5240_, 4);
lean_dec(v_unused_5517_);
v_unused_5518_ = lean_ctor_get(v_r_5240_, 3);
lean_dec(v_unused_5518_);
v_unused_5519_ = lean_ctor_get(v_r_5240_, 0);
lean_dec(v_unused_5519_);
v___x_5504_ = v_r_5240_;
v_isShared_5505_ = v_isSharedCheck_5516_;
goto v_resetjp_5503_;
}
else
{
lean_inc(v_v_5502_);
lean_inc(v_k_5501_);
lean_dec(v_r_5240_);
v___x_5504_ = lean_box(0);
v_isShared_5505_ = v_isSharedCheck_5516_;
goto v_resetjp_5503_;
}
v_resetjp_5503_:
{
lean_object* v___x_5506_; lean_object* v___x_5508_; 
v___x_5506_ = lean_unsigned_to_nat(3u);
if (v_isShared_5505_ == 0)
{
lean_ctor_set(v___x_5504_, 4, v_l_5239_);
lean_ctor_set(v___x_5504_, 3, v_l_5239_);
lean_ctor_set(v___x_5504_, 2, v_v_5238_);
lean_ctor_set(v___x_5504_, 1, v_k_5237_);
lean_ctor_set(v___x_5504_, 0, v___x_5246_);
v___x_5508_ = v___x_5504_;
goto v_reusejp_5507_;
}
else
{
lean_object* v_reuseFailAlloc_5515_; 
v_reuseFailAlloc_5515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5515_, 0, v___x_5246_);
lean_ctor_set(v_reuseFailAlloc_5515_, 1, v_k_5237_);
lean_ctor_set(v_reuseFailAlloc_5515_, 2, v_v_5238_);
lean_ctor_set(v_reuseFailAlloc_5515_, 3, v_l_5239_);
lean_ctor_set(v_reuseFailAlloc_5515_, 4, v_l_5239_);
v___x_5508_ = v_reuseFailAlloc_5515_;
goto v_reusejp_5507_;
}
v_reusejp_5507_:
{
lean_object* v___x_5510_; 
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 4, v_l_5239_);
lean_ctor_set(v___x_5390_, 3, v_l_5239_);
lean_ctor_set(v___x_5390_, 2, v_v_5500_);
lean_ctor_set(v___x_5390_, 1, v_k_5499_);
lean_ctor_set(v___x_5390_, 0, v___x_5246_);
v___x_5510_ = v___x_5390_;
goto v_reusejp_5509_;
}
else
{
lean_object* v_reuseFailAlloc_5514_; 
v_reuseFailAlloc_5514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5514_, 0, v___x_5246_);
lean_ctor_set(v_reuseFailAlloc_5514_, 1, v_k_5499_);
lean_ctor_set(v_reuseFailAlloc_5514_, 2, v_v_5500_);
lean_ctor_set(v_reuseFailAlloc_5514_, 3, v_l_5239_);
lean_ctor_set(v_reuseFailAlloc_5514_, 4, v_l_5239_);
v___x_5510_ = v_reuseFailAlloc_5514_;
goto v_reusejp_5509_;
}
v_reusejp_5509_:
{
lean_object* v___x_5512_; 
if (v_isShared_5498_ == 0)
{
lean_ctor_set(v___x_5497_, 4, v___x_5510_);
lean_ctor_set(v___x_5497_, 3, v___x_5508_);
lean_ctor_set(v___x_5497_, 2, v_v_5502_);
lean_ctor_set(v___x_5497_, 1, v_k_5501_);
lean_ctor_set(v___x_5497_, 0, v___x_5506_);
v___x_5512_ = v___x_5497_;
goto v_reusejp_5511_;
}
else
{
lean_object* v_reuseFailAlloc_5513_; 
v_reuseFailAlloc_5513_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5513_, 0, v___x_5506_);
lean_ctor_set(v_reuseFailAlloc_5513_, 1, v_k_5501_);
lean_ctor_set(v_reuseFailAlloc_5513_, 2, v_v_5502_);
lean_ctor_set(v_reuseFailAlloc_5513_, 3, v___x_5508_);
lean_ctor_set(v_reuseFailAlloc_5513_, 4, v___x_5510_);
v___x_5512_ = v_reuseFailAlloc_5513_;
goto v_reusejp_5511_;
}
v_reusejp_5511_:
{
return v___x_5512_;
}
}
}
}
}
}
else
{
lean_object* v_k_5526_; lean_object* v_v_5527_; lean_object* v___x_5528_; lean_object* v___x_5530_; 
v_k_5526_ = lean_ctor_get(v___x_5392_, 0);
lean_inc(v_k_5526_);
v_v_5527_ = lean_ctor_get(v___x_5392_, 1);
lean_inc(v_v_5527_);
lean_dec_ref(v___x_5392_);
v___x_5528_ = lean_unsigned_to_nat(2u);
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 4, v_r_5240_);
lean_ctor_set(v___x_5390_, 3, v_l_5065_);
lean_ctor_set(v___x_5390_, 2, v_v_5527_);
lean_ctor_set(v___x_5390_, 1, v_k_5526_);
lean_ctor_set(v___x_5390_, 0, v___x_5528_);
v___x_5530_ = v___x_5390_;
goto v_reusejp_5529_;
}
else
{
lean_object* v_reuseFailAlloc_5531_; 
v_reuseFailAlloc_5531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5531_, 0, v___x_5528_);
lean_ctor_set(v_reuseFailAlloc_5531_, 1, v_k_5526_);
lean_ctor_set(v_reuseFailAlloc_5531_, 2, v_v_5527_);
lean_ctor_set(v_reuseFailAlloc_5531_, 3, v_l_5065_);
lean_ctor_set(v_reuseFailAlloc_5531_, 4, v_r_5240_);
v___x_5530_ = v_reuseFailAlloc_5531_;
goto v_reusejp_5529_;
}
v_reusejp_5529_:
{
return v___x_5530_;
}
}
}
}
}
}
}
else
{
return v_l_5065_;
}
}
else
{
return v_r_5066_;
}
}
case 2:
{
lean_object* v_impl_5538_; lean_object* v___x_5539_; 
v_impl_5538_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg(v_k_5061_, v_r_5066_);
v___x_5539_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_5538_))
{
if (!lean_is_scalar(v_l_5065_))
{
lean_object* v_size_5540_; lean_object* v_size_5541_; lean_object* v_k_5542_; lean_object* v_v_5543_; lean_object* v_l_5544_; lean_object* v_r_5545_; lean_object* v___x_5546_; lean_object* v___x_5547_; uint8_t v___x_5548_; 
v_size_5540_ = lean_ctor_get(v_impl_5538_, 0);
v_size_5541_ = lean_ctor_get(v_l_5065_, 0);
v_k_5542_ = lean_ctor_get(v_l_5065_, 1);
v_v_5543_ = lean_ctor_get(v_l_5065_, 2);
v_l_5544_ = lean_ctor_get(v_l_5065_, 3);
v_r_5545_ = lean_ctor_get(v_l_5065_, 4);
lean_inc(v_r_5545_);
v___x_5546_ = lean_unsigned_to_nat(3u);
v___x_5547_ = lean_nat_mul(v___x_5546_, v_size_5540_);
v___x_5548_ = lean_nat_dec_lt(v___x_5547_, v_size_5541_);
lean_dec(v___x_5547_);
if (v___x_5548_ == 0)
{
lean_object* v___x_5549_; lean_object* v___x_5550_; lean_object* v___x_5552_; 
lean_dec(v_r_5545_);
v___x_5549_ = lean_nat_add(v___x_5539_, v_size_5541_);
v___x_5550_ = lean_nat_add(v___x_5549_, v_size_5540_);
lean_dec(v___x_5549_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_impl_5538_);
lean_ctor_set(v___x_5068_, 0, v___x_5550_);
v___x_5552_ = v___x_5068_;
goto v_reusejp_5551_;
}
else
{
lean_object* v_reuseFailAlloc_5553_; 
v_reuseFailAlloc_5553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5553_, 0, v___x_5550_);
lean_ctor_set(v_reuseFailAlloc_5553_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5553_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5553_, 3, v_l_5065_);
lean_ctor_set(v_reuseFailAlloc_5553_, 4, v_impl_5538_);
v___x_5552_ = v_reuseFailAlloc_5553_;
goto v_reusejp_5551_;
}
v_reusejp_5551_:
{
return v___x_5552_;
}
}
else
{
lean_object* v___x_5555_; uint8_t v_isShared_5556_; uint8_t v_isSharedCheck_5610_; 
lean_inc(v_l_5544_);
lean_inc(v_v_5543_);
lean_inc(v_k_5542_);
lean_inc(v_size_5541_);
v_isSharedCheck_5610_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5610_ == 0)
{
lean_object* v_unused_5611_; lean_object* v_unused_5612_; lean_object* v_unused_5613_; lean_object* v_unused_5614_; lean_object* v_unused_5615_; 
v_unused_5611_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5611_);
v_unused_5612_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5612_);
v_unused_5613_ = lean_ctor_get(v_l_5065_, 2);
lean_dec(v_unused_5613_);
v_unused_5614_ = lean_ctor_get(v_l_5065_, 1);
lean_dec(v_unused_5614_);
v_unused_5615_ = lean_ctor_get(v_l_5065_, 0);
lean_dec(v_unused_5615_);
v___x_5555_ = v_l_5065_;
v_isShared_5556_ = v_isSharedCheck_5610_;
goto v_resetjp_5554_;
}
else
{
lean_dec(v_l_5065_);
v___x_5555_ = lean_box(0);
v_isShared_5556_ = v_isSharedCheck_5610_;
goto v_resetjp_5554_;
}
v_resetjp_5554_:
{
lean_object* v_size_5557_; lean_object* v_size_5558_; lean_object* v_k_5559_; lean_object* v_v_5560_; lean_object* v_l_5561_; lean_object* v_r_5562_; lean_object* v___x_5563_; lean_object* v___x_5564_; uint8_t v___x_5565_; 
v_size_5557_ = lean_ctor_get(v_l_5544_, 0);
v_size_5558_ = lean_ctor_get(v_r_5545_, 0);
v_k_5559_ = lean_ctor_get(v_r_5545_, 1);
v_v_5560_ = lean_ctor_get(v_r_5545_, 2);
v_l_5561_ = lean_ctor_get(v_r_5545_, 3);
v_r_5562_ = lean_ctor_get(v_r_5545_, 4);
v___x_5563_ = lean_unsigned_to_nat(2u);
v___x_5564_ = lean_nat_mul(v___x_5563_, v_size_5557_);
v___x_5565_ = lean_nat_dec_lt(v_size_5558_, v___x_5564_);
lean_dec(v___x_5564_);
if (v___x_5565_ == 0)
{
lean_object* v___x_5567_; uint8_t v_isShared_5568_; uint8_t v_isSharedCheck_5594_; 
lean_inc(v_r_5562_);
lean_inc(v_l_5561_);
lean_inc(v_v_5560_);
lean_inc(v_k_5559_);
v_isSharedCheck_5594_ = !lean_is_exclusive(v_r_5545_);
if (v_isSharedCheck_5594_ == 0)
{
lean_object* v_unused_5595_; lean_object* v_unused_5596_; lean_object* v_unused_5597_; lean_object* v_unused_5598_; lean_object* v_unused_5599_; 
v_unused_5595_ = lean_ctor_get(v_r_5545_, 4);
lean_dec(v_unused_5595_);
v_unused_5596_ = lean_ctor_get(v_r_5545_, 3);
lean_dec(v_unused_5596_);
v_unused_5597_ = lean_ctor_get(v_r_5545_, 2);
lean_dec(v_unused_5597_);
v_unused_5598_ = lean_ctor_get(v_r_5545_, 1);
lean_dec(v_unused_5598_);
v_unused_5599_ = lean_ctor_get(v_r_5545_, 0);
lean_dec(v_unused_5599_);
v___x_5567_ = v_r_5545_;
v_isShared_5568_ = v_isSharedCheck_5594_;
goto v_resetjp_5566_;
}
else
{
lean_dec(v_r_5545_);
v___x_5567_ = lean_box(0);
v_isShared_5568_ = v_isSharedCheck_5594_;
goto v_resetjp_5566_;
}
v_resetjp_5566_:
{
lean_object* v___x_5569_; lean_object* v___x_5570_; lean_object* v___y_5572_; lean_object* v___y_5573_; lean_object* v___y_5574_; lean_object* v___x_5582_; lean_object* v___y_5584_; 
v___x_5569_ = lean_nat_add(v___x_5539_, v_size_5541_);
lean_dec(v_size_5541_);
v___x_5570_ = lean_nat_add(v___x_5569_, v_size_5540_);
lean_dec(v___x_5569_);
v___x_5582_ = lean_nat_add(v___x_5539_, v_size_5557_);
if (!lean_is_scalar(v_l_5561_))
{
lean_object* v_size_5592_; 
v_size_5592_ = lean_ctor_get(v_l_5561_, 0);
lean_inc(v_size_5592_);
v___y_5584_ = v_size_5592_;
goto v___jp_5583_;
}
else
{
lean_object* v___x_5593_; 
v___x_5593_ = lean_unsigned_to_nat(0u);
v___y_5584_ = v___x_5593_;
goto v___jp_5583_;
}
v___jp_5571_:
{
lean_object* v___x_5575_; lean_object* v___x_5577_; 
v___x_5575_ = lean_nat_add(v___y_5572_, v___y_5574_);
lean_dec(v___y_5574_);
lean_dec(v___y_5572_);
if (v_isShared_5568_ == 0)
{
lean_ctor_set(v___x_5567_, 4, v_impl_5538_);
lean_ctor_set(v___x_5567_, 3, v_r_5562_);
lean_ctor_set(v___x_5567_, 2, v_v_5064_);
lean_ctor_set(v___x_5567_, 1, v_k_5063_);
lean_ctor_set(v___x_5567_, 0, v___x_5575_);
v___x_5577_ = v___x_5567_;
goto v_reusejp_5576_;
}
else
{
lean_object* v_reuseFailAlloc_5581_; 
v_reuseFailAlloc_5581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5581_, 0, v___x_5575_);
lean_ctor_set(v_reuseFailAlloc_5581_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5581_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5581_, 3, v_r_5562_);
lean_ctor_set(v_reuseFailAlloc_5581_, 4, v_impl_5538_);
v___x_5577_ = v_reuseFailAlloc_5581_;
goto v_reusejp_5576_;
}
v_reusejp_5576_:
{
lean_object* v___x_5579_; 
if (v_isShared_5556_ == 0)
{
lean_ctor_set(v___x_5555_, 4, v___x_5577_);
lean_ctor_set(v___x_5555_, 3, v___y_5573_);
lean_ctor_set(v___x_5555_, 2, v_v_5560_);
lean_ctor_set(v___x_5555_, 1, v_k_5559_);
lean_ctor_set(v___x_5555_, 0, v___x_5570_);
v___x_5579_ = v___x_5555_;
goto v_reusejp_5578_;
}
else
{
lean_object* v_reuseFailAlloc_5580_; 
v_reuseFailAlloc_5580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5580_, 0, v___x_5570_);
lean_ctor_set(v_reuseFailAlloc_5580_, 1, v_k_5559_);
lean_ctor_set(v_reuseFailAlloc_5580_, 2, v_v_5560_);
lean_ctor_set(v_reuseFailAlloc_5580_, 3, v___y_5573_);
lean_ctor_set(v_reuseFailAlloc_5580_, 4, v___x_5577_);
v___x_5579_ = v_reuseFailAlloc_5580_;
goto v_reusejp_5578_;
}
v_reusejp_5578_:
{
return v___x_5579_;
}
}
}
v___jp_5583_:
{
lean_object* v___x_5585_; lean_object* v___x_5587_; 
v___x_5585_ = lean_nat_add(v___x_5582_, v___y_5584_);
lean_dec(v___y_5584_);
lean_dec(v___x_5582_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_l_5561_);
lean_ctor_set(v___x_5068_, 3, v_l_5544_);
lean_ctor_set(v___x_5068_, 2, v_v_5543_);
lean_ctor_set(v___x_5068_, 1, v_k_5542_);
lean_ctor_set(v___x_5068_, 0, v___x_5585_);
v___x_5587_ = v___x_5068_;
goto v_reusejp_5586_;
}
else
{
lean_object* v_reuseFailAlloc_5591_; 
v_reuseFailAlloc_5591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5591_, 0, v___x_5585_);
lean_ctor_set(v_reuseFailAlloc_5591_, 1, v_k_5542_);
lean_ctor_set(v_reuseFailAlloc_5591_, 2, v_v_5543_);
lean_ctor_set(v_reuseFailAlloc_5591_, 3, v_l_5544_);
lean_ctor_set(v_reuseFailAlloc_5591_, 4, v_l_5561_);
v___x_5587_ = v_reuseFailAlloc_5591_;
goto v_reusejp_5586_;
}
v_reusejp_5586_:
{
lean_object* v___x_5588_; 
v___x_5588_ = lean_nat_add(v___x_5539_, v_size_5540_);
if (!lean_is_scalar(v_r_5562_))
{
lean_object* v_size_5589_; 
v_size_5589_ = lean_ctor_get(v_r_5562_, 0);
lean_inc(v_size_5589_);
v___y_5572_ = v___x_5588_;
v___y_5573_ = v___x_5587_;
v___y_5574_ = v_size_5589_;
goto v___jp_5571_;
}
else
{
lean_object* v___x_5590_; 
v___x_5590_ = lean_unsigned_to_nat(0u);
v___y_5572_ = v___x_5588_;
v___y_5573_ = v___x_5587_;
v___y_5574_ = v___x_5590_;
goto v___jp_5571_;
}
}
}
}
}
else
{
lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5605_; 
v___x_5600_ = lean_nat_add(v___x_5539_, v_size_5541_);
lean_dec(v_size_5541_);
v___x_5601_ = lean_nat_add(v___x_5600_, v_size_5540_);
lean_dec(v___x_5600_);
v___x_5602_ = lean_nat_add(v___x_5539_, v_size_5540_);
v___x_5603_ = lean_nat_add(v___x_5602_, v_size_5558_);
lean_dec(v___x_5602_);
if (v_isShared_5556_ == 0)
{
lean_ctor_set(v___x_5555_, 4, v_impl_5538_);
lean_ctor_set(v___x_5555_, 3, v_r_5545_);
lean_ctor_set(v___x_5555_, 2, v_v_5064_);
lean_ctor_set(v___x_5555_, 1, v_k_5063_);
lean_ctor_set(v___x_5555_, 0, v___x_5603_);
v___x_5605_ = v___x_5555_;
goto v_reusejp_5604_;
}
else
{
lean_object* v_reuseFailAlloc_5609_; 
v_reuseFailAlloc_5609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5609_, 0, v___x_5603_);
lean_ctor_set(v_reuseFailAlloc_5609_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5609_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5609_, 3, v_r_5545_);
lean_ctor_set(v_reuseFailAlloc_5609_, 4, v_impl_5538_);
v___x_5605_ = v_reuseFailAlloc_5609_;
goto v_reusejp_5604_;
}
v_reusejp_5604_:
{
lean_object* v___x_5607_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v___x_5605_);
lean_ctor_set(v___x_5068_, 3, v_l_5544_);
lean_ctor_set(v___x_5068_, 2, v_v_5543_);
lean_ctor_set(v___x_5068_, 1, v_k_5542_);
lean_ctor_set(v___x_5068_, 0, v___x_5601_);
v___x_5607_ = v___x_5068_;
goto v_reusejp_5606_;
}
else
{
lean_object* v_reuseFailAlloc_5608_; 
v_reuseFailAlloc_5608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5608_, 0, v___x_5601_);
lean_ctor_set(v_reuseFailAlloc_5608_, 1, v_k_5542_);
lean_ctor_set(v_reuseFailAlloc_5608_, 2, v_v_5543_);
lean_ctor_set(v_reuseFailAlloc_5608_, 3, v_l_5544_);
lean_ctor_set(v_reuseFailAlloc_5608_, 4, v___x_5605_);
v___x_5607_ = v_reuseFailAlloc_5608_;
goto v_reusejp_5606_;
}
v_reusejp_5606_:
{
return v___x_5607_;
}
}
}
}
}
}
else
{
lean_object* v_size_5616_; lean_object* v___x_5617_; lean_object* v___x_5619_; 
v_size_5616_ = lean_ctor_get(v_impl_5538_, 0);
v___x_5617_ = lean_nat_add(v___x_5539_, v_size_5616_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_impl_5538_);
lean_ctor_set(v___x_5068_, 0, v___x_5617_);
v___x_5619_ = v___x_5068_;
goto v_reusejp_5618_;
}
else
{
lean_object* v_reuseFailAlloc_5620_; 
v_reuseFailAlloc_5620_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5620_, 0, v___x_5617_);
lean_ctor_set(v_reuseFailAlloc_5620_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5620_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5620_, 3, v_l_5065_);
lean_ctor_set(v_reuseFailAlloc_5620_, 4, v_impl_5538_);
v___x_5619_ = v_reuseFailAlloc_5620_;
goto v_reusejp_5618_;
}
v_reusejp_5618_:
{
return v___x_5619_;
}
}
}
else
{
if (!lean_is_scalar(v_l_5065_))
{
lean_object* v_l_5621_; 
v_l_5621_ = lean_ctor_get(v_l_5065_, 3);
if (!lean_is_scalar(v_l_5621_))
{
lean_object* v_r_5622_; 
lean_inc_ref(v_l_5621_);
v_r_5622_ = lean_ctor_get(v_l_5065_, 4);
lean_inc(v_r_5622_);
if (!lean_is_scalar(v_r_5622_))
{
lean_object* v_size_5623_; lean_object* v_k_5624_; lean_object* v_v_5625_; lean_object* v___x_5627_; uint8_t v_isShared_5628_; uint8_t v_isSharedCheck_5638_; 
v_size_5623_ = lean_ctor_get(v_l_5065_, 0);
v_k_5624_ = lean_ctor_get(v_l_5065_, 1);
v_v_5625_ = lean_ctor_get(v_l_5065_, 2);
v_isSharedCheck_5638_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5638_ == 0)
{
lean_object* v_unused_5639_; lean_object* v_unused_5640_; 
v_unused_5639_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5639_);
v_unused_5640_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5640_);
v___x_5627_ = v_l_5065_;
v_isShared_5628_ = v_isSharedCheck_5638_;
goto v_resetjp_5626_;
}
else
{
lean_inc(v_v_5625_);
lean_inc(v_k_5624_);
lean_inc(v_size_5623_);
lean_dec(v_l_5065_);
v___x_5627_ = lean_box(0);
v_isShared_5628_ = v_isSharedCheck_5638_;
goto v_resetjp_5626_;
}
v_resetjp_5626_:
{
lean_object* v_size_5629_; lean_object* v___x_5630_; lean_object* v___x_5631_; lean_object* v___x_5633_; 
v_size_5629_ = lean_ctor_get(v_r_5622_, 0);
v___x_5630_ = lean_nat_add(v___x_5539_, v_size_5623_);
lean_dec(v_size_5623_);
v___x_5631_ = lean_nat_add(v___x_5539_, v_size_5629_);
if (v_isShared_5628_ == 0)
{
lean_ctor_set(v___x_5627_, 4, v_impl_5538_);
lean_ctor_set(v___x_5627_, 3, v_r_5622_);
lean_ctor_set(v___x_5627_, 2, v_v_5064_);
lean_ctor_set(v___x_5627_, 1, v_k_5063_);
lean_ctor_set(v___x_5627_, 0, v___x_5631_);
v___x_5633_ = v___x_5627_;
goto v_reusejp_5632_;
}
else
{
lean_object* v_reuseFailAlloc_5637_; 
v_reuseFailAlloc_5637_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5637_, 0, v___x_5631_);
lean_ctor_set(v_reuseFailAlloc_5637_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5637_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5637_, 3, v_r_5622_);
lean_ctor_set(v_reuseFailAlloc_5637_, 4, v_impl_5538_);
v___x_5633_ = v_reuseFailAlloc_5637_;
goto v_reusejp_5632_;
}
v_reusejp_5632_:
{
lean_object* v___x_5635_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v___x_5633_);
lean_ctor_set(v___x_5068_, 3, v_l_5621_);
lean_ctor_set(v___x_5068_, 2, v_v_5625_);
lean_ctor_set(v___x_5068_, 1, v_k_5624_);
lean_ctor_set(v___x_5068_, 0, v___x_5630_);
v___x_5635_ = v___x_5068_;
goto v_reusejp_5634_;
}
else
{
lean_object* v_reuseFailAlloc_5636_; 
v_reuseFailAlloc_5636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5636_, 0, v___x_5630_);
lean_ctor_set(v_reuseFailAlloc_5636_, 1, v_k_5624_);
lean_ctor_set(v_reuseFailAlloc_5636_, 2, v_v_5625_);
lean_ctor_set(v_reuseFailAlloc_5636_, 3, v_l_5621_);
lean_ctor_set(v_reuseFailAlloc_5636_, 4, v___x_5633_);
v___x_5635_ = v_reuseFailAlloc_5636_;
goto v_reusejp_5634_;
}
v_reusejp_5634_:
{
return v___x_5635_;
}
}
}
}
else
{
lean_object* v_k_5641_; lean_object* v_v_5642_; lean_object* v___x_5644_; uint8_t v_isShared_5645_; uint8_t v_isSharedCheck_5653_; 
v_k_5641_ = lean_ctor_get(v_l_5065_, 1);
v_v_5642_ = lean_ctor_get(v_l_5065_, 2);
v_isSharedCheck_5653_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5653_ == 0)
{
lean_object* v_unused_5654_; lean_object* v_unused_5655_; lean_object* v_unused_5656_; 
v_unused_5654_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5654_);
v_unused_5655_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5655_);
v_unused_5656_ = lean_ctor_get(v_l_5065_, 0);
lean_dec(v_unused_5656_);
v___x_5644_ = v_l_5065_;
v_isShared_5645_ = v_isSharedCheck_5653_;
goto v_resetjp_5643_;
}
else
{
lean_inc(v_v_5642_);
lean_inc(v_k_5641_);
lean_dec(v_l_5065_);
v___x_5644_ = lean_box(0);
v_isShared_5645_ = v_isSharedCheck_5653_;
goto v_resetjp_5643_;
}
v_resetjp_5643_:
{
lean_object* v___x_5646_; lean_object* v___x_5648_; 
v___x_5646_ = lean_unsigned_to_nat(3u);
if (v_isShared_5645_ == 0)
{
lean_ctor_set(v___x_5644_, 3, v_r_5622_);
lean_ctor_set(v___x_5644_, 2, v_v_5064_);
lean_ctor_set(v___x_5644_, 1, v_k_5063_);
lean_ctor_set(v___x_5644_, 0, v___x_5539_);
v___x_5648_ = v___x_5644_;
goto v_reusejp_5647_;
}
else
{
lean_object* v_reuseFailAlloc_5652_; 
v_reuseFailAlloc_5652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5652_, 0, v___x_5539_);
lean_ctor_set(v_reuseFailAlloc_5652_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5652_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5652_, 3, v_r_5622_);
lean_ctor_set(v_reuseFailAlloc_5652_, 4, v_r_5622_);
v___x_5648_ = v_reuseFailAlloc_5652_;
goto v_reusejp_5647_;
}
v_reusejp_5647_:
{
lean_object* v___x_5650_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v___x_5648_);
lean_ctor_set(v___x_5068_, 3, v_l_5621_);
lean_ctor_set(v___x_5068_, 2, v_v_5642_);
lean_ctor_set(v___x_5068_, 1, v_k_5641_);
lean_ctor_set(v___x_5068_, 0, v___x_5646_);
v___x_5650_ = v___x_5068_;
goto v_reusejp_5649_;
}
else
{
lean_object* v_reuseFailAlloc_5651_; 
v_reuseFailAlloc_5651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5651_, 0, v___x_5646_);
lean_ctor_set(v_reuseFailAlloc_5651_, 1, v_k_5641_);
lean_ctor_set(v_reuseFailAlloc_5651_, 2, v_v_5642_);
lean_ctor_set(v_reuseFailAlloc_5651_, 3, v_l_5621_);
lean_ctor_set(v_reuseFailAlloc_5651_, 4, v___x_5648_);
v___x_5650_ = v_reuseFailAlloc_5651_;
goto v_reusejp_5649_;
}
v_reusejp_5649_:
{
return v___x_5650_;
}
}
}
}
}
else
{
lean_object* v_r_5657_; 
v_r_5657_ = lean_ctor_get(v_l_5065_, 4);
lean_inc(v_r_5657_);
if (!lean_is_scalar(v_r_5657_))
{
lean_object* v_k_5658_; lean_object* v_v_5659_; lean_object* v___x_5661_; uint8_t v_isShared_5662_; uint8_t v_isSharedCheck_5682_; 
lean_inc(v_l_5621_);
v_k_5658_ = lean_ctor_get(v_l_5065_, 1);
v_v_5659_ = lean_ctor_get(v_l_5065_, 2);
v_isSharedCheck_5682_ = !lean_is_exclusive(v_l_5065_);
if (v_isSharedCheck_5682_ == 0)
{
lean_object* v_unused_5683_; lean_object* v_unused_5684_; lean_object* v_unused_5685_; 
v_unused_5683_ = lean_ctor_get(v_l_5065_, 4);
lean_dec(v_unused_5683_);
v_unused_5684_ = lean_ctor_get(v_l_5065_, 3);
lean_dec(v_unused_5684_);
v_unused_5685_ = lean_ctor_get(v_l_5065_, 0);
lean_dec(v_unused_5685_);
v___x_5661_ = v_l_5065_;
v_isShared_5662_ = v_isSharedCheck_5682_;
goto v_resetjp_5660_;
}
else
{
lean_inc(v_v_5659_);
lean_inc(v_k_5658_);
lean_dec(v_l_5065_);
v___x_5661_ = lean_box(0);
v_isShared_5662_ = v_isSharedCheck_5682_;
goto v_resetjp_5660_;
}
v_resetjp_5660_:
{
lean_object* v_k_5663_; lean_object* v_v_5664_; lean_object* v___x_5666_; uint8_t v_isShared_5667_; uint8_t v_isSharedCheck_5678_; 
v_k_5663_ = lean_ctor_get(v_r_5657_, 1);
v_v_5664_ = lean_ctor_get(v_r_5657_, 2);
v_isSharedCheck_5678_ = !lean_is_exclusive(v_r_5657_);
if (v_isSharedCheck_5678_ == 0)
{
lean_object* v_unused_5679_; lean_object* v_unused_5680_; lean_object* v_unused_5681_; 
v_unused_5679_ = lean_ctor_get(v_r_5657_, 4);
lean_dec(v_unused_5679_);
v_unused_5680_ = lean_ctor_get(v_r_5657_, 3);
lean_dec(v_unused_5680_);
v_unused_5681_ = lean_ctor_get(v_r_5657_, 0);
lean_dec(v_unused_5681_);
v___x_5666_ = v_r_5657_;
v_isShared_5667_ = v_isSharedCheck_5678_;
goto v_resetjp_5665_;
}
else
{
lean_inc(v_v_5664_);
lean_inc(v_k_5663_);
lean_dec(v_r_5657_);
v___x_5666_ = lean_box(0);
v_isShared_5667_ = v_isSharedCheck_5678_;
goto v_resetjp_5665_;
}
v_resetjp_5665_:
{
lean_object* v___x_5668_; lean_object* v___x_5670_; 
v___x_5668_ = lean_unsigned_to_nat(3u);
if (v_isShared_5667_ == 0)
{
lean_ctor_set(v___x_5666_, 4, v_l_5621_);
lean_ctor_set(v___x_5666_, 3, v_l_5621_);
lean_ctor_set(v___x_5666_, 2, v_v_5659_);
lean_ctor_set(v___x_5666_, 1, v_k_5658_);
lean_ctor_set(v___x_5666_, 0, v___x_5539_);
v___x_5670_ = v___x_5666_;
goto v_reusejp_5669_;
}
else
{
lean_object* v_reuseFailAlloc_5677_; 
v_reuseFailAlloc_5677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5677_, 0, v___x_5539_);
lean_ctor_set(v_reuseFailAlloc_5677_, 1, v_k_5658_);
lean_ctor_set(v_reuseFailAlloc_5677_, 2, v_v_5659_);
lean_ctor_set(v_reuseFailAlloc_5677_, 3, v_l_5621_);
lean_ctor_set(v_reuseFailAlloc_5677_, 4, v_l_5621_);
v___x_5670_ = v_reuseFailAlloc_5677_;
goto v_reusejp_5669_;
}
v_reusejp_5669_:
{
lean_object* v___x_5672_; 
if (v_isShared_5662_ == 0)
{
lean_ctor_set(v___x_5661_, 4, v_l_5621_);
lean_ctor_set(v___x_5661_, 2, v_v_5064_);
lean_ctor_set(v___x_5661_, 1, v_k_5063_);
lean_ctor_set(v___x_5661_, 0, v___x_5539_);
v___x_5672_ = v___x_5661_;
goto v_reusejp_5671_;
}
else
{
lean_object* v_reuseFailAlloc_5676_; 
v_reuseFailAlloc_5676_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5676_, 0, v___x_5539_);
lean_ctor_set(v_reuseFailAlloc_5676_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5676_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5676_, 3, v_l_5621_);
lean_ctor_set(v_reuseFailAlloc_5676_, 4, v_l_5621_);
v___x_5672_ = v_reuseFailAlloc_5676_;
goto v_reusejp_5671_;
}
v_reusejp_5671_:
{
lean_object* v___x_5674_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v___x_5672_);
lean_ctor_set(v___x_5068_, 3, v___x_5670_);
lean_ctor_set(v___x_5068_, 2, v_v_5664_);
lean_ctor_set(v___x_5068_, 1, v_k_5663_);
lean_ctor_set(v___x_5068_, 0, v___x_5668_);
v___x_5674_ = v___x_5068_;
goto v_reusejp_5673_;
}
else
{
lean_object* v_reuseFailAlloc_5675_; 
v_reuseFailAlloc_5675_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5675_, 0, v___x_5668_);
lean_ctor_set(v_reuseFailAlloc_5675_, 1, v_k_5663_);
lean_ctor_set(v_reuseFailAlloc_5675_, 2, v_v_5664_);
lean_ctor_set(v_reuseFailAlloc_5675_, 3, v___x_5670_);
lean_ctor_set(v_reuseFailAlloc_5675_, 4, v___x_5672_);
v___x_5674_ = v_reuseFailAlloc_5675_;
goto v_reusejp_5673_;
}
v_reusejp_5673_:
{
return v___x_5674_;
}
}
}
}
}
}
else
{
lean_object* v___x_5686_; lean_object* v___x_5688_; 
v___x_5686_ = lean_unsigned_to_nat(2u);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_r_5657_);
lean_ctor_set(v___x_5068_, 0, v___x_5686_);
v___x_5688_ = v___x_5068_;
goto v_reusejp_5687_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v___x_5686_);
lean_ctor_set(v_reuseFailAlloc_5689_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5689_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5689_, 3, v_l_5065_);
lean_ctor_set(v_reuseFailAlloc_5689_, 4, v_r_5657_);
v___x_5688_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5687_;
}
v_reusejp_5687_:
{
return v___x_5688_;
}
}
}
}
else
{
lean_object* v___x_5691_; 
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 4, v_l_5065_);
lean_ctor_set(v___x_5068_, 0, v___x_5539_);
v___x_5691_ = v___x_5068_;
goto v_reusejp_5690_;
}
else
{
lean_object* v_reuseFailAlloc_5692_; 
v_reuseFailAlloc_5692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5692_, 0, v___x_5539_);
lean_ctor_set(v_reuseFailAlloc_5692_, 1, v_k_5063_);
lean_ctor_set(v_reuseFailAlloc_5692_, 2, v_v_5064_);
lean_ctor_set(v_reuseFailAlloc_5692_, 3, v_l_5065_);
lean_ctor_set(v_reuseFailAlloc_5692_, 4, v_l_5065_);
v___x_5691_ = v_reuseFailAlloc_5692_;
goto v_reusejp_5690_;
}
v_reusejp_5690_:
{
return v___x_5691_;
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
return v_t_5062_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg___boxed(lean_object* v_k_5695_, lean_object* v_t_5696_){
_start:
{
lean_object* v_res_5697_; 
v_res_5697_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg(v_k_5695_, v_t_5696_);
lean_dec(v_k_5695_);
return v_res_5697_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__3(lean_object* v_init_5698_, lean_object* v_x_5699_){
_start:
{
if (!lean_is_scalar(v_x_5699_))
{
lean_object* v_k_5700_; lean_object* v_l_5701_; lean_object* v_r_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; 
v_k_5700_ = lean_ctor_get(v_x_5699_, 1);
v_l_5701_ = lean_ctor_get(v_x_5699_, 3);
v_r_5702_ = lean_ctor_get(v_x_5699_, 4);
v___x_5703_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__3(v_init_5698_, v_r_5702_);
lean_inc(v_k_5700_);
v___x_5704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5704_, 0, v_k_5700_);
lean_ctor_set(v___x_5704_, 1, v___x_5703_);
v_init_5698_ = v___x_5704_;
v_x_5699_ = v_l_5701_;
goto _start;
}
else
{
return v_init_5698_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__3___boxed(lean_object* v_init_5706_, lean_object* v_x_5707_){
_start:
{
lean_object* v_res_5708_; 
v_res_5708_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__3(v_init_5706_, v_x_5707_);
lean_dec(v_x_5707_);
return v_res_5708_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__5(lean_object* v_a_5709_, lean_object* v_a_5710_){
_start:
{
if (!lean_is_scalar(v_a_5709_))
{
lean_object* v_head_5712_; lean_object* v_tail_5713_; lean_object* v___x_5715_; uint8_t v_isShared_5716_; uint8_t v_isSharedCheck_5722_; 
v_head_5712_ = lean_ctor_get(v_a_5709_, 0);
v_tail_5713_ = lean_ctor_get(v_a_5709_, 1);
v_isSharedCheck_5722_ = !lean_is_exclusive(v_a_5709_);
if (v_isSharedCheck_5722_ == 0)
{
v___x_5715_ = v_a_5709_;
v_isShared_5716_ = v_isSharedCheck_5722_;
goto v_resetjp_5714_;
}
else
{
lean_inc(v_tail_5713_);
lean_inc(v_head_5712_);
lean_dec(v_a_5709_);
v___x_5715_ = lean_box(0);
v_isShared_5716_ = v_isSharedCheck_5722_;
goto v_resetjp_5714_;
}
v_resetjp_5714_:
{
lean_object* v___x_5717_; lean_object* v___x_5719_; 
v___x_5717_ = l_Lean_MessageData_ofName(v_head_5712_);
if (v_isShared_5716_ == 0)
{
lean_ctor_set(v___x_5715_, 1, v_a_5710_);
lean_ctor_set(v___x_5715_, 0, v___x_5717_);
v___x_5719_ = v___x_5715_;
goto v_reusejp_5718_;
}
else
{
lean_object* v_reuseFailAlloc_5721_; 
v_reuseFailAlloc_5721_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5721_, 0, v___x_5717_);
lean_ctor_set(v_reuseFailAlloc_5721_, 1, v_a_5710_);
v___x_5719_ = v_reuseFailAlloc_5721_;
goto v_reusejp_5718_;
}
v_reusejp_5718_:
{
v_a_5709_ = v_tail_5713_;
v_a_5710_ = v___x_5719_;
goto _start;
}
}
}
else
{
lean_object* v___x_5711_; 
v___x_5711_ = l_List_reverse___redArg(v_a_5710_);
return v___x_5711_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___redArg(lean_object* v___y_5723_, lean_object* v___y_5724_, lean_object* v___y_5725_, lean_object* v___y_5726_, lean_object* v___y_5727_, lean_object* v___y_5728_, lean_object* v___y_5729_, lean_object* v___y_5730_, lean_object* v___y_5731_, lean_object* v___y_5732_, lean_object* v___y_5733_){
_start:
{
lean_object* v___y_5735_; uint8_t v___y_5736_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5723_, v___y_5724_, v___y_5725_, v___y_5726_, v___y_5727_, v___y_5728_, v___y_5729_, v___y_5730_, v___y_5731_, v___y_5732_, v___y_5733_);
v___y_5735_ = _res.v0;
v___y_5736_ = _res.v1;
}
if (v___y_5736_ == 0)
{
lean_object* v_ltFn_x3f_5737_; 
v_ltFn_x3f_5737_ = lean_ctor_get(v___y_5735_, 21);
lean_inc(v_ltFn_x3f_5737_);
lean_dec(v___y_5735_);
if (lean_obj_tag(v_ltFn_x3f_5737_) == 1)
{
lean_object* v_val_5738_; uint8_t v_tag_5739_; 
v_val_5738_ = lean_ctor_get(v_ltFn_x3f_5737_, 0);
lean_inc(v_val_5738_);
lean_dec_ref_known(v_ltFn_x3f_5737_, 1);
v_tag_5739_ = 0;
struct lean_results_1 _res = {v_val_5738_, v_tag_5739_};
return _res;
}
else
{
lean_object* v___x_5740_; 
lean_dec(v_ltFn_x3f_5737_);
v___x_5740_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__3___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(v___x_5740_, v___y_5730_, v___y_5731_, v___y_5732_, v___y_5733_);
}
}
else
{
uint8_t v_tag_5743_; 
v_tag_5743_ = 1;
struct lean_results_1 _res = {v___y_5735_, v_tag_5743_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v___y_5744_, lean_object* v___y_5745_, lean_object* v___y_5746_, lean_object* v___y_5747_, lean_object* v___y_5748_, lean_object* v___y_5749_, lean_object* v___y_5750_, lean_object* v___y_5751_, lean_object* v___y_5752_, lean_object* v___y_5753_, lean_object* v___y_5754_, lean_object* v___y_5755_){
_start:
{
lean_object* v_res_5756_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___redArg(v___y_5744_, v___y_5745_, v___y_5746_, v___y_5747_, v___y_5748_, v___y_5749_, v___y_5750_, v___y_5751_, v___y_5752_, v___y_5753_, v___y_5754_);
v_res_5756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5756_, 0, _res.v0);
}
lean_dec(v___y_5754_);
lean_dec_ref(v___y_5753_);
lean_dec(v___y_5752_);
lean_dec_ref(v___y_5751_);
lean_dec(v___y_5750_);
lean_dec_ref(v___y_5749_);
lean_dec(v___y_5748_);
lean_dec_ref(v___y_5747_);
lean_dec(v___y_5746_);
lean_dec(v___y_5745_);
lean_dec(v___y_5744_);
return v_res_5756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___redArg(lean_object* v___y_5757_, lean_object* v___y_5758_, lean_object* v___y_5759_, lean_object* v___y_5760_, lean_object* v___y_5761_, lean_object* v___y_5762_, lean_object* v___y_5763_, lean_object* v___y_5764_, lean_object* v___y_5765_, lean_object* v___y_5766_, lean_object* v___y_5767_){
_start:
{
lean_object* v___y_5769_; uint8_t v___y_5770_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5757_, v___y_5758_, v___y_5759_, v___y_5760_, v___y_5761_, v___y_5762_, v___y_5763_, v___y_5764_, v___y_5765_, v___y_5766_, v___y_5767_);
v___y_5769_ = _res.v0;
v___y_5770_ = _res.v1;
}
if (v___y_5770_ == 0)
{
lean_object* v_leFn_x3f_5771_; 
v_leFn_x3f_5771_ = lean_ctor_get(v___y_5769_, 20);
lean_inc(v_leFn_x3f_5771_);
lean_dec(v___y_5769_);
if (lean_obj_tag(v_leFn_x3f_5771_) == 1)
{
lean_object* v_val_5772_; uint8_t v_tag_5773_; 
v_val_5772_ = lean_ctor_get(v_leFn_x3f_5771_, 0);
lean_inc(v_val_5772_);
lean_dec_ref_known(v_leFn_x3f_5771_, 1);
v_tag_5773_ = 0;
struct lean_results_1 _res = {v_val_5772_, v_tag_5773_};
return _res;
}
else
{
lean_object* v___x_5774_; 
lean_dec(v_leFn_x3f_5771_);
v___x_5774_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_throwUnexpected_spec__0_spec__0_spec__1___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(v___x_5774_, v___y_5764_, v___y_5765_, v___y_5766_, v___y_5767_);
}
}
else
{
uint8_t v_tag_5777_; 
v_tag_5777_ = 1;
struct lean_results_1 _res = {v___y_5769_, v_tag_5777_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v___y_5778_, lean_object* v___y_5779_, lean_object* v___y_5780_, lean_object* v___y_5781_, lean_object* v___y_5782_, lean_object* v___y_5783_, lean_object* v___y_5784_, lean_object* v___y_5785_, lean_object* v___y_5786_, lean_object* v___y_5787_, lean_object* v___y_5788_, lean_object* v___y_5789_){
_start:
{
lean_object* v_res_5790_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___redArg(v___y_5778_, v___y_5779_, v___y_5780_, v___y_5781_, v___y_5782_, v___y_5783_, v___y_5784_, v___y_5785_, v___y_5786_, v___y_5787_, v___y_5788_);
v_res_5790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5790_, 0, _res.v0);
}
lean_dec(v___y_5788_);
lean_dec_ref(v___y_5787_);
lean_dec(v___y_5786_);
lean_dec_ref(v___y_5785_);
lean_dec(v___y_5784_);
lean_dec_ref(v___y_5783_);
lean_dec(v___y_5782_);
lean_dec_ref(v___y_5781_);
lean_dec(v___y_5780_);
lean_dec(v___y_5779_);
lean_dec(v___y_5778_);
return v_res_5790_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3(lean_object* v_p_5791_, uint8_t v_strict_5792_, lean_object* v___y_5793_, lean_object* v___y_5794_, lean_object* v___y_5795_, lean_object* v___y_5796_, lean_object* v___y_5797_, lean_object* v___y_5798_, lean_object* v___y_5799_, lean_object* v___y_5800_, lean_object* v___y_5801_, lean_object* v___y_5802_, lean_object* v___y_5803_, lean_object* v___y_5804_){
_start:
{
if (v_strict_5792_ == 0)
{
lean_object* v___y_5806_; uint8_t v___y_5807_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___redArg(v___y_5794_, v___y_5795_, v___y_5796_, v___y_5797_, v___y_5798_, v___y_5799_, v___y_5800_, v___y_5801_, v___y_5802_, v___y_5803_, v___y_5804_);
v___y_5806_ = _res.v0;
v___y_5807_ = _res.v1;
}
if (v___y_5807_ == 0)
{
lean_object* v___y_5808_; uint8_t v___y_5809_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2(v_p_5791_, v___y_5793_, v___y_5794_, v___y_5795_, v___y_5796_, v___y_5797_, v___y_5798_, v___y_5799_, v___y_5800_, v___y_5801_, v___y_5802_, v___y_5803_, v___y_5804_);
v___y_5808_ = _res.v0;
v___y_5809_ = _res.v1;
}
if (v___y_5809_ == 0)
{
lean_object* v___y_5810_; uint8_t v___y_5811_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5794_, v___y_5795_, v___y_5796_, v___y_5797_, v___y_5798_, v___y_5799_, v___y_5800_, v___y_5801_, v___y_5802_, v___y_5803_, v___y_5804_);
v___y_5810_ = _res.v0;
v___y_5811_ = _res.v1;
}
if (v___y_5811_ == 0)
{
lean_object* v_ofNatZero_5812_; lean_object* v___x_5813_; uint8_t v_tag_5814_; 
v_ofNatZero_5812_ = lean_ctor_get(v___y_5810_, 18);
lean_inc_ref(v_ofNatZero_5812_);
lean_dec(v___y_5810_);
v___x_5813_ = l_Lean_mkAppB(v___y_5806_, v___y_5808_, v_ofNatZero_5812_);
v_tag_5814_ = 0;
struct lean_results_1 _res = {v___x_5813_, v_tag_5814_};
return _res;
}
else
{
uint8_t v_tag_5815_; 
lean_dec(v___y_5808_);
lean_dec(v___y_5806_);
v_tag_5815_ = 1;
struct lean_results_1 _res = {v___y_5810_, v_tag_5815_};
return _res;
}
}
else
{
lean_dec(v___y_5806_);
struct lean_results_1 _res = {v___y_5808_, v___y_5809_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5806_, v___y_5807_};
return _res;
}
}
else
{
lean_object* v___y_5816_; uint8_t v___y_5817_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___redArg(v___y_5794_, v___y_5795_, v___y_5796_, v___y_5797_, v___y_5798_, v___y_5799_, v___y_5800_, v___y_5801_, v___y_5802_, v___y_5803_, v___y_5804_);
v___y_5816_ = _res.v0;
v___y_5817_ = _res.v1;
}
if (v___y_5817_ == 0)
{
lean_object* v___y_5818_; uint8_t v___y_5819_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__1_spec__2(v_p_5791_, v___y_5793_, v___y_5794_, v___y_5795_, v___y_5796_, v___y_5797_, v___y_5798_, v___y_5799_, v___y_5800_, v___y_5801_, v___y_5802_, v___y_5803_, v___y_5804_);
v___y_5818_ = _res.v0;
v___y_5819_ = _res.v1;
}
if (v___y_5819_ == 0)
{
lean_object* v___y_5820_; uint8_t v___y_5821_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_5794_, v___y_5795_, v___y_5796_, v___y_5797_, v___y_5798_, v___y_5799_, v___y_5800_, v___y_5801_, v___y_5802_, v___y_5803_, v___y_5804_);
v___y_5820_ = _res.v0;
v___y_5821_ = _res.v1;
}
if (v___y_5821_ == 0)
{
lean_object* v_ofNatZero_5822_; lean_object* v___x_5823_; uint8_t v_tag_5824_; 
v_ofNatZero_5822_ = lean_ctor_get(v___y_5820_, 18);
lean_inc_ref(v_ofNatZero_5822_);
lean_dec(v___y_5820_);
v___x_5823_ = l_Lean_mkAppB(v___y_5816_, v___y_5818_, v_ofNatZero_5822_);
v_tag_5824_ = 0;
struct lean_results_1 _res = {v___x_5823_, v_tag_5824_};
return _res;
}
else
{
uint8_t v_tag_5825_; 
lean_dec(v___y_5818_);
lean_dec(v___y_5816_);
v_tag_5825_ = 1;
struct lean_results_1 _res = {v___y_5820_, v_tag_5825_};
return _res;
}
}
else
{
lean_dec(v___y_5816_);
struct lean_results_1 _res = {v___y_5818_, v___y_5819_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5816_, v___y_5817_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3___boxed(lean_object* v_p_5826_, lean_object* v_strict_5827_, lean_object* v___y_5828_, lean_object* v___y_5829_, lean_object* v___y_5830_, lean_object* v___y_5831_, lean_object* v___y_5832_, lean_object* v___y_5833_, lean_object* v___y_5834_, lean_object* v___y_5835_, lean_object* v___y_5836_, lean_object* v___y_5837_, lean_object* v___y_5838_, lean_object* v___y_5839_, lean_object* v___y_5840_){
_start:
{
uint8_t v_strict_boxed_5841_; lean_object* v_res_5842_; 
v_strict_boxed_5841_ = lean_unbox(v_strict_5827_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3(v_p_5826_, v_strict_boxed_5841_, v___y_5828_, v___y_5829_, v___y_5830_, v___y_5831_, v___y_5832_, v___y_5833_, v___y_5834_, v___y_5835_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_);
v_res_5842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5842_, 0, _res.v0);
}
lean_dec(v___y_5839_);
lean_dec_ref(v___y_5838_);
lean_dec(v___y_5837_);
lean_dec_ref(v___y_5836_);
lean_dec(v___y_5835_);
lean_dec_ref(v___y_5834_);
lean_dec(v___y_5833_);
lean_dec_ref(v___y_5832_);
lean_dec(v___y_5831_);
lean_dec(v___y_5830_);
lean_dec(v___y_5829_);
lean_dec(v___y_5828_);
lean_dec(v_p_5826_);
return v_res_5842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2(lean_object* v_c_5843_, lean_object* v___y_5844_, lean_object* v___y_5845_, lean_object* v___y_5846_, lean_object* v___y_5847_, lean_object* v___y_5848_, lean_object* v___y_5849_, lean_object* v___y_5850_, lean_object* v___y_5851_, lean_object* v___y_5852_, lean_object* v___y_5853_, lean_object* v___y_5854_, lean_object* v___y_5855_){
_start:
{
lean_object* v_p_5857_; uint8_t v_strict_5858_; 
v_p_5857_ = lean_ctor_get(v_c_5843_, 0);
v_strict_5858_ = lean_ctor_get_uint8(v_c_5843_, sizeof(void*)*2);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3(v_p_5857_, v_strict_5858_, v___y_5844_, v___y_5845_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_, v___y_5854_, v___y_5855_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2___boxed(lean_object* v_c_5861_, lean_object* v___y_5862_, lean_object* v___y_5863_, lean_object* v___y_5864_, lean_object* v___y_5865_, lean_object* v___y_5866_, lean_object* v___y_5867_, lean_object* v___y_5868_, lean_object* v___y_5869_, lean_object* v___y_5870_, lean_object* v___y_5871_, lean_object* v___y_5872_, lean_object* v___y_5873_, lean_object* v___y_5874_){
_start:
{
lean_object* v_res_5875_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2(v_c_5861_, v___y_5862_, v___y_5863_, v___y_5864_, v___y_5865_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_);
v_res_5875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5875_, 0, _res.v0);
}
lean_dec(v___y_5873_);
lean_dec_ref(v___y_5872_);
lean_dec(v___y_5871_);
lean_dec_ref(v___y_5870_);
lean_dec(v___y_5869_);
lean_dec_ref(v___y_5868_);
lean_dec(v___y_5867_);
lean_dec_ref(v___y_5866_);
lean_dec(v___y_5865_);
lean_dec(v___y_5864_);
lean_dec(v___y_5863_);
lean_dec(v___y_5862_);
lean_dec_ref(v_c_5861_);
return v_res_5875_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__1(void){
_start:
{
lean_object* v___x_5877_; lean_object* v___x_5878_; 
v___x_5877_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__0));
v___x_5878_ = l_Lean_stringToMessageData(v___x_5877_);
return v___x_5878_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__3(void){
_start:
{
lean_object* v___x_5880_; lean_object* v___x_5881_; 
v___x_5880_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__2));
v___x_5881_ = l_Lean_stringToMessageData(v___x_5880_);
return v___x_5881_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__4(void){
_start:
{
lean_object* v___x_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; 
v___x_5882_ = lean_box(0);
v___x_5883_ = lean_unsigned_to_nat(16u);
v___x_5884_ = lean_mk_array(v___x_5883_, v___x_5882_);
return v___x_5884_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__5(void){
_start:
{
lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; 
v___x_5885_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__4, &l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__4);
v___x_5886_ = lean_unsigned_to_nat(0u);
v___x_5887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5887_, 0, v___x_5886_);
lean_ctor_set(v___x_5887_, 1, v___x_5885_);
return v___x_5887_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__6(void){
_start:
{
lean_object* v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; 
v___x_5888_ = lean_box(1);
v___x_5889_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__5, &l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__5_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__5);
v___x_5890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5890_, 0, v___x_5889_);
lean_ctor_set(v___x_5890_, 1, v___x_5888_);
return v___x_5890_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__8(void){
_start:
{
lean_object* v___x_5892_; lean_object* v___x_5893_; 
v___x_5892_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__7));
v___x_5893_ = l_Lean_stringToMessageData(v___x_5892_);
return v___x_5893_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__10(void){
_start:
{
lean_object* v___x_5895_; lean_object* v___x_5896_; 
v___x_5895_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__9));
v___x_5896_ = l_Lean_stringToMessageData(v___x_5895_);
return v___x_5896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resolveConflict(lean_object* v_h_5897_, lean_object* v_a_5898_, lean_object* v_a_5899_, lean_object* v_a_5900_, lean_object* v_a_5901_, lean_object* v_a_5902_, lean_object* v_a_5903_, lean_object* v_a_5904_, lean_object* v_a_5905_, lean_object* v_a_5906_, lean_object* v_a_5907_, lean_object* v_a_5908_, lean_object* v_a_5909_){
_start:
{
lean_object* v_toCold_5911_; lean_object* v_inheritedTraceOptions_5912_; lean_object* v_cls_5913_; lean_object* v___y_5915_; lean_object* v___y_5916_; lean_object* v___y_5917_; lean_object* v___y_5918_; lean_object* v___y_5919_; lean_object* v___y_5920_; lean_object* v___y_5921_; lean_object* v___y_5922_; lean_object* v___y_5923_; uint8_t v___y_5924_; lean_object* v___y_5925_; lean_object* v___y_5926_; lean_object* v___y_5927_; lean_object* v___y_5928_; lean_object* v___y_5929_; lean_object* v___y_5930_; lean_object* v___y_5931_; uint8_t v___y_5960_; lean_object* v___y_5961_; lean_object* v___y_5962_; lean_object* v_c_5963_; lean_object* v_fvarId_5964_; lean_object* v___y_5965_; lean_object* v___y_5966_; lean_object* v___y_5967_; lean_object* v___y_5968_; lean_object* v___y_5969_; lean_object* v___y_5970_; lean_object* v___y_5971_; lean_object* v___y_5972_; lean_object* v___y_5973_; lean_object* v___y_5974_; lean_object* v___y_5975_; lean_object* v___y_5976_; lean_object* v___y_5980_; lean_object* v___y_5981_; lean_object* v___y_5982_; lean_object* v___y_5983_; lean_object* v___y_5984_; lean_object* v___y_5985_; lean_object* v___y_5986_; lean_object* v___y_5987_; lean_object* v___y_5988_; lean_object* v___y_5989_; lean_object* v___y_5990_; lean_object* v___y_5991_; lean_object* v___y_5992_; lean_object* v___y_5993_; lean_object* v___y_6024_; lean_object* v___y_6025_; lean_object* v___y_6026_; lean_object* v___y_6027_; lean_object* v___y_6028_; lean_object* v___y_6029_; lean_object* v___y_6030_; lean_object* v___y_6031_; lean_object* v___y_6032_; lean_object* v___y_6033_; lean_object* v___y_6034_; lean_object* v___y_6035_; lean_object* v___y_6064_; uint8_t v___y_6065_; uint8_t v___x_6066_; 
v_toCold_5911_ = lean_ctor_get(v_a_5908_, 0);
v_inheritedTraceOptions_5912_ = lean_ctor_get(v_toCold_5911_, 11);
v_cls_5913_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0(v_cls_5913_, v_inheritedTraceOptions_5912_, v_a_5898_, v_a_5899_, v_a_5900_, v_a_5901_, v_a_5902_, v_a_5903_, v_a_5904_, v_a_5905_, v_a_5906_, v_a_5907_, v_a_5908_, v_a_5909_);
v___y_6064_ = _res.v0;
v___y_6065_ = _res.v1;
}
v___x_6066_ = lean_unbox(v___y_6064_);
lean_dec(v___y_6064_);
if (v___x_6066_ == 0)
{
v___y_6024_ = v_a_5898_;
v___y_6025_ = v_a_5899_;
v___y_6026_ = v_a_5900_;
v___y_6027_ = v_a_5901_;
v___y_6028_ = v_a_5902_;
v___y_6029_ = v_a_5903_;
v___y_6030_ = v_a_5904_;
v___y_6031_ = v_a_5905_;
v___y_6032_ = v_a_5906_;
v___y_6033_ = v_a_5907_;
v___y_6034_ = v_a_5908_;
v___y_6035_ = v_a_5909_;
goto v___jp_6023_;
}
else
{
lean_object* v___x_6067_; lean_object* v_cases_6068_; lean_object* v___x_6070_; uint8_t v_isShared_6071_; uint8_t v_isSharedCheck_6083_; 
v___x_6067_ = lean_st_ref_get(v_a_5898_);
v_cases_6068_ = lean_ctor_get(v___x_6067_, 0);
v_isSharedCheck_6083_ = !lean_is_exclusive(v___x_6067_);
if (v_isSharedCheck_6083_ == 0)
{
lean_object* v_unused_6084_; 
v_unused_6084_ = lean_ctor_get(v___x_6067_, 1);
lean_dec(v_unused_6084_);
v___x_6070_ = v___x_6067_;
v_isShared_6071_ = v_isSharedCheck_6083_;
goto v_resetjp_6069_;
}
else
{
lean_inc(v_cases_6068_);
lean_dec(v___x_6067_);
v___x_6070_ = lean_box(0);
v_isShared_6071_ = v_isSharedCheck_6083_;
goto v_resetjp_6069_;
}
v_resetjp_6069_:
{
lean_object* v___x_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; lean_object* v___x_6076_; lean_object* v___x_6077_; lean_object* v___x_6079_; 
v___x_6072_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__10, &l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__10);
v___x_6073_ = l_Lean_PersistentArray_toList___redArg(v_cases_6068_);
lean_dec_ref(v_cases_6068_);
v___x_6074_ = lean_box(0);
v___x_6075_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__6(v___x_6073_, v___x_6074_);
v___x_6076_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__5(v___x_6075_, v___x_6074_);
v___x_6077_ = l_Lean_MessageData_ofList(v___x_6076_);
if (v_isShared_6071_ == 0)
{
lean_ctor_set_tag(v___x_6070_, 8);
lean_ctor_set(v___x_6070_, 1, v___x_6077_);
lean_ctor_set(v___x_6070_, 0, v___x_6072_);
v___x_6079_ = v___x_6070_;
goto v_reusejp_6078_;
}
else
{
lean_object* v_reuseFailAlloc_6082_; 
v_reuseFailAlloc_6082_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6082_, 0, v___x_6072_);
lean_ctor_set(v_reuseFailAlloc_6082_, 1, v___x_6077_);
v___x_6079_ = v_reuseFailAlloc_6082_;
goto v_reusejp_6078_;
}
v_reusejp_6078_:
{
lean_object* v___y_6080_; uint8_t v___y_6081_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v_cls_5913_, v___x_6079_, v_a_5906_, v_a_5907_, v_a_5908_, v_a_5909_);
v___y_6080_ = _res.v0;
v___y_6081_ = _res.v1;
}
if (v___y_6081_ == 0)
{
lean_dec(v___y_6080_);
v___y_6024_ = v_a_5898_;
v___y_6025_ = v_a_5899_;
v___y_6026_ = v_a_5900_;
v___y_6027_ = v_a_5901_;
v___y_6028_ = v_a_5902_;
v___y_6029_ = v_a_5903_;
v___y_6030_ = v_a_5904_;
v___y_6031_ = v_a_5905_;
v___y_6032_ = v_a_5906_;
v___y_6033_ = v_a_5907_;
v___y_6034_ = v_a_5908_;
v___y_6035_ = v_a_5909_;
goto v___jp_6023_;
}
else
{
lean_dec_ref(v_h_5897_);
struct lean_results_1 _res = {v___y_6080_, v___y_6081_};
return _res;
}
}
}
}
v___jp_5914_:
{
lean_object* v_toCold_5932_; lean_object* v_options_5933_; lean_object* v_p_5934_; lean_object* v_inheritedTraceOptions_5935_; uint8_t v_hasTrace_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; 
v_toCold_5932_ = lean_ctor_get(v___y_5919_, 0);
v_options_5933_ = lean_ctor_get(v_toCold_5932_, 2);
v_p_5934_ = lean_ctor_get(v___y_5915_, 0);
v_inheritedTraceOptions_5935_ = lean_ctor_get(v_toCold_5932_, 11);
v_hasTrace_5936_ = lean_ctor_get_uint8(v_options_5933_, sizeof(void*)*1);
v___x_5937_ = lean_mk_empty_array_with_capacity(v___y_5931_);
lean_dec(v___y_5931_);
v___x_5938_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__1_spec__1(v___x_5937_, v___y_5929_);
v___x_5939_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__1);
lean_inc(v_p_5934_);
v___x_5940_ = l_Lean_Grind_Linarith_Poly_mul(v_p_5934_, v___x_5939_);
v___x_5941_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_5941_, 0, v___y_5915_);
lean_ctor_set(v___x_5941_, 1, v___y_5928_);
lean_ctor_set(v___x_5941_, 2, v_h_5897_);
lean_ctor_set(v___x_5941_, 3, v___x_5938_);
v___x_5942_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_5942_, 0, v___x_5940_);
lean_ctor_set(v___x_5942_, 1, v___x_5941_);
lean_ctor_set_uint8(v___x_5942_, sizeof(void*)*2, v___y_5924_);
if (v_hasTrace_5936_ == 0)
{
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_5942_, v___y_5916_, v___y_5926_, v___y_5922_, v___y_5921_, v___y_5917_, v___y_5920_, v___y_5923_, v___y_5918_, v___y_5927_, v___y_5919_, v___y_5930_);
}
else
{
lean_object* v___x_5945_; uint8_t v___x_5946_; 
v___x_5945_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__2___redArg___lam__0___closed__2);
v___x_5946_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5935_, v_options_5933_, v___x_5945_);
if (v___x_5946_ == 0)
{
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_5942_, v___y_5916_, v___y_5926_, v___y_5922_, v___y_5921_, v___y_5917_, v___y_5920_, v___y_5923_, v___y_5918_, v___y_5927_, v___y_5919_, v___y_5930_);
}
else
{
lean_object* v___y_5949_; uint8_t v___y_5950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2(v___x_5942_, v___y_5925_, v___y_5916_, v___y_5926_, v___y_5922_, v___y_5921_, v___y_5917_, v___y_5920_, v___y_5923_, v___y_5918_, v___y_5927_, v___y_5919_, v___y_5930_);
v___y_5949_ = _res.v0;
v___y_5950_ = _res.v1;
}
if (v___y_5950_ == 0)
{
lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; lean_object* v___y_5954_; uint8_t v___y_5955_; 
v___x_5951_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__1, &l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__1);
v___x_5952_ = l_Lean_MessageData_ofExpr(v___y_5949_);
v___x_5953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5953_, 0, v___x_5951_);
lean_ctor_set(v___x_5953_, 1, v___x_5952_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v_cls_5913_, v___x_5953_, v___y_5918_, v___y_5927_, v___y_5919_, v___y_5930_);
v___y_5954_ = _res.v0;
v___y_5955_ = _res.v1;
}
if (v___y_5955_ == 0)
{
lean_dec(v___y_5954_);
return l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_assert(v___x_5942_, v___y_5916_, v___y_5926_, v___y_5922_, v___y_5921_, v___y_5917_, v___y_5920_, v___y_5923_, v___y_5918_, v___y_5927_, v___y_5919_, v___y_5930_);
}
else
{
lean_dec_ref_known(v___x_5942_, 2);
struct lean_results_1 _res = {v___y_5954_, v___y_5955_};
return _res;
}
}
else
{
uint8_t v_tag_5958_; 
lean_dec_ref_known(v___x_5942_, 2);
v_tag_5958_ = 1;
struct lean_results_1 _res = {v___y_5949_, v_tag_5958_};
return _res;
}
}
}
}
v___jp_5959_:
{
lean_object* v___x_5977_; 
v___x_5977_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg(v_fvarId_5964_, v___y_5962_);
if (!lean_is_scalar(v___x_5977_))
{
lean_object* v_size_5978_; 
lean_dec(v___y_5961_);
v_size_5978_ = lean_ctor_get(v___x_5977_, 0);
lean_inc(v_size_5978_);
v___y_5915_ = v_c_5963_;
v___y_5916_ = v___y_5966_;
v___y_5917_ = v___y_5970_;
v___y_5918_ = v___y_5973_;
v___y_5919_ = v___y_5975_;
v___y_5920_ = v___y_5971_;
v___y_5921_ = v___y_5969_;
v___y_5922_ = v___y_5968_;
v___y_5923_ = v___y_5972_;
v___y_5924_ = v___y_5960_;
v___y_5925_ = v___y_5965_;
v___y_5926_ = v___y_5967_;
v___y_5927_ = v___y_5974_;
v___y_5928_ = v_fvarId_5964_;
v___y_5929_ = v___x_5977_;
v___y_5930_ = v___y_5976_;
v___y_5931_ = v_size_5978_;
goto v___jp_5914_;
}
else
{
v___y_5915_ = v_c_5963_;
v___y_5916_ = v___y_5966_;
v___y_5917_ = v___y_5970_;
v___y_5918_ = v___y_5973_;
v___y_5919_ = v___y_5975_;
v___y_5920_ = v___y_5971_;
v___y_5921_ = v___y_5969_;
v___y_5922_ = v___y_5968_;
v___y_5923_ = v___y_5972_;
v___y_5924_ = v___y_5960_;
v___y_5925_ = v___y_5965_;
v___y_5926_ = v___y_5967_;
v___y_5927_ = v___y_5974_;
v___y_5928_ = v_fvarId_5964_;
v___y_5929_ = v___x_5977_;
v___y_5930_ = v___y_5976_;
v___y_5931_ = v___y_5961_;
goto v___jp_5914_;
}
}
v___jp_5979_:
{
if (!lean_is_scalar(v___y_5981_))
{
uint8_t v___x_5994_; lean_object* v___y_5995_; uint8_t v___y_5996_; 
v___x_5994_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase(v___y_5981_, v___y_5982_, v___y_5983_, v___y_5984_, v___y_5985_, v___y_5986_, v___y_5987_, v___y_5988_, v___y_5989_, v___y_5990_, v___y_5991_, v___y_5992_, v___y_5993_);
v___y_5995_ = _res.v0;
v___y_5996_ = _res.v1;
}
if (v___y_5996_ == 0)
{
lean_object* v___f_5997_; lean_object* v___x_5998_; lean_object* v___y_5999_; uint8_t v___y_6000_; 
lean_inc(v___y_5995_);
lean_inc(v___y_5983_);
v___f_5997_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__1___boxed), 3, 2);
lean_closure_set(v___f_5997_, 0, v___y_5983_);
lean_closure_set(v___f_5997_, 1, v___y_5995_);
v___x_5998_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_5998_, v___f_5997_, v___y_5984_);
v___y_5999_ = _res.v0;
v___y_6000_ = _res.v1;
}
if (v___y_6000_ == 0)
{
lean_object* v_toCold_6001_; lean_object* v_inheritedTraceOptions_6002_; lean_object* v___y_6003_; uint8_t v___y_6004_; uint8_t v___x_6005_; 
lean_dec(v___y_5999_);
v_toCold_6001_ = lean_ctor_get(v___y_5992_, 0);
v_inheritedTraceOptions_6002_ = lean_ctor_get(v_toCold_6001_, 11);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0(v_cls_5913_, v_inheritedTraceOptions_6002_, v___y_5982_, v___y_5983_, v___y_5984_, v___y_5985_, v___y_5986_, v___y_5987_, v___y_5988_, v___y_5989_, v___y_5990_, v___y_5991_, v___y_5992_, v___y_5993_);
v___y_6003_ = _res.v0;
v___y_6004_ = _res.v1;
}
v___x_6005_ = lean_unbox(v___y_6003_);
lean_dec(v___y_6003_);
if (v___x_6005_ == 0)
{
lean_object* v_c_6006_; lean_object* v_fvarId_6007_; 
v_c_6006_ = lean_ctor_get(v___y_5995_, 0);
lean_inc_ref(v_c_6006_);
v_fvarId_6007_ = lean_ctor_get(v___y_5995_, 1);
lean_inc(v_fvarId_6007_);
lean_dec(v___y_5995_);
v___y_5960_ = v___x_5994_;
v___y_5961_ = v___y_5980_;
v___y_5962_ = v___y_5981_;
v_c_5963_ = v_c_6006_;
v_fvarId_5964_ = v_fvarId_6007_;
v___y_5965_ = v___y_5982_;
v___y_5966_ = v___y_5983_;
v___y_5967_ = v___y_5984_;
v___y_5968_ = v___y_5985_;
v___y_5969_ = v___y_5986_;
v___y_5970_ = v___y_5987_;
v___y_5971_ = v___y_5988_;
v___y_5972_ = v___y_5989_;
v___y_5973_ = v___y_5990_;
v___y_5974_ = v___y_5991_;
v___y_5975_ = v___y_5992_;
v___y_5976_ = v___y_5993_;
goto v___jp_5959_;
}
else
{
lean_object* v_c_6008_; lean_object* v_fvarId_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___y_6013_; uint8_t v___y_6014_; 
v_c_6008_ = lean_ctor_get(v___y_5995_, 0);
lean_inc_ref(v_c_6008_);
v_fvarId_6009_ = lean_ctor_get(v___y_5995_, 1);
lean_inc_n(v_fvarId_6009_, 2);
lean_dec(v___y_5995_);
v___x_6010_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__3, &l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__3);
v___x_6011_ = l_Lean_MessageData_ofName(v_fvarId_6009_);
v___x_6012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6012_, 0, v___x_6010_);
lean_ctor_set(v___x_6012_, 1, v___x_6011_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v_cls_5913_, v___x_6012_, v___y_5990_, v___y_5991_, v___y_5992_, v___y_5993_);
v___y_6013_ = _res.v0;
v___y_6014_ = _res.v1;
}
if (v___y_6014_ == 0)
{
lean_dec(v___y_6013_);
v___y_5960_ = v___x_5994_;
v___y_5961_ = v___y_5980_;
v___y_5962_ = v___y_5981_;
v_c_5963_ = v_c_6008_;
v_fvarId_5964_ = v_fvarId_6009_;
v___y_5965_ = v___y_5982_;
v___y_5966_ = v___y_5983_;
v___y_5967_ = v___y_5984_;
v___y_5968_ = v___y_5985_;
v___y_5969_ = v___y_5986_;
v___y_5970_ = v___y_5987_;
v___y_5971_ = v___y_5988_;
v___y_5972_ = v___y_5989_;
v___y_5973_ = v___y_5990_;
v___y_5974_ = v___y_5991_;
v___y_5975_ = v___y_5992_;
v___y_5976_ = v___y_5993_;
goto v___jp_5959_;
}
else
{
lean_dec(v_fvarId_6009_);
lean_dec_ref(v_c_6008_);
lean_dec_ref_known(v___y_5981_, 5);
lean_dec(v___y_5980_);
lean_dec_ref(v_h_5897_);
struct lean_results_1 _res = {v___y_6013_, v___y_6014_};
return _res;
}
}
}
else
{
lean_dec(v___y_5995_);
lean_dec_ref_known(v___y_5981_, 5);
lean_dec(v___y_5980_);
lean_dec_ref(v_h_5897_);
struct lean_results_1 _res = {v___y_5999_, v___y_6000_};
return _res;
}
}
else
{
uint8_t v_tag_6015_; 
lean_dec_ref_known(v___y_5981_, 5);
lean_dec(v___y_5980_);
lean_dec_ref(v_h_5897_);
v_tag_6015_ = 1;
struct lean_results_1 _res = {v___y_5995_, v_tag_6015_};
return _res;
}
}
else
{
lean_object* v___y_6016_; uint8_t v___y_6017_; 
lean_dec(v___y_5980_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_UnsatProof_toExprProof(v_h_5897_, v___y_5983_, v___y_5984_, v___y_5985_, v___y_5986_, v___y_5987_, v___y_5988_, v___y_5989_, v___y_5990_, v___y_5991_, v___y_5992_, v___y_5993_);
v___y_6016_ = _res.v0;
v___y_6017_ = _res.v1;
}
if (v___y_6017_ == 0)
{
lean_object* v___y_6018_; uint8_t v___y_6019_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_closeGoal(v___y_6016_, v___y_5984_, v___y_5985_, v___y_5986_, v___y_5987_, v___y_5988_, v___y_5989_, v___y_5990_, v___y_5991_, v___y_5992_, v___y_5993_);
v___y_6018_ = _res.v0;
v___y_6019_ = _res.v1;
}
if (v___y_6019_ == 0)
{
lean_object* v___x_6020_; uint8_t v_tag_6021_; 
lean_dec(v___y_6018_);
v___x_6020_ = lean_box(0);
v_tag_6021_ = 0;
struct lean_results_1 _res = {v___x_6020_, v_tag_6021_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_6018_, v___y_6019_};
return _res;
}
}
else
{
uint8_t v_tag_6022_; 
v_tag_6022_ = 1;
struct lean_results_1 _res = {v___y_6016_, v_tag_6022_};
return _res;
}
}
}
v___jp_6023_:
{
lean_object* v___x_6036_; lean_object* v_decVars_6037_; lean_object* v___x_6038_; lean_object* v___x_6039_; lean_object* v___x_6040_; lean_object* v_snd_6041_; lean_object* v_toCold_6042_; lean_object* v_found_6043_; lean_object* v___x_6045_; uint8_t v_isShared_6046_; uint8_t v_isSharedCheck_6062_; 
v___x_6036_ = lean_st_ref_get(v___y_6024_);
v_decVars_6037_ = lean_ctor_get(v___x_6036_, 1);
lean_inc(v_decVars_6037_);
lean_dec(v___x_6036_);
v___x_6038_ = lean_unsigned_to_nat(0u);
v___x_6039_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__6, &l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__6);
lean_inc_ref(v_h_5897_);
v___x_6040_ = l_Lean_Meta_Grind_Arith_Linear_UnsatProof_collectDecVars(v_h_5897_, v_decVars_6037_, v___x_6039_);
lean_dec(v_decVars_6037_);
v_snd_6041_ = lean_ctor_get(v___x_6040_, 1);
lean_inc(v_snd_6041_);
lean_dec_ref(v___x_6040_);
v_toCold_6042_ = lean_ctor_get(v___y_6034_, 0);
v_found_6043_ = lean_ctor_get(v_snd_6041_, 1);
v_isSharedCheck_6062_ = !lean_is_exclusive(v_snd_6041_);
if (v_isSharedCheck_6062_ == 0)
{
lean_object* v_unused_6063_; 
v_unused_6063_ = lean_ctor_get(v_snd_6041_, 0);
lean_dec(v_unused_6063_);
v___x_6045_ = v_snd_6041_;
v_isShared_6046_ = v_isSharedCheck_6062_;
goto v_resetjp_6044_;
}
else
{
lean_inc(v_found_6043_);
lean_dec(v_snd_6041_);
v___x_6045_ = lean_box(0);
v_isShared_6046_ = v_isSharedCheck_6062_;
goto v_resetjp_6044_;
}
v_resetjp_6044_:
{
lean_object* v_inheritedTraceOptions_6047_; lean_object* v___y_6048_; uint8_t v___y_6049_; uint8_t v___x_6050_; 
v_inheritedTraceOptions_6047_ = lean_ctor_get(v_toCold_6042_, 11);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveConflict___lam__0(v_cls_5913_, v_inheritedTraceOptions_6047_, v___y_6024_, v___y_6025_, v___y_6026_, v___y_6027_, v___y_6028_, v___y_6029_, v___y_6030_, v___y_6031_, v___y_6032_, v___y_6033_, v___y_6034_, v___y_6035_);
v___y_6048_ = _res.v0;
v___y_6049_ = _res.v1;
}
v___x_6050_ = lean_unbox(v___y_6048_);
lean_dec(v___y_6048_);
if (v___x_6050_ == 0)
{
lean_del_object(v___x_6045_);
v___y_5980_ = v___x_6038_;
v___y_5981_ = v_found_6043_;
v___y_5982_ = v___y_6024_;
v___y_5983_ = v___y_6025_;
v___y_5984_ = v___y_6026_;
v___y_5985_ = v___y_6027_;
v___y_5986_ = v___y_6028_;
v___y_5987_ = v___y_6029_;
v___y_5988_ = v___y_6030_;
v___y_5989_ = v___y_6031_;
v___y_5990_ = v___y_6032_;
v___y_5991_ = v___y_6033_;
v___y_5992_ = v___y_6034_;
v___y_5993_ = v___y_6035_;
goto v___jp_5979_;
}
else
{
lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; lean_object* v___x_6058_; 
v___x_6051_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__8, &l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveConflict___closed__8);
v___x_6052_ = lean_box(0);
v___x_6053_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__3(v___x_6052_, v_found_6043_);
v___x_6054_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__4(v___x_6053_, v___x_6052_);
v___x_6055_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__5(v___x_6054_, v___x_6052_);
v___x_6056_ = l_Lean_MessageData_ofList(v___x_6055_);
if (v_isShared_6046_ == 0)
{
lean_ctor_set_tag(v___x_6045_, 8);
lean_ctor_set(v___x_6045_, 1, v___x_6056_);
lean_ctor_set(v___x_6045_, 0, v___x_6051_);
v___x_6058_ = v___x_6045_;
goto v_reusejp_6057_;
}
else
{
lean_object* v_reuseFailAlloc_6061_; 
v_reuseFailAlloc_6061_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6061_, 0, v___x_6051_);
lean_ctor_set(v_reuseFailAlloc_6061_, 1, v___x_6056_);
v___x_6058_ = v_reuseFailAlloc_6061_;
goto v_reusejp_6057_;
}
v_reusejp_6057_:
{
lean_object* v___y_6059_; uint8_t v___y_6060_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v_cls_5913_, v___x_6058_, v___y_6032_, v___y_6033_, v___y_6034_, v___y_6035_);
v___y_6059_ = _res.v0;
v___y_6060_ = _res.v1;
}
if (v___y_6060_ == 0)
{
lean_dec(v___y_6059_);
v___y_5980_ = v___x_6038_;
v___y_5981_ = v_found_6043_;
v___y_5982_ = v___y_6024_;
v___y_5983_ = v___y_6025_;
v___y_5984_ = v___y_6026_;
v___y_5985_ = v___y_6027_;
v___y_5986_ = v___y_6028_;
v___y_5987_ = v___y_6029_;
v___y_5988_ = v___y_6030_;
v___y_5989_ = v___y_6031_;
v___y_5990_ = v___y_6032_;
v___y_5991_ = v___y_6033_;
v___y_5992_ = v___y_6034_;
v___y_5993_ = v___y_6035_;
goto v___jp_5979_;
}
else
{
lean_dec(v_found_6043_);
lean_dec_ref(v_h_5897_);
struct lean_results_1 _res = {v___y_6059_, v___y_6060_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resolveConflict___boxed(lean_object* v_h_6085_, lean_object* v_a_6086_, lean_object* v_a_6087_, lean_object* v_a_6088_, lean_object* v_a_6089_, lean_object* v_a_6090_, lean_object* v_a_6091_, lean_object* v_a_6092_, lean_object* v_a_6093_, lean_object* v_a_6094_, lean_object* v_a_6095_, lean_object* v_a_6096_, lean_object* v_a_6097_, lean_object* v_a_6098_){
_start:
{
lean_object* v_res_6099_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveConflict(v_h_6085_, v_a_6086_, v_a_6087_, v_a_6088_, v_a_6089_, v_a_6090_, v_a_6091_, v_a_6092_, v_a_6093_, v_a_6094_, v_a_6095_, v_a_6096_, v_a_6097_);
v_res_6099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6099_, 0, _res.v0);
}
lean_dec(v_a_6097_);
lean_dec_ref(v_a_6096_);
lean_dec(v_a_6095_);
lean_dec_ref(v_a_6094_);
lean_dec(v_a_6093_);
lean_dec_ref(v_a_6092_);
lean_dec(v_a_6091_);
lean_dec_ref(v_a_6090_);
lean_dec(v_a_6089_);
lean_dec(v_a_6088_);
lean_dec(v_a_6087_);
lean_dec(v_a_6086_);
return v_res_6099_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0(lean_object* v_00_u03b2_6100_, lean_object* v_k_6101_, lean_object* v_t_6102_, lean_object* v_h_6103_){
_start:
{
lean_object* v___x_6104_; 
v___x_6104_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___redArg(v_k_6101_, v_t_6102_);
return v___x_6104_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0___boxed(lean_object* v_00_u03b2_6105_, lean_object* v_k_6106_, lean_object* v_t_6107_, lean_object* v_h_6108_){
_start:
{
lean_object* v_res_6109_; 
v_res_6109_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__0(v_00_u03b2_6105_, v_k_6106_, v_t_6107_, v_h_6108_);
lean_dec(v_k_6106_);
return v_res_6109_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__1(lean_object* v_init_6110_, lean_object* v_t_6111_){
_start:
{
lean_object* v___x_6112_; 
v___x_6112_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__1_spec__1(v_init_6110_, v_t_6111_);
return v___x_6112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4(lean_object* v___y_6113_, lean_object* v___y_6114_, lean_object* v___y_6115_, lean_object* v___y_6116_, lean_object* v___y_6117_, lean_object* v___y_6118_, lean_object* v___y_6119_, lean_object* v___y_6120_, lean_object* v___y_6121_, lean_object* v___y_6122_, lean_object* v___y_6123_, lean_object* v___y_6124_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___redArg(v___y_6114_, v___y_6115_, v___y_6116_, v___y_6117_, v___y_6118_, v___y_6119_, v___y_6120_, v___y_6121_, v___y_6122_, v___y_6123_, v___y_6124_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4___boxed(lean_object* v___y_6128_, lean_object* v___y_6129_, lean_object* v___y_6130_, lean_object* v___y_6131_, lean_object* v___y_6132_, lean_object* v___y_6133_, lean_object* v___y_6134_, lean_object* v___y_6135_, lean_object* v___y_6136_, lean_object* v___y_6137_, lean_object* v___y_6138_, lean_object* v___y_6139_, lean_object* v___y_6140_){
_start:
{
lean_object* v_res_6141_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLeFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__4(v___y_6128_, v___y_6129_, v___y_6130_, v___y_6131_, v___y_6132_, v___y_6133_, v___y_6134_, v___y_6135_, v___y_6136_, v___y_6137_, v___y_6138_, v___y_6139_);
v_res_6141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6141_, 0, _res.v0);
}
lean_dec(v___y_6139_);
lean_dec_ref(v___y_6138_);
lean_dec(v___y_6137_);
lean_dec_ref(v___y_6136_);
lean_dec(v___y_6135_);
lean_dec_ref(v___y_6134_);
lean_dec(v___y_6133_);
lean_dec_ref(v___y_6132_);
lean_dec(v___y_6131_);
lean_dec(v___y_6130_);
lean_dec(v___y_6129_);
lean_dec(v___y_6128_);
return v_res_6141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5(lean_object* v___y_6142_, lean_object* v___y_6143_, lean_object* v___y_6144_, lean_object* v___y_6145_, lean_object* v___y_6146_, lean_object* v___y_6147_, lean_object* v___y_6148_, lean_object* v___y_6149_, lean_object* v___y_6150_, lean_object* v___y_6151_, lean_object* v___y_6152_, lean_object* v___y_6153_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___redArg(v___y_6143_, v___y_6144_, v___y_6145_, v___y_6146_, v___y_6147_, v___y_6148_, v___y_6149_, v___y_6150_, v___y_6151_, v___y_6152_, v___y_6153_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5___boxed(lean_object* v___y_6157_, lean_object* v___y_6158_, lean_object* v___y_6159_, lean_object* v___y_6160_, lean_object* v___y_6161_, lean_object* v___y_6162_, lean_object* v___y_6163_, lean_object* v___y_6164_, lean_object* v___y_6165_, lean_object* v___y_6166_, lean_object* v___y_6167_, lean_object* v___y_6168_, lean_object* v___y_6169_){
_start:
{
lean_object* v_res_6170_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLtFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_DenoteExpr_0__Lean_Meta_Grind_Arith_Linear_denoteIneq___at___00Lean_Meta_Grind_Arith_Linear_IneqCnstr_denoteExpr___at___00Lean_Meta_Grind_Arith_Linear_resolveConflict_spec__2_spec__3_spec__5(v___y_6157_, v___y_6158_, v___y_6159_, v___y_6160_, v___y_6161_, v___y_6162_, v___y_6163_, v___y_6164_, v___y_6165_, v___y_6166_, v___y_6167_, v___y_6168_);
v_res_6170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6170_, 0, _res.v0);
}
lean_dec(v___y_6168_);
lean_dec_ref(v___y_6167_);
lean_dec(v___y_6166_);
lean_dec_ref(v___y_6165_);
lean_dec(v___y_6164_);
lean_dec_ref(v___y_6163_);
lean_dec(v___y_6162_);
lean_dec_ref(v___y_6161_);
lean_dec(v___y_6160_);
lean_dec(v___y_6159_);
lean_dec(v___y_6158_);
lean_dec(v___y_6157_);
return v_res_6170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___lam__0(lean_object* v_a_6171_, lean_object* v___y_6172_, lean_object* v_s_6173_){
_start:
{
lean_object* v_structs_6174_; lean_object* v_typeIdOf_6175_; lean_object* v_exprToStructId_6176_; lean_object* v_exprToStructIdEntries_6177_; lean_object* v_forbiddenNatModules_6178_; lean_object* v_natStructs_6179_; lean_object* v_natTypeIdOf_6180_; lean_object* v_exprToNatStructId_6181_; lean_object* v___x_6182_; uint8_t v___x_6183_; 
v_structs_6174_ = lean_ctor_get(v_s_6173_, 0);
v_typeIdOf_6175_ = lean_ctor_get(v_s_6173_, 1);
v_exprToStructId_6176_ = lean_ctor_get(v_s_6173_, 2);
v_exprToStructIdEntries_6177_ = lean_ctor_get(v_s_6173_, 3);
v_forbiddenNatModules_6178_ = lean_ctor_get(v_s_6173_, 4);
v_natStructs_6179_ = lean_ctor_get(v_s_6173_, 5);
v_natTypeIdOf_6180_ = lean_ctor_get(v_s_6173_, 6);
v_exprToNatStructId_6181_ = lean_ctor_get(v_s_6173_, 7);
v___x_6182_ = lean_array_get_size(v_structs_6174_);
v___x_6183_ = lean_nat_dec_lt(v_a_6171_, v___x_6182_);
if (v___x_6183_ == 0)
{
return v_s_6173_;
}
else
{
lean_object* v___x_6185_; uint8_t v_isShared_6186_; uint8_t v_isSharedCheck_6286_; 
lean_inc_ref(v_exprToNatStructId_6181_);
lean_inc_ref(v_natTypeIdOf_6180_);
lean_inc_ref(v_natStructs_6179_);
lean_inc_ref(v_forbiddenNatModules_6178_);
lean_inc_ref(v_exprToStructIdEntries_6177_);
lean_inc_ref(v_exprToStructId_6176_);
lean_inc_ref(v_typeIdOf_6175_);
lean_inc_ref(v_structs_6174_);
v_isSharedCheck_6286_ = !lean_is_exclusive(v_s_6173_);
if (v_isSharedCheck_6286_ == 0)
{
lean_object* v_unused_6287_; lean_object* v_unused_6288_; lean_object* v_unused_6289_; lean_object* v_unused_6290_; lean_object* v_unused_6291_; lean_object* v_unused_6292_; lean_object* v_unused_6293_; lean_object* v_unused_6294_; 
v_unused_6287_ = lean_ctor_get(v_s_6173_, 7);
lean_dec(v_unused_6287_);
v_unused_6288_ = lean_ctor_get(v_s_6173_, 6);
lean_dec(v_unused_6288_);
v_unused_6289_ = lean_ctor_get(v_s_6173_, 5);
lean_dec(v_unused_6289_);
v_unused_6290_ = lean_ctor_get(v_s_6173_, 4);
lean_dec(v_unused_6290_);
v_unused_6291_ = lean_ctor_get(v_s_6173_, 3);
lean_dec(v_unused_6291_);
v_unused_6292_ = lean_ctor_get(v_s_6173_, 2);
lean_dec(v_unused_6292_);
v_unused_6293_ = lean_ctor_get(v_s_6173_, 1);
lean_dec(v_unused_6293_);
v_unused_6294_ = lean_ctor_get(v_s_6173_, 0);
lean_dec(v_unused_6294_);
v___x_6185_ = v_s_6173_;
v_isShared_6186_ = v_isSharedCheck_6286_;
goto v_resetjp_6184_;
}
else
{
lean_dec(v_s_6173_);
v___x_6185_ = lean_box(0);
v_isShared_6186_ = v_isSharedCheck_6286_;
goto v_resetjp_6184_;
}
v_resetjp_6184_:
{
lean_object* v_saved_6187_; lean_object* v_id_6188_; lean_object* v_ringId_x3f_6189_; lean_object* v_type_6190_; lean_object* v_u_6191_; lean_object* v_intModuleInst_6192_; lean_object* v_leInst_x3f_6193_; lean_object* v_ltInst_x3f_6194_; lean_object* v_lawfulOrderLTInst_x3f_6195_; lean_object* v_isPreorderInst_x3f_6196_; lean_object* v_orderedAddInst_x3f_6197_; lean_object* v_isLinearInst_x3f_6198_; lean_object* v_noNatDivInst_x3f_6199_; lean_object* v_ringInst_x3f_6200_; lean_object* v_commRingInst_x3f_6201_; lean_object* v_orderedRingInst_x3f_6202_; lean_object* v_fieldInst_x3f_6203_; lean_object* v_charInst_x3f_6204_; lean_object* v_zero_6205_; lean_object* v_ofNatZero_6206_; lean_object* v_one_x3f_6207_; lean_object* v_leFn_x3f_6208_; lean_object* v_ltFn_x3f_6209_; lean_object* v_addFn_6210_; lean_object* v_zsmulFn_6211_; lean_object* v_nsmulFn_6212_; lean_object* v_zsmulFn_x3f_6213_; lean_object* v_nsmulFn_x3f_6214_; lean_object* v_homomulFn_x3f_6215_; lean_object* v_subFn_6216_; lean_object* v_negFn_6217_; lean_object* v_vars_6218_; lean_object* v_varMap_6219_; lean_object* v_lowers_6220_; lean_object* v_uppers_6221_; lean_object* v_diseqs_6222_; uint8_t v_caseSplits_6223_; lean_object* v_conflict_x3f_6224_; lean_object* v_diseqSplits_6225_; lean_object* v_elimEqs_6226_; lean_object* v_elimStack_6227_; lean_object* v_occurs_6228_; lean_object* v_ignored_6229_; lean_object* v_v_6230_; lean_object* v_assignment_6231_; lean_object* v___x_6233_; uint8_t v_isShared_6234_; uint8_t v_isSharedCheck_6244_; 
v_saved_6187_ = lean_ctor_get(v___y_6172_, 2);
v_id_6188_ = lean_ctor_get(v_saved_6187_, 0);
v_ringId_x3f_6189_ = lean_ctor_get(v_saved_6187_, 1);
v_type_6190_ = lean_ctor_get(v_saved_6187_, 2);
v_u_6191_ = lean_ctor_get(v_saved_6187_, 3);
v_intModuleInst_6192_ = lean_ctor_get(v_saved_6187_, 4);
v_leInst_x3f_6193_ = lean_ctor_get(v_saved_6187_, 5);
v_ltInst_x3f_6194_ = lean_ctor_get(v_saved_6187_, 6);
v_lawfulOrderLTInst_x3f_6195_ = lean_ctor_get(v_saved_6187_, 7);
v_isPreorderInst_x3f_6196_ = lean_ctor_get(v_saved_6187_, 8);
v_orderedAddInst_x3f_6197_ = lean_ctor_get(v_saved_6187_, 9);
v_isLinearInst_x3f_6198_ = lean_ctor_get(v_saved_6187_, 10);
v_noNatDivInst_x3f_6199_ = lean_ctor_get(v_saved_6187_, 11);
v_ringInst_x3f_6200_ = lean_ctor_get(v_saved_6187_, 12);
v_commRingInst_x3f_6201_ = lean_ctor_get(v_saved_6187_, 13);
v_orderedRingInst_x3f_6202_ = lean_ctor_get(v_saved_6187_, 14);
v_fieldInst_x3f_6203_ = lean_ctor_get(v_saved_6187_, 15);
v_charInst_x3f_6204_ = lean_ctor_get(v_saved_6187_, 16);
v_zero_6205_ = lean_ctor_get(v_saved_6187_, 17);
v_ofNatZero_6206_ = lean_ctor_get(v_saved_6187_, 18);
v_one_x3f_6207_ = lean_ctor_get(v_saved_6187_, 19);
v_leFn_x3f_6208_ = lean_ctor_get(v_saved_6187_, 20);
v_ltFn_x3f_6209_ = lean_ctor_get(v_saved_6187_, 21);
v_addFn_6210_ = lean_ctor_get(v_saved_6187_, 22);
v_zsmulFn_6211_ = lean_ctor_get(v_saved_6187_, 23);
v_nsmulFn_6212_ = lean_ctor_get(v_saved_6187_, 24);
v_zsmulFn_x3f_6213_ = lean_ctor_get(v_saved_6187_, 25);
v_nsmulFn_x3f_6214_ = lean_ctor_get(v_saved_6187_, 26);
v_homomulFn_x3f_6215_ = lean_ctor_get(v_saved_6187_, 27);
v_subFn_6216_ = lean_ctor_get(v_saved_6187_, 28);
v_negFn_6217_ = lean_ctor_get(v_saved_6187_, 29);
v_vars_6218_ = lean_ctor_get(v_saved_6187_, 30);
v_varMap_6219_ = lean_ctor_get(v_saved_6187_, 31);
v_lowers_6220_ = lean_ctor_get(v_saved_6187_, 32);
v_uppers_6221_ = lean_ctor_get(v_saved_6187_, 33);
v_diseqs_6222_ = lean_ctor_get(v_saved_6187_, 34);
v_caseSplits_6223_ = lean_ctor_get_uint8(v_saved_6187_, sizeof(void*)*42);
v_conflict_x3f_6224_ = lean_ctor_get(v_saved_6187_, 36);
v_diseqSplits_6225_ = lean_ctor_get(v_saved_6187_, 37);
v_elimEqs_6226_ = lean_ctor_get(v_saved_6187_, 38);
v_elimStack_6227_ = lean_ctor_get(v_saved_6187_, 39);
v_occurs_6228_ = lean_ctor_get(v_saved_6187_, 40);
v_ignored_6229_ = lean_ctor_get(v_saved_6187_, 41);
v_v_6230_ = lean_array_fget(v_structs_6174_, v_a_6171_);
v_assignment_6231_ = lean_ctor_get(v_v_6230_, 35);
v_isSharedCheck_6244_ = !lean_is_exclusive(v_v_6230_);
if (v_isSharedCheck_6244_ == 0)
{
lean_object* v_unused_6245_; lean_object* v_unused_6246_; lean_object* v_unused_6247_; lean_object* v_unused_6248_; lean_object* v_unused_6249_; lean_object* v_unused_6250_; lean_object* v_unused_6251_; lean_object* v_unused_6252_; lean_object* v_unused_6253_; lean_object* v_unused_6254_; lean_object* v_unused_6255_; lean_object* v_unused_6256_; lean_object* v_unused_6257_; lean_object* v_unused_6258_; lean_object* v_unused_6259_; lean_object* v_unused_6260_; lean_object* v_unused_6261_; lean_object* v_unused_6262_; lean_object* v_unused_6263_; lean_object* v_unused_6264_; lean_object* v_unused_6265_; lean_object* v_unused_6266_; lean_object* v_unused_6267_; lean_object* v_unused_6268_; lean_object* v_unused_6269_; lean_object* v_unused_6270_; lean_object* v_unused_6271_; lean_object* v_unused_6272_; lean_object* v_unused_6273_; lean_object* v_unused_6274_; lean_object* v_unused_6275_; lean_object* v_unused_6276_; lean_object* v_unused_6277_; lean_object* v_unused_6278_; lean_object* v_unused_6279_; lean_object* v_unused_6280_; lean_object* v_unused_6281_; lean_object* v_unused_6282_; lean_object* v_unused_6283_; lean_object* v_unused_6284_; lean_object* v_unused_6285_; 
v_unused_6245_ = lean_ctor_get(v_v_6230_, 41);
lean_dec(v_unused_6245_);
v_unused_6246_ = lean_ctor_get(v_v_6230_, 40);
lean_dec(v_unused_6246_);
v_unused_6247_ = lean_ctor_get(v_v_6230_, 39);
lean_dec(v_unused_6247_);
v_unused_6248_ = lean_ctor_get(v_v_6230_, 38);
lean_dec(v_unused_6248_);
v_unused_6249_ = lean_ctor_get(v_v_6230_, 37);
lean_dec(v_unused_6249_);
v_unused_6250_ = lean_ctor_get(v_v_6230_, 36);
lean_dec(v_unused_6250_);
v_unused_6251_ = lean_ctor_get(v_v_6230_, 34);
lean_dec(v_unused_6251_);
v_unused_6252_ = lean_ctor_get(v_v_6230_, 33);
lean_dec(v_unused_6252_);
v_unused_6253_ = lean_ctor_get(v_v_6230_, 32);
lean_dec(v_unused_6253_);
v_unused_6254_ = lean_ctor_get(v_v_6230_, 31);
lean_dec(v_unused_6254_);
v_unused_6255_ = lean_ctor_get(v_v_6230_, 30);
lean_dec(v_unused_6255_);
v_unused_6256_ = lean_ctor_get(v_v_6230_, 29);
lean_dec(v_unused_6256_);
v_unused_6257_ = lean_ctor_get(v_v_6230_, 28);
lean_dec(v_unused_6257_);
v_unused_6258_ = lean_ctor_get(v_v_6230_, 27);
lean_dec(v_unused_6258_);
v_unused_6259_ = lean_ctor_get(v_v_6230_, 26);
lean_dec(v_unused_6259_);
v_unused_6260_ = lean_ctor_get(v_v_6230_, 25);
lean_dec(v_unused_6260_);
v_unused_6261_ = lean_ctor_get(v_v_6230_, 24);
lean_dec(v_unused_6261_);
v_unused_6262_ = lean_ctor_get(v_v_6230_, 23);
lean_dec(v_unused_6262_);
v_unused_6263_ = lean_ctor_get(v_v_6230_, 22);
lean_dec(v_unused_6263_);
v_unused_6264_ = lean_ctor_get(v_v_6230_, 21);
lean_dec(v_unused_6264_);
v_unused_6265_ = lean_ctor_get(v_v_6230_, 20);
lean_dec(v_unused_6265_);
v_unused_6266_ = lean_ctor_get(v_v_6230_, 19);
lean_dec(v_unused_6266_);
v_unused_6267_ = lean_ctor_get(v_v_6230_, 18);
lean_dec(v_unused_6267_);
v_unused_6268_ = lean_ctor_get(v_v_6230_, 17);
lean_dec(v_unused_6268_);
v_unused_6269_ = lean_ctor_get(v_v_6230_, 16);
lean_dec(v_unused_6269_);
v_unused_6270_ = lean_ctor_get(v_v_6230_, 15);
lean_dec(v_unused_6270_);
v_unused_6271_ = lean_ctor_get(v_v_6230_, 14);
lean_dec(v_unused_6271_);
v_unused_6272_ = lean_ctor_get(v_v_6230_, 13);
lean_dec(v_unused_6272_);
v_unused_6273_ = lean_ctor_get(v_v_6230_, 12);
lean_dec(v_unused_6273_);
v_unused_6274_ = lean_ctor_get(v_v_6230_, 11);
lean_dec(v_unused_6274_);
v_unused_6275_ = lean_ctor_get(v_v_6230_, 10);
lean_dec(v_unused_6275_);
v_unused_6276_ = lean_ctor_get(v_v_6230_, 9);
lean_dec(v_unused_6276_);
v_unused_6277_ = lean_ctor_get(v_v_6230_, 8);
lean_dec(v_unused_6277_);
v_unused_6278_ = lean_ctor_get(v_v_6230_, 7);
lean_dec(v_unused_6278_);
v_unused_6279_ = lean_ctor_get(v_v_6230_, 6);
lean_dec(v_unused_6279_);
v_unused_6280_ = lean_ctor_get(v_v_6230_, 5);
lean_dec(v_unused_6280_);
v_unused_6281_ = lean_ctor_get(v_v_6230_, 4);
lean_dec(v_unused_6281_);
v_unused_6282_ = lean_ctor_get(v_v_6230_, 3);
lean_dec(v_unused_6282_);
v_unused_6283_ = lean_ctor_get(v_v_6230_, 2);
lean_dec(v_unused_6283_);
v_unused_6284_ = lean_ctor_get(v_v_6230_, 1);
lean_dec(v_unused_6284_);
v_unused_6285_ = lean_ctor_get(v_v_6230_, 0);
lean_dec(v_unused_6285_);
v___x_6233_ = v_v_6230_;
v_isShared_6234_ = v_isSharedCheck_6244_;
goto v_resetjp_6232_;
}
else
{
lean_inc(v_assignment_6231_);
lean_dec(v_v_6230_);
v___x_6233_ = lean_box(0);
v_isShared_6234_ = v_isSharedCheck_6244_;
goto v_resetjp_6232_;
}
v_resetjp_6232_:
{
lean_object* v___x_6235_; lean_object* v_xs_x27_6236_; lean_object* v___x_6238_; 
v___x_6235_ = lean_box(0);
v_xs_x27_6236_ = lean_array_fset(v_structs_6174_, v_a_6171_, v___x_6235_);
lean_inc_ref(v_ignored_6229_);
lean_inc_ref(v_occurs_6228_);
lean_inc(v_elimStack_6227_);
lean_inc_ref(v_elimEqs_6226_);
lean_inc_ref(v_diseqSplits_6225_);
lean_inc(v_conflict_x3f_6224_);
lean_inc_ref(v_diseqs_6222_);
lean_inc_ref(v_uppers_6221_);
lean_inc_ref(v_lowers_6220_);
lean_inc_ref(v_varMap_6219_);
lean_inc_ref(v_vars_6218_);
lean_inc_ref(v_negFn_6217_);
lean_inc_ref(v_subFn_6216_);
lean_inc(v_homomulFn_x3f_6215_);
lean_inc(v_nsmulFn_x3f_6214_);
lean_inc(v_zsmulFn_x3f_6213_);
lean_inc_ref(v_nsmulFn_6212_);
lean_inc_ref(v_zsmulFn_6211_);
lean_inc_ref(v_addFn_6210_);
lean_inc(v_ltFn_x3f_6209_);
lean_inc(v_leFn_x3f_6208_);
lean_inc(v_one_x3f_6207_);
lean_inc_ref(v_ofNatZero_6206_);
lean_inc_ref(v_zero_6205_);
lean_inc(v_charInst_x3f_6204_);
lean_inc(v_fieldInst_x3f_6203_);
lean_inc(v_orderedRingInst_x3f_6202_);
lean_inc(v_commRingInst_x3f_6201_);
lean_inc(v_ringInst_x3f_6200_);
lean_inc(v_noNatDivInst_x3f_6199_);
lean_inc(v_isLinearInst_x3f_6198_);
lean_inc(v_orderedAddInst_x3f_6197_);
lean_inc(v_isPreorderInst_x3f_6196_);
lean_inc(v_lawfulOrderLTInst_x3f_6195_);
lean_inc(v_ltInst_x3f_6194_);
lean_inc(v_leInst_x3f_6193_);
lean_inc_ref(v_intModuleInst_6192_);
lean_inc(v_u_6191_);
lean_inc_ref(v_type_6190_);
lean_inc(v_ringId_x3f_6189_);
lean_inc(v_id_6188_);
if (v_isShared_6234_ == 0)
{
lean_ctor_set(v___x_6233_, 41, v_ignored_6229_);
lean_ctor_set(v___x_6233_, 40, v_occurs_6228_);
lean_ctor_set(v___x_6233_, 39, v_elimStack_6227_);
lean_ctor_set(v___x_6233_, 38, v_elimEqs_6226_);
lean_ctor_set(v___x_6233_, 37, v_diseqSplits_6225_);
lean_ctor_set(v___x_6233_, 36, v_conflict_x3f_6224_);
lean_ctor_set(v___x_6233_, 34, v_diseqs_6222_);
lean_ctor_set(v___x_6233_, 33, v_uppers_6221_);
lean_ctor_set(v___x_6233_, 32, v_lowers_6220_);
lean_ctor_set(v___x_6233_, 31, v_varMap_6219_);
lean_ctor_set(v___x_6233_, 30, v_vars_6218_);
lean_ctor_set(v___x_6233_, 29, v_negFn_6217_);
lean_ctor_set(v___x_6233_, 28, v_subFn_6216_);
lean_ctor_set(v___x_6233_, 27, v_homomulFn_x3f_6215_);
lean_ctor_set(v___x_6233_, 26, v_nsmulFn_x3f_6214_);
lean_ctor_set(v___x_6233_, 25, v_zsmulFn_x3f_6213_);
lean_ctor_set(v___x_6233_, 24, v_nsmulFn_6212_);
lean_ctor_set(v___x_6233_, 23, v_zsmulFn_6211_);
lean_ctor_set(v___x_6233_, 22, v_addFn_6210_);
lean_ctor_set(v___x_6233_, 21, v_ltFn_x3f_6209_);
lean_ctor_set(v___x_6233_, 20, v_leFn_x3f_6208_);
lean_ctor_set(v___x_6233_, 19, v_one_x3f_6207_);
lean_ctor_set(v___x_6233_, 18, v_ofNatZero_6206_);
lean_ctor_set(v___x_6233_, 17, v_zero_6205_);
lean_ctor_set(v___x_6233_, 16, v_charInst_x3f_6204_);
lean_ctor_set(v___x_6233_, 15, v_fieldInst_x3f_6203_);
lean_ctor_set(v___x_6233_, 14, v_orderedRingInst_x3f_6202_);
lean_ctor_set(v___x_6233_, 13, v_commRingInst_x3f_6201_);
lean_ctor_set(v___x_6233_, 12, v_ringInst_x3f_6200_);
lean_ctor_set(v___x_6233_, 11, v_noNatDivInst_x3f_6199_);
lean_ctor_set(v___x_6233_, 10, v_isLinearInst_x3f_6198_);
lean_ctor_set(v___x_6233_, 9, v_orderedAddInst_x3f_6197_);
lean_ctor_set(v___x_6233_, 8, v_isPreorderInst_x3f_6196_);
lean_ctor_set(v___x_6233_, 7, v_lawfulOrderLTInst_x3f_6195_);
lean_ctor_set(v___x_6233_, 6, v_ltInst_x3f_6194_);
lean_ctor_set(v___x_6233_, 5, v_leInst_x3f_6193_);
lean_ctor_set(v___x_6233_, 4, v_intModuleInst_6192_);
lean_ctor_set(v___x_6233_, 3, v_u_6191_);
lean_ctor_set(v___x_6233_, 2, v_type_6190_);
lean_ctor_set(v___x_6233_, 1, v_ringId_x3f_6189_);
lean_ctor_set(v___x_6233_, 0, v_id_6188_);
v___x_6238_ = v___x_6233_;
goto v_reusejp_6237_;
}
else
{
lean_object* v_reuseFailAlloc_6243_; 
v_reuseFailAlloc_6243_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_6243_, 0, v_id_6188_);
lean_ctor_set(v_reuseFailAlloc_6243_, 1, v_ringId_x3f_6189_);
lean_ctor_set(v_reuseFailAlloc_6243_, 2, v_type_6190_);
lean_ctor_set(v_reuseFailAlloc_6243_, 3, v_u_6191_);
lean_ctor_set(v_reuseFailAlloc_6243_, 4, v_intModuleInst_6192_);
lean_ctor_set(v_reuseFailAlloc_6243_, 5, v_leInst_x3f_6193_);
lean_ctor_set(v_reuseFailAlloc_6243_, 6, v_ltInst_x3f_6194_);
lean_ctor_set(v_reuseFailAlloc_6243_, 7, v_lawfulOrderLTInst_x3f_6195_);
lean_ctor_set(v_reuseFailAlloc_6243_, 8, v_isPreorderInst_x3f_6196_);
lean_ctor_set(v_reuseFailAlloc_6243_, 9, v_orderedAddInst_x3f_6197_);
lean_ctor_set(v_reuseFailAlloc_6243_, 10, v_isLinearInst_x3f_6198_);
lean_ctor_set(v_reuseFailAlloc_6243_, 11, v_noNatDivInst_x3f_6199_);
lean_ctor_set(v_reuseFailAlloc_6243_, 12, v_ringInst_x3f_6200_);
lean_ctor_set(v_reuseFailAlloc_6243_, 13, v_commRingInst_x3f_6201_);
lean_ctor_set(v_reuseFailAlloc_6243_, 14, v_orderedRingInst_x3f_6202_);
lean_ctor_set(v_reuseFailAlloc_6243_, 15, v_fieldInst_x3f_6203_);
lean_ctor_set(v_reuseFailAlloc_6243_, 16, v_charInst_x3f_6204_);
lean_ctor_set(v_reuseFailAlloc_6243_, 17, v_zero_6205_);
lean_ctor_set(v_reuseFailAlloc_6243_, 18, v_ofNatZero_6206_);
lean_ctor_set(v_reuseFailAlloc_6243_, 19, v_one_x3f_6207_);
lean_ctor_set(v_reuseFailAlloc_6243_, 20, v_leFn_x3f_6208_);
lean_ctor_set(v_reuseFailAlloc_6243_, 21, v_ltFn_x3f_6209_);
lean_ctor_set(v_reuseFailAlloc_6243_, 22, v_addFn_6210_);
lean_ctor_set(v_reuseFailAlloc_6243_, 23, v_zsmulFn_6211_);
lean_ctor_set(v_reuseFailAlloc_6243_, 24, v_nsmulFn_6212_);
lean_ctor_set(v_reuseFailAlloc_6243_, 25, v_zsmulFn_x3f_6213_);
lean_ctor_set(v_reuseFailAlloc_6243_, 26, v_nsmulFn_x3f_6214_);
lean_ctor_set(v_reuseFailAlloc_6243_, 27, v_homomulFn_x3f_6215_);
lean_ctor_set(v_reuseFailAlloc_6243_, 28, v_subFn_6216_);
lean_ctor_set(v_reuseFailAlloc_6243_, 29, v_negFn_6217_);
lean_ctor_set(v_reuseFailAlloc_6243_, 30, v_vars_6218_);
lean_ctor_set(v_reuseFailAlloc_6243_, 31, v_varMap_6219_);
lean_ctor_set(v_reuseFailAlloc_6243_, 32, v_lowers_6220_);
lean_ctor_set(v_reuseFailAlloc_6243_, 33, v_uppers_6221_);
lean_ctor_set(v_reuseFailAlloc_6243_, 34, v_diseqs_6222_);
lean_ctor_set(v_reuseFailAlloc_6243_, 35, v_assignment_6231_);
lean_ctor_set(v_reuseFailAlloc_6243_, 36, v_conflict_x3f_6224_);
lean_ctor_set(v_reuseFailAlloc_6243_, 37, v_diseqSplits_6225_);
lean_ctor_set(v_reuseFailAlloc_6243_, 38, v_elimEqs_6226_);
lean_ctor_set(v_reuseFailAlloc_6243_, 39, v_elimStack_6227_);
lean_ctor_set(v_reuseFailAlloc_6243_, 40, v_occurs_6228_);
lean_ctor_set(v_reuseFailAlloc_6243_, 41, v_ignored_6229_);
v___x_6238_ = v_reuseFailAlloc_6243_;
goto v_reusejp_6237_;
}
v_reusejp_6237_:
{
lean_object* v___x_6239_; lean_object* v___x_6241_; 
lean_ctor_set_uint8(v___x_6238_, sizeof(void*)*42, v_caseSplits_6223_);
v___x_6239_ = lean_array_fset(v_xs_x27_6236_, v_a_6171_, v___x_6238_);
if (v_isShared_6186_ == 0)
{
lean_ctor_set(v___x_6185_, 0, v___x_6239_);
v___x_6241_ = v___x_6185_;
goto v_reusejp_6240_;
}
else
{
lean_object* v_reuseFailAlloc_6242_; 
v_reuseFailAlloc_6242_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_6242_, 0, v___x_6239_);
lean_ctor_set(v_reuseFailAlloc_6242_, 1, v_typeIdOf_6175_);
lean_ctor_set(v_reuseFailAlloc_6242_, 2, v_exprToStructId_6176_);
lean_ctor_set(v_reuseFailAlloc_6242_, 3, v_exprToStructIdEntries_6177_);
lean_ctor_set(v_reuseFailAlloc_6242_, 4, v_forbiddenNatModules_6178_);
lean_ctor_set(v_reuseFailAlloc_6242_, 5, v_natStructs_6179_);
lean_ctor_set(v_reuseFailAlloc_6242_, 6, v_natTypeIdOf_6180_);
lean_ctor_set(v_reuseFailAlloc_6242_, 7, v_exprToNatStructId_6181_);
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
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___lam__0___boxed(lean_object* v_a_6295_, lean_object* v___y_6296_, lean_object* v_s_6297_){
_start:
{
lean_object* v_res_6298_; 
v_res_6298_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___lam__0(v_a_6295_, v___y_6296_, v_s_6297_);
lean_dec_ref(v___y_6296_);
lean_dec(v_a_6295_);
return v_res_6298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg(lean_object* v_a_6299_, lean_object* v_a_6300_, lean_object* v_a_6301_){
_start:
{
lean_object* v___x_6303_; lean_object* v___x_6304_; lean_object* v_cases_6305_; uint8_t v___x_6306_; 
v___x_6303_ = l_Lean_Meta_Grind_Arith_Linear_instInhabitedCase_default;
v___x_6304_ = lean_st_ref_get(v_a_6299_);
v_cases_6305_ = lean_ctor_get(v___x_6304_, 0);
lean_inc_ref(v_cases_6305_);
lean_dec(v___x_6304_);
v___x_6306_ = l_Lean_PersistentArray_isEmpty___redArg(v_cases_6305_);
lean_dec_ref(v_cases_6305_);
if (v___x_6306_ == 0)
{
lean_object* v___x_6307_; lean_object* v___y_6309_; lean_object* v_cases_6314_; lean_object* v_size_6315_; lean_object* v___x_6316_; uint8_t v___x_6317_; 
v___x_6307_ = lean_st_ref_get(v_a_6299_);
v_cases_6314_ = lean_ctor_get(v___x_6307_, 0);
lean_inc_ref(v_cases_6314_);
lean_dec(v___x_6307_);
v_size_6315_ = lean_ctor_get(v_cases_6314_, 2);
v___x_6316_ = lean_unsigned_to_nat(0u);
v___x_6317_ = lean_nat_dec_lt(v___x_6316_, v_size_6315_);
if (v___x_6317_ == 0)
{
lean_object* v___x_6318_; 
lean_dec_ref(v_cases_6314_);
v___x_6318_ = l_outOfBounds___redArg(v___x_6303_);
v___y_6309_ = v___x_6318_;
goto v___jp_6308_;
}
else
{
lean_object* v___x_6319_; 
v___x_6319_ = l_Lean_PersistentArray_get_x21___redArg(v___x_6303_, v_cases_6314_, v___x_6316_);
lean_dec_ref(v_cases_6314_);
v___y_6309_ = v___x_6319_;
goto v___jp_6308_;
}
v___jp_6308_:
{
lean_object* v___f_6310_; lean_object* v___x_6311_; 
lean_inc(v_a_6300_);
v___f_6310_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_6310_, 0, v_a_6300_);
lean_closure_set(v___f_6310_, 1, v___y_6309_);
v___x_6311_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_6311_, v___f_6310_, v_a_6301_);
}
}
else
{
lean_object* v___x_6320_; uint8_t v_tag_6321_; 
v___x_6320_ = lean_box(0);
v_tag_6321_ = 0;
struct lean_results_1 _res = {v___x_6320_, v_tag_6321_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg___boxed(lean_object* v_a_6322_, lean_object* v_a_6323_, lean_object* v_a_6324_, lean_object* v_a_6325_){
_start:
{
lean_object* v_res_6326_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg(v_a_6322_, v_a_6323_, v_a_6324_);
v_res_6326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6326_, 0, _res.v0);
}
lean_dec(v_a_6324_);
lean_dec(v_a_6323_);
lean_dec(v_a_6322_);
return v_res_6326_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack(lean_object* v_a_6327_, lean_object* v_a_6328_, lean_object* v_a_6329_, lean_object* v_a_6330_, lean_object* v_a_6331_, lean_object* v_a_6332_, lean_object* v_a_6333_, lean_object* v_a_6334_, lean_object* v_a_6335_, lean_object* v_a_6336_, lean_object* v_a_6337_, lean_object* v_a_6338_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg(v_a_6327_, v_a_6328_, v_a_6329_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___boxed(lean_object* v_a_6342_, lean_object* v_a_6343_, lean_object* v_a_6344_, lean_object* v_a_6345_, lean_object* v_a_6346_, lean_object* v_a_6347_, lean_object* v_a_6348_, lean_object* v_a_6349_, lean_object* v_a_6350_, lean_object* v_a_6351_, lean_object* v_a_6352_, lean_object* v_a_6353_, lean_object* v_a_6354_){
_start:
{
lean_object* v_res_6355_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack(v_a_6342_, v_a_6343_, v_a_6344_, v_a_6345_, v_a_6346_, v_a_6347_, v_a_6348_, v_a_6349_, v_a_6350_, v_a_6351_, v_a_6352_, v_a_6353_);
v_res_6355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6355_, 0, _res.v0);
}
lean_dec(v_a_6353_);
lean_dec_ref(v_a_6352_);
lean_dec(v_a_6351_);
lean_dec_ref(v_a_6350_);
lean_dec(v_a_6349_);
lean_dec_ref(v_a_6348_);
lean_dec(v_a_6347_);
lean_dec_ref(v_a_6346_);
lean_dec(v_a_6345_);
lean_dec(v_a_6344_);
lean_dec(v_a_6343_);
lean_dec(v_a_6342_);
return v_res_6355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__0(lean_object* v___y_6356_, lean_object* v_head_6357_, lean_object* v_s_6358_){
_start:
{
lean_object* v_structs_6359_; lean_object* v_typeIdOf_6360_; lean_object* v_exprToStructId_6361_; lean_object* v_exprToStructIdEntries_6362_; lean_object* v_forbiddenNatModules_6363_; lean_object* v_natStructs_6364_; lean_object* v_natTypeIdOf_6365_; lean_object* v_exprToNatStructId_6366_; lean_object* v___x_6367_; uint8_t v___x_6368_; 
v_structs_6359_ = lean_ctor_get(v_s_6358_, 0);
v_typeIdOf_6360_ = lean_ctor_get(v_s_6358_, 1);
v_exprToStructId_6361_ = lean_ctor_get(v_s_6358_, 2);
v_exprToStructIdEntries_6362_ = lean_ctor_get(v_s_6358_, 3);
v_forbiddenNatModules_6363_ = lean_ctor_get(v_s_6358_, 4);
v_natStructs_6364_ = lean_ctor_get(v_s_6358_, 5);
v_natTypeIdOf_6365_ = lean_ctor_get(v_s_6358_, 6);
v_exprToNatStructId_6366_ = lean_ctor_get(v_s_6358_, 7);
v___x_6367_ = lean_array_get_size(v_structs_6359_);
v___x_6368_ = lean_nat_dec_lt(v___y_6356_, v___x_6367_);
if (v___x_6368_ == 0)
{
return v_s_6358_;
}
else
{
lean_object* v___x_6370_; uint8_t v_isShared_6371_; uint8_t v_isSharedCheck_6431_; 
lean_inc_ref(v_exprToNatStructId_6366_);
lean_inc_ref(v_natTypeIdOf_6365_);
lean_inc_ref(v_natStructs_6364_);
lean_inc_ref(v_forbiddenNatModules_6363_);
lean_inc_ref(v_exprToStructIdEntries_6362_);
lean_inc_ref(v_exprToStructId_6361_);
lean_inc_ref(v_typeIdOf_6360_);
lean_inc_ref(v_structs_6359_);
v_isSharedCheck_6431_ = !lean_is_exclusive(v_s_6358_);
if (v_isSharedCheck_6431_ == 0)
{
lean_object* v_unused_6432_; lean_object* v_unused_6433_; lean_object* v_unused_6434_; lean_object* v_unused_6435_; lean_object* v_unused_6436_; lean_object* v_unused_6437_; lean_object* v_unused_6438_; lean_object* v_unused_6439_; 
v_unused_6432_ = lean_ctor_get(v_s_6358_, 7);
lean_dec(v_unused_6432_);
v_unused_6433_ = lean_ctor_get(v_s_6358_, 6);
lean_dec(v_unused_6433_);
v_unused_6434_ = lean_ctor_get(v_s_6358_, 5);
lean_dec(v_unused_6434_);
v_unused_6435_ = lean_ctor_get(v_s_6358_, 4);
lean_dec(v_unused_6435_);
v_unused_6436_ = lean_ctor_get(v_s_6358_, 3);
lean_dec(v_unused_6436_);
v_unused_6437_ = lean_ctor_get(v_s_6358_, 2);
lean_dec(v_unused_6437_);
v_unused_6438_ = lean_ctor_get(v_s_6358_, 1);
lean_dec(v_unused_6438_);
v_unused_6439_ = lean_ctor_get(v_s_6358_, 0);
lean_dec(v_unused_6439_);
v___x_6370_ = v_s_6358_;
v_isShared_6371_ = v_isSharedCheck_6431_;
goto v_resetjp_6369_;
}
else
{
lean_dec(v_s_6358_);
v___x_6370_ = lean_box(0);
v_isShared_6371_ = v_isSharedCheck_6431_;
goto v_resetjp_6369_;
}
v_resetjp_6369_:
{
lean_object* v_v_6372_; lean_object* v_id_6373_; lean_object* v_ringId_x3f_6374_; lean_object* v_type_6375_; lean_object* v_u_6376_; lean_object* v_intModuleInst_6377_; lean_object* v_leInst_x3f_6378_; lean_object* v_ltInst_x3f_6379_; lean_object* v_lawfulOrderLTInst_x3f_6380_; lean_object* v_isPreorderInst_x3f_6381_; lean_object* v_orderedAddInst_x3f_6382_; lean_object* v_isLinearInst_x3f_6383_; lean_object* v_noNatDivInst_x3f_6384_; lean_object* v_ringInst_x3f_6385_; lean_object* v_commRingInst_x3f_6386_; lean_object* v_orderedRingInst_x3f_6387_; lean_object* v_fieldInst_x3f_6388_; lean_object* v_charInst_x3f_6389_; lean_object* v_zero_6390_; lean_object* v_ofNatZero_6391_; lean_object* v_one_x3f_6392_; lean_object* v_leFn_x3f_6393_; lean_object* v_ltFn_x3f_6394_; lean_object* v_addFn_6395_; lean_object* v_zsmulFn_6396_; lean_object* v_nsmulFn_6397_; lean_object* v_zsmulFn_x3f_6398_; lean_object* v_nsmulFn_x3f_6399_; lean_object* v_homomulFn_x3f_6400_; lean_object* v_subFn_6401_; lean_object* v_negFn_6402_; lean_object* v_vars_6403_; lean_object* v_varMap_6404_; lean_object* v_lowers_6405_; lean_object* v_uppers_6406_; lean_object* v_diseqs_6407_; lean_object* v_assignment_6408_; uint8_t v_caseSplits_6409_; lean_object* v_conflict_x3f_6410_; lean_object* v_diseqSplits_6411_; lean_object* v_elimEqs_6412_; lean_object* v_elimStack_6413_; lean_object* v_occurs_6414_; lean_object* v_ignored_6415_; lean_object* v___x_6417_; uint8_t v_isShared_6418_; uint8_t v_isSharedCheck_6430_; 
v_v_6372_ = lean_array_fget(v_structs_6359_, v___y_6356_);
v_id_6373_ = lean_ctor_get(v_v_6372_, 0);
v_ringId_x3f_6374_ = lean_ctor_get(v_v_6372_, 1);
v_type_6375_ = lean_ctor_get(v_v_6372_, 2);
v_u_6376_ = lean_ctor_get(v_v_6372_, 3);
v_intModuleInst_6377_ = lean_ctor_get(v_v_6372_, 4);
v_leInst_x3f_6378_ = lean_ctor_get(v_v_6372_, 5);
v_ltInst_x3f_6379_ = lean_ctor_get(v_v_6372_, 6);
v_lawfulOrderLTInst_x3f_6380_ = lean_ctor_get(v_v_6372_, 7);
v_isPreorderInst_x3f_6381_ = lean_ctor_get(v_v_6372_, 8);
v_orderedAddInst_x3f_6382_ = lean_ctor_get(v_v_6372_, 9);
v_isLinearInst_x3f_6383_ = lean_ctor_get(v_v_6372_, 10);
v_noNatDivInst_x3f_6384_ = lean_ctor_get(v_v_6372_, 11);
v_ringInst_x3f_6385_ = lean_ctor_get(v_v_6372_, 12);
v_commRingInst_x3f_6386_ = lean_ctor_get(v_v_6372_, 13);
v_orderedRingInst_x3f_6387_ = lean_ctor_get(v_v_6372_, 14);
v_fieldInst_x3f_6388_ = lean_ctor_get(v_v_6372_, 15);
v_charInst_x3f_6389_ = lean_ctor_get(v_v_6372_, 16);
v_zero_6390_ = lean_ctor_get(v_v_6372_, 17);
v_ofNatZero_6391_ = lean_ctor_get(v_v_6372_, 18);
v_one_x3f_6392_ = lean_ctor_get(v_v_6372_, 19);
v_leFn_x3f_6393_ = lean_ctor_get(v_v_6372_, 20);
v_ltFn_x3f_6394_ = lean_ctor_get(v_v_6372_, 21);
v_addFn_6395_ = lean_ctor_get(v_v_6372_, 22);
v_zsmulFn_6396_ = lean_ctor_get(v_v_6372_, 23);
v_nsmulFn_6397_ = lean_ctor_get(v_v_6372_, 24);
v_zsmulFn_x3f_6398_ = lean_ctor_get(v_v_6372_, 25);
v_nsmulFn_x3f_6399_ = lean_ctor_get(v_v_6372_, 26);
v_homomulFn_x3f_6400_ = lean_ctor_get(v_v_6372_, 27);
v_subFn_6401_ = lean_ctor_get(v_v_6372_, 28);
v_negFn_6402_ = lean_ctor_get(v_v_6372_, 29);
v_vars_6403_ = lean_ctor_get(v_v_6372_, 30);
v_varMap_6404_ = lean_ctor_get(v_v_6372_, 31);
v_lowers_6405_ = lean_ctor_get(v_v_6372_, 32);
v_uppers_6406_ = lean_ctor_get(v_v_6372_, 33);
v_diseqs_6407_ = lean_ctor_get(v_v_6372_, 34);
v_assignment_6408_ = lean_ctor_get(v_v_6372_, 35);
v_caseSplits_6409_ = lean_ctor_get_uint8(v_v_6372_, sizeof(void*)*42);
v_conflict_x3f_6410_ = lean_ctor_get(v_v_6372_, 36);
v_diseqSplits_6411_ = lean_ctor_get(v_v_6372_, 37);
v_elimEqs_6412_ = lean_ctor_get(v_v_6372_, 38);
v_elimStack_6413_ = lean_ctor_get(v_v_6372_, 39);
v_occurs_6414_ = lean_ctor_get(v_v_6372_, 40);
v_ignored_6415_ = lean_ctor_get(v_v_6372_, 41);
v_isSharedCheck_6430_ = !lean_is_exclusive(v_v_6372_);
if (v_isSharedCheck_6430_ == 0)
{
v___x_6417_ = v_v_6372_;
v_isShared_6418_ = v_isSharedCheck_6430_;
goto v_resetjp_6416_;
}
else
{
lean_inc(v_ignored_6415_);
lean_inc(v_occurs_6414_);
lean_inc(v_elimStack_6413_);
lean_inc(v_elimEqs_6412_);
lean_inc(v_diseqSplits_6411_);
lean_inc(v_conflict_x3f_6410_);
lean_inc(v_assignment_6408_);
lean_inc(v_diseqs_6407_);
lean_inc(v_uppers_6406_);
lean_inc(v_lowers_6405_);
lean_inc(v_varMap_6404_);
lean_inc(v_vars_6403_);
lean_inc(v_negFn_6402_);
lean_inc(v_subFn_6401_);
lean_inc(v_homomulFn_x3f_6400_);
lean_inc(v_nsmulFn_x3f_6399_);
lean_inc(v_zsmulFn_x3f_6398_);
lean_inc(v_nsmulFn_6397_);
lean_inc(v_zsmulFn_6396_);
lean_inc(v_addFn_6395_);
lean_inc(v_ltFn_x3f_6394_);
lean_inc(v_leFn_x3f_6393_);
lean_inc(v_one_x3f_6392_);
lean_inc(v_ofNatZero_6391_);
lean_inc(v_zero_6390_);
lean_inc(v_charInst_x3f_6389_);
lean_inc(v_fieldInst_x3f_6388_);
lean_inc(v_orderedRingInst_x3f_6387_);
lean_inc(v_commRingInst_x3f_6386_);
lean_inc(v_ringInst_x3f_6385_);
lean_inc(v_noNatDivInst_x3f_6384_);
lean_inc(v_isLinearInst_x3f_6383_);
lean_inc(v_orderedAddInst_x3f_6382_);
lean_inc(v_isPreorderInst_x3f_6381_);
lean_inc(v_lawfulOrderLTInst_x3f_6380_);
lean_inc(v_ltInst_x3f_6379_);
lean_inc(v_leInst_x3f_6378_);
lean_inc(v_intModuleInst_6377_);
lean_inc(v_u_6376_);
lean_inc(v_type_6375_);
lean_inc(v_ringId_x3f_6374_);
lean_inc(v_id_6373_);
lean_dec(v_v_6372_);
v___x_6417_ = lean_box(0);
v_isShared_6418_ = v_isSharedCheck_6430_;
goto v_resetjp_6416_;
}
v_resetjp_6416_:
{
lean_object* v___x_6419_; lean_object* v_xs_x27_6420_; lean_object* v___x_6421_; lean_object* v___x_6422_; lean_object* v___x_6424_; 
v___x_6419_ = lean_box(0);
v_xs_x27_6420_ = lean_array_fset(v_structs_6359_, v___y_6356_, v___x_6419_);
v___x_6421_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2, &l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Linear_processVar___closed__2);
v___x_6422_ = l_Lean_PersistentArray_set___redArg(v_assignment_6408_, v_head_6357_, v___x_6421_);
if (v_isShared_6418_ == 0)
{
lean_ctor_set(v___x_6417_, 35, v___x_6422_);
v___x_6424_ = v___x_6417_;
goto v_reusejp_6423_;
}
else
{
lean_object* v_reuseFailAlloc_6429_; 
v_reuseFailAlloc_6429_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_6429_, 0, v_id_6373_);
lean_ctor_set(v_reuseFailAlloc_6429_, 1, v_ringId_x3f_6374_);
lean_ctor_set(v_reuseFailAlloc_6429_, 2, v_type_6375_);
lean_ctor_set(v_reuseFailAlloc_6429_, 3, v_u_6376_);
lean_ctor_set(v_reuseFailAlloc_6429_, 4, v_intModuleInst_6377_);
lean_ctor_set(v_reuseFailAlloc_6429_, 5, v_leInst_x3f_6378_);
lean_ctor_set(v_reuseFailAlloc_6429_, 6, v_ltInst_x3f_6379_);
lean_ctor_set(v_reuseFailAlloc_6429_, 7, v_lawfulOrderLTInst_x3f_6380_);
lean_ctor_set(v_reuseFailAlloc_6429_, 8, v_isPreorderInst_x3f_6381_);
lean_ctor_set(v_reuseFailAlloc_6429_, 9, v_orderedAddInst_x3f_6382_);
lean_ctor_set(v_reuseFailAlloc_6429_, 10, v_isLinearInst_x3f_6383_);
lean_ctor_set(v_reuseFailAlloc_6429_, 11, v_noNatDivInst_x3f_6384_);
lean_ctor_set(v_reuseFailAlloc_6429_, 12, v_ringInst_x3f_6385_);
lean_ctor_set(v_reuseFailAlloc_6429_, 13, v_commRingInst_x3f_6386_);
lean_ctor_set(v_reuseFailAlloc_6429_, 14, v_orderedRingInst_x3f_6387_);
lean_ctor_set(v_reuseFailAlloc_6429_, 15, v_fieldInst_x3f_6388_);
lean_ctor_set(v_reuseFailAlloc_6429_, 16, v_charInst_x3f_6389_);
lean_ctor_set(v_reuseFailAlloc_6429_, 17, v_zero_6390_);
lean_ctor_set(v_reuseFailAlloc_6429_, 18, v_ofNatZero_6391_);
lean_ctor_set(v_reuseFailAlloc_6429_, 19, v_one_x3f_6392_);
lean_ctor_set(v_reuseFailAlloc_6429_, 20, v_leFn_x3f_6393_);
lean_ctor_set(v_reuseFailAlloc_6429_, 21, v_ltFn_x3f_6394_);
lean_ctor_set(v_reuseFailAlloc_6429_, 22, v_addFn_6395_);
lean_ctor_set(v_reuseFailAlloc_6429_, 23, v_zsmulFn_6396_);
lean_ctor_set(v_reuseFailAlloc_6429_, 24, v_nsmulFn_6397_);
lean_ctor_set(v_reuseFailAlloc_6429_, 25, v_zsmulFn_x3f_6398_);
lean_ctor_set(v_reuseFailAlloc_6429_, 26, v_nsmulFn_x3f_6399_);
lean_ctor_set(v_reuseFailAlloc_6429_, 27, v_homomulFn_x3f_6400_);
lean_ctor_set(v_reuseFailAlloc_6429_, 28, v_subFn_6401_);
lean_ctor_set(v_reuseFailAlloc_6429_, 29, v_negFn_6402_);
lean_ctor_set(v_reuseFailAlloc_6429_, 30, v_vars_6403_);
lean_ctor_set(v_reuseFailAlloc_6429_, 31, v_varMap_6404_);
lean_ctor_set(v_reuseFailAlloc_6429_, 32, v_lowers_6405_);
lean_ctor_set(v_reuseFailAlloc_6429_, 33, v_uppers_6406_);
lean_ctor_set(v_reuseFailAlloc_6429_, 34, v_diseqs_6407_);
lean_ctor_set(v_reuseFailAlloc_6429_, 35, v___x_6422_);
lean_ctor_set(v_reuseFailAlloc_6429_, 36, v_conflict_x3f_6410_);
lean_ctor_set(v_reuseFailAlloc_6429_, 37, v_diseqSplits_6411_);
lean_ctor_set(v_reuseFailAlloc_6429_, 38, v_elimEqs_6412_);
lean_ctor_set(v_reuseFailAlloc_6429_, 39, v_elimStack_6413_);
lean_ctor_set(v_reuseFailAlloc_6429_, 40, v_occurs_6414_);
lean_ctor_set(v_reuseFailAlloc_6429_, 41, v_ignored_6415_);
lean_ctor_set_uint8(v_reuseFailAlloc_6429_, sizeof(void*)*42, v_caseSplits_6409_);
v___x_6424_ = v_reuseFailAlloc_6429_;
goto v_reusejp_6423_;
}
v_reusejp_6423_:
{
lean_object* v___x_6425_; lean_object* v___x_6427_; 
v___x_6425_ = lean_array_fset(v_xs_x27_6420_, v___y_6356_, v___x_6424_);
if (v_isShared_6371_ == 0)
{
lean_ctor_set(v___x_6370_, 0, v___x_6425_);
v___x_6427_ = v___x_6370_;
goto v_reusejp_6426_;
}
else
{
lean_object* v_reuseFailAlloc_6428_; 
v_reuseFailAlloc_6428_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_6428_, 0, v___x_6425_);
lean_ctor_set(v_reuseFailAlloc_6428_, 1, v_typeIdOf_6360_);
lean_ctor_set(v_reuseFailAlloc_6428_, 2, v_exprToStructId_6361_);
lean_ctor_set(v_reuseFailAlloc_6428_, 3, v_exprToStructIdEntries_6362_);
lean_ctor_set(v_reuseFailAlloc_6428_, 4, v_forbiddenNatModules_6363_);
lean_ctor_set(v_reuseFailAlloc_6428_, 5, v_natStructs_6364_);
lean_ctor_set(v_reuseFailAlloc_6428_, 6, v_natTypeIdOf_6365_);
lean_ctor_set(v_reuseFailAlloc_6428_, 7, v_exprToNatStructId_6366_);
v___x_6427_ = v_reuseFailAlloc_6428_;
goto v_reusejp_6426_;
}
v_reusejp_6426_:
{
return v___x_6427_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__0___boxed(lean_object* v___y_6440_, lean_object* v_head_6441_, lean_object* v_s_6442_){
_start:
{
lean_object* v_res_6443_; 
v_res_6443_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__0(v___y_6440_, v_head_6441_, v_s_6442_);
lean_dec(v_head_6441_);
lean_dec(v___y_6440_);
return v_res_6443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__1(lean_object* v___y_6444_, lean_object* v_head_6445_, lean_object* v___x_6446_, lean_object* v_s_6447_){
_start:
{
lean_object* v_structs_6448_; lean_object* v_typeIdOf_6449_; lean_object* v_exprToStructId_6450_; lean_object* v_exprToStructIdEntries_6451_; lean_object* v_forbiddenNatModules_6452_; lean_object* v_natStructs_6453_; lean_object* v_natTypeIdOf_6454_; lean_object* v_exprToNatStructId_6455_; lean_object* v___x_6456_; uint8_t v___x_6457_; 
v_structs_6448_ = lean_ctor_get(v_s_6447_, 0);
v_typeIdOf_6449_ = lean_ctor_get(v_s_6447_, 1);
v_exprToStructId_6450_ = lean_ctor_get(v_s_6447_, 2);
v_exprToStructIdEntries_6451_ = lean_ctor_get(v_s_6447_, 3);
v_forbiddenNatModules_6452_ = lean_ctor_get(v_s_6447_, 4);
v_natStructs_6453_ = lean_ctor_get(v_s_6447_, 5);
v_natTypeIdOf_6454_ = lean_ctor_get(v_s_6447_, 6);
v_exprToNatStructId_6455_ = lean_ctor_get(v_s_6447_, 7);
v___x_6456_ = lean_array_get_size(v_structs_6448_);
v___x_6457_ = lean_nat_dec_lt(v___y_6444_, v___x_6456_);
if (v___x_6457_ == 0)
{
lean_dec_ref(v___x_6446_);
return v_s_6447_;
}
else
{
lean_object* v___x_6459_; uint8_t v_isShared_6460_; uint8_t v_isSharedCheck_6519_; 
lean_inc_ref(v_exprToNatStructId_6455_);
lean_inc_ref(v_natTypeIdOf_6454_);
lean_inc_ref(v_natStructs_6453_);
lean_inc_ref(v_forbiddenNatModules_6452_);
lean_inc_ref(v_exprToStructIdEntries_6451_);
lean_inc_ref(v_exprToStructId_6450_);
lean_inc_ref(v_typeIdOf_6449_);
lean_inc_ref(v_structs_6448_);
v_isSharedCheck_6519_ = !lean_is_exclusive(v_s_6447_);
if (v_isSharedCheck_6519_ == 0)
{
lean_object* v_unused_6520_; lean_object* v_unused_6521_; lean_object* v_unused_6522_; lean_object* v_unused_6523_; lean_object* v_unused_6524_; lean_object* v_unused_6525_; lean_object* v_unused_6526_; lean_object* v_unused_6527_; 
v_unused_6520_ = lean_ctor_get(v_s_6447_, 7);
lean_dec(v_unused_6520_);
v_unused_6521_ = lean_ctor_get(v_s_6447_, 6);
lean_dec(v_unused_6521_);
v_unused_6522_ = lean_ctor_get(v_s_6447_, 5);
lean_dec(v_unused_6522_);
v_unused_6523_ = lean_ctor_get(v_s_6447_, 4);
lean_dec(v_unused_6523_);
v_unused_6524_ = lean_ctor_get(v_s_6447_, 3);
lean_dec(v_unused_6524_);
v_unused_6525_ = lean_ctor_get(v_s_6447_, 2);
lean_dec(v_unused_6525_);
v_unused_6526_ = lean_ctor_get(v_s_6447_, 1);
lean_dec(v_unused_6526_);
v_unused_6527_ = lean_ctor_get(v_s_6447_, 0);
lean_dec(v_unused_6527_);
v___x_6459_ = v_s_6447_;
v_isShared_6460_ = v_isSharedCheck_6519_;
goto v_resetjp_6458_;
}
else
{
lean_dec(v_s_6447_);
v___x_6459_ = lean_box(0);
v_isShared_6460_ = v_isSharedCheck_6519_;
goto v_resetjp_6458_;
}
v_resetjp_6458_:
{
lean_object* v_v_6461_; lean_object* v_id_6462_; lean_object* v_ringId_x3f_6463_; lean_object* v_type_6464_; lean_object* v_u_6465_; lean_object* v_intModuleInst_6466_; lean_object* v_leInst_x3f_6467_; lean_object* v_ltInst_x3f_6468_; lean_object* v_lawfulOrderLTInst_x3f_6469_; lean_object* v_isPreorderInst_x3f_6470_; lean_object* v_orderedAddInst_x3f_6471_; lean_object* v_isLinearInst_x3f_6472_; lean_object* v_noNatDivInst_x3f_6473_; lean_object* v_ringInst_x3f_6474_; lean_object* v_commRingInst_x3f_6475_; lean_object* v_orderedRingInst_x3f_6476_; lean_object* v_fieldInst_x3f_6477_; lean_object* v_charInst_x3f_6478_; lean_object* v_zero_6479_; lean_object* v_ofNatZero_6480_; lean_object* v_one_x3f_6481_; lean_object* v_leFn_x3f_6482_; lean_object* v_ltFn_x3f_6483_; lean_object* v_addFn_6484_; lean_object* v_zsmulFn_6485_; lean_object* v_nsmulFn_6486_; lean_object* v_zsmulFn_x3f_6487_; lean_object* v_nsmulFn_x3f_6488_; lean_object* v_homomulFn_x3f_6489_; lean_object* v_subFn_6490_; lean_object* v_negFn_6491_; lean_object* v_vars_6492_; lean_object* v_varMap_6493_; lean_object* v_lowers_6494_; lean_object* v_uppers_6495_; lean_object* v_diseqs_6496_; lean_object* v_assignment_6497_; uint8_t v_caseSplits_6498_; lean_object* v_conflict_x3f_6499_; lean_object* v_diseqSplits_6500_; lean_object* v_elimEqs_6501_; lean_object* v_elimStack_6502_; lean_object* v_occurs_6503_; lean_object* v_ignored_6504_; lean_object* v___x_6506_; uint8_t v_isShared_6507_; uint8_t v_isSharedCheck_6518_; 
v_v_6461_ = lean_array_fget(v_structs_6448_, v___y_6444_);
v_id_6462_ = lean_ctor_get(v_v_6461_, 0);
v_ringId_x3f_6463_ = lean_ctor_get(v_v_6461_, 1);
v_type_6464_ = lean_ctor_get(v_v_6461_, 2);
v_u_6465_ = lean_ctor_get(v_v_6461_, 3);
v_intModuleInst_6466_ = lean_ctor_get(v_v_6461_, 4);
v_leInst_x3f_6467_ = lean_ctor_get(v_v_6461_, 5);
v_ltInst_x3f_6468_ = lean_ctor_get(v_v_6461_, 6);
v_lawfulOrderLTInst_x3f_6469_ = lean_ctor_get(v_v_6461_, 7);
v_isPreorderInst_x3f_6470_ = lean_ctor_get(v_v_6461_, 8);
v_orderedAddInst_x3f_6471_ = lean_ctor_get(v_v_6461_, 9);
v_isLinearInst_x3f_6472_ = lean_ctor_get(v_v_6461_, 10);
v_noNatDivInst_x3f_6473_ = lean_ctor_get(v_v_6461_, 11);
v_ringInst_x3f_6474_ = lean_ctor_get(v_v_6461_, 12);
v_commRingInst_x3f_6475_ = lean_ctor_get(v_v_6461_, 13);
v_orderedRingInst_x3f_6476_ = lean_ctor_get(v_v_6461_, 14);
v_fieldInst_x3f_6477_ = lean_ctor_get(v_v_6461_, 15);
v_charInst_x3f_6478_ = lean_ctor_get(v_v_6461_, 16);
v_zero_6479_ = lean_ctor_get(v_v_6461_, 17);
v_ofNatZero_6480_ = lean_ctor_get(v_v_6461_, 18);
v_one_x3f_6481_ = lean_ctor_get(v_v_6461_, 19);
v_leFn_x3f_6482_ = lean_ctor_get(v_v_6461_, 20);
v_ltFn_x3f_6483_ = lean_ctor_get(v_v_6461_, 21);
v_addFn_6484_ = lean_ctor_get(v_v_6461_, 22);
v_zsmulFn_6485_ = lean_ctor_get(v_v_6461_, 23);
v_nsmulFn_6486_ = lean_ctor_get(v_v_6461_, 24);
v_zsmulFn_x3f_6487_ = lean_ctor_get(v_v_6461_, 25);
v_nsmulFn_x3f_6488_ = lean_ctor_get(v_v_6461_, 26);
v_homomulFn_x3f_6489_ = lean_ctor_get(v_v_6461_, 27);
v_subFn_6490_ = lean_ctor_get(v_v_6461_, 28);
v_negFn_6491_ = lean_ctor_get(v_v_6461_, 29);
v_vars_6492_ = lean_ctor_get(v_v_6461_, 30);
v_varMap_6493_ = lean_ctor_get(v_v_6461_, 31);
v_lowers_6494_ = lean_ctor_get(v_v_6461_, 32);
v_uppers_6495_ = lean_ctor_get(v_v_6461_, 33);
v_diseqs_6496_ = lean_ctor_get(v_v_6461_, 34);
v_assignment_6497_ = lean_ctor_get(v_v_6461_, 35);
v_caseSplits_6498_ = lean_ctor_get_uint8(v_v_6461_, sizeof(void*)*42);
v_conflict_x3f_6499_ = lean_ctor_get(v_v_6461_, 36);
v_diseqSplits_6500_ = lean_ctor_get(v_v_6461_, 37);
v_elimEqs_6501_ = lean_ctor_get(v_v_6461_, 38);
v_elimStack_6502_ = lean_ctor_get(v_v_6461_, 39);
v_occurs_6503_ = lean_ctor_get(v_v_6461_, 40);
v_ignored_6504_ = lean_ctor_get(v_v_6461_, 41);
v_isSharedCheck_6518_ = !lean_is_exclusive(v_v_6461_);
if (v_isSharedCheck_6518_ == 0)
{
v___x_6506_ = v_v_6461_;
v_isShared_6507_ = v_isSharedCheck_6518_;
goto v_resetjp_6505_;
}
else
{
lean_inc(v_ignored_6504_);
lean_inc(v_occurs_6503_);
lean_inc(v_elimStack_6502_);
lean_inc(v_elimEqs_6501_);
lean_inc(v_diseqSplits_6500_);
lean_inc(v_conflict_x3f_6499_);
lean_inc(v_assignment_6497_);
lean_inc(v_diseqs_6496_);
lean_inc(v_uppers_6495_);
lean_inc(v_lowers_6494_);
lean_inc(v_varMap_6493_);
lean_inc(v_vars_6492_);
lean_inc(v_negFn_6491_);
lean_inc(v_subFn_6490_);
lean_inc(v_homomulFn_x3f_6489_);
lean_inc(v_nsmulFn_x3f_6488_);
lean_inc(v_zsmulFn_x3f_6487_);
lean_inc(v_nsmulFn_6486_);
lean_inc(v_zsmulFn_6485_);
lean_inc(v_addFn_6484_);
lean_inc(v_ltFn_x3f_6483_);
lean_inc(v_leFn_x3f_6482_);
lean_inc(v_one_x3f_6481_);
lean_inc(v_ofNatZero_6480_);
lean_inc(v_zero_6479_);
lean_inc(v_charInst_x3f_6478_);
lean_inc(v_fieldInst_x3f_6477_);
lean_inc(v_orderedRingInst_x3f_6476_);
lean_inc(v_commRingInst_x3f_6475_);
lean_inc(v_ringInst_x3f_6474_);
lean_inc(v_noNatDivInst_x3f_6473_);
lean_inc(v_isLinearInst_x3f_6472_);
lean_inc(v_orderedAddInst_x3f_6471_);
lean_inc(v_isPreorderInst_x3f_6470_);
lean_inc(v_lawfulOrderLTInst_x3f_6469_);
lean_inc(v_ltInst_x3f_6468_);
lean_inc(v_leInst_x3f_6467_);
lean_inc(v_intModuleInst_6466_);
lean_inc(v_u_6465_);
lean_inc(v_type_6464_);
lean_inc(v_ringId_x3f_6463_);
lean_inc(v_id_6462_);
lean_dec(v_v_6461_);
v___x_6506_ = lean_box(0);
v_isShared_6507_ = v_isSharedCheck_6518_;
goto v_resetjp_6505_;
}
v_resetjp_6505_:
{
lean_object* v___x_6508_; lean_object* v_xs_x27_6509_; lean_object* v___x_6510_; lean_object* v___x_6512_; 
v___x_6508_ = lean_box(0);
v_xs_x27_6509_ = lean_array_fset(v_structs_6448_, v___y_6444_, v___x_6508_);
v___x_6510_ = l_Lean_PersistentArray_set___redArg(v_assignment_6497_, v_head_6445_, v___x_6446_);
if (v_isShared_6507_ == 0)
{
lean_ctor_set(v___x_6506_, 35, v___x_6510_);
v___x_6512_ = v___x_6506_;
goto v_reusejp_6511_;
}
else
{
lean_object* v_reuseFailAlloc_6517_; 
v_reuseFailAlloc_6517_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_6517_, 0, v_id_6462_);
lean_ctor_set(v_reuseFailAlloc_6517_, 1, v_ringId_x3f_6463_);
lean_ctor_set(v_reuseFailAlloc_6517_, 2, v_type_6464_);
lean_ctor_set(v_reuseFailAlloc_6517_, 3, v_u_6465_);
lean_ctor_set(v_reuseFailAlloc_6517_, 4, v_intModuleInst_6466_);
lean_ctor_set(v_reuseFailAlloc_6517_, 5, v_leInst_x3f_6467_);
lean_ctor_set(v_reuseFailAlloc_6517_, 6, v_ltInst_x3f_6468_);
lean_ctor_set(v_reuseFailAlloc_6517_, 7, v_lawfulOrderLTInst_x3f_6469_);
lean_ctor_set(v_reuseFailAlloc_6517_, 8, v_isPreorderInst_x3f_6470_);
lean_ctor_set(v_reuseFailAlloc_6517_, 9, v_orderedAddInst_x3f_6471_);
lean_ctor_set(v_reuseFailAlloc_6517_, 10, v_isLinearInst_x3f_6472_);
lean_ctor_set(v_reuseFailAlloc_6517_, 11, v_noNatDivInst_x3f_6473_);
lean_ctor_set(v_reuseFailAlloc_6517_, 12, v_ringInst_x3f_6474_);
lean_ctor_set(v_reuseFailAlloc_6517_, 13, v_commRingInst_x3f_6475_);
lean_ctor_set(v_reuseFailAlloc_6517_, 14, v_orderedRingInst_x3f_6476_);
lean_ctor_set(v_reuseFailAlloc_6517_, 15, v_fieldInst_x3f_6477_);
lean_ctor_set(v_reuseFailAlloc_6517_, 16, v_charInst_x3f_6478_);
lean_ctor_set(v_reuseFailAlloc_6517_, 17, v_zero_6479_);
lean_ctor_set(v_reuseFailAlloc_6517_, 18, v_ofNatZero_6480_);
lean_ctor_set(v_reuseFailAlloc_6517_, 19, v_one_x3f_6481_);
lean_ctor_set(v_reuseFailAlloc_6517_, 20, v_leFn_x3f_6482_);
lean_ctor_set(v_reuseFailAlloc_6517_, 21, v_ltFn_x3f_6483_);
lean_ctor_set(v_reuseFailAlloc_6517_, 22, v_addFn_6484_);
lean_ctor_set(v_reuseFailAlloc_6517_, 23, v_zsmulFn_6485_);
lean_ctor_set(v_reuseFailAlloc_6517_, 24, v_nsmulFn_6486_);
lean_ctor_set(v_reuseFailAlloc_6517_, 25, v_zsmulFn_x3f_6487_);
lean_ctor_set(v_reuseFailAlloc_6517_, 26, v_nsmulFn_x3f_6488_);
lean_ctor_set(v_reuseFailAlloc_6517_, 27, v_homomulFn_x3f_6489_);
lean_ctor_set(v_reuseFailAlloc_6517_, 28, v_subFn_6490_);
lean_ctor_set(v_reuseFailAlloc_6517_, 29, v_negFn_6491_);
lean_ctor_set(v_reuseFailAlloc_6517_, 30, v_vars_6492_);
lean_ctor_set(v_reuseFailAlloc_6517_, 31, v_varMap_6493_);
lean_ctor_set(v_reuseFailAlloc_6517_, 32, v_lowers_6494_);
lean_ctor_set(v_reuseFailAlloc_6517_, 33, v_uppers_6495_);
lean_ctor_set(v_reuseFailAlloc_6517_, 34, v_diseqs_6496_);
lean_ctor_set(v_reuseFailAlloc_6517_, 35, v___x_6510_);
lean_ctor_set(v_reuseFailAlloc_6517_, 36, v_conflict_x3f_6499_);
lean_ctor_set(v_reuseFailAlloc_6517_, 37, v_diseqSplits_6500_);
lean_ctor_set(v_reuseFailAlloc_6517_, 38, v_elimEqs_6501_);
lean_ctor_set(v_reuseFailAlloc_6517_, 39, v_elimStack_6502_);
lean_ctor_set(v_reuseFailAlloc_6517_, 40, v_occurs_6503_);
lean_ctor_set(v_reuseFailAlloc_6517_, 41, v_ignored_6504_);
lean_ctor_set_uint8(v_reuseFailAlloc_6517_, sizeof(void*)*42, v_caseSplits_6498_);
v___x_6512_ = v_reuseFailAlloc_6517_;
goto v_reusejp_6511_;
}
v_reusejp_6511_:
{
lean_object* v___x_6513_; lean_object* v___x_6515_; 
v___x_6513_ = lean_array_fset(v_xs_x27_6509_, v___y_6444_, v___x_6512_);
if (v_isShared_6460_ == 0)
{
lean_ctor_set(v___x_6459_, 0, v___x_6513_);
v___x_6515_ = v___x_6459_;
goto v_reusejp_6514_;
}
else
{
lean_object* v_reuseFailAlloc_6516_; 
v_reuseFailAlloc_6516_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_6516_, 0, v___x_6513_);
lean_ctor_set(v_reuseFailAlloc_6516_, 1, v_typeIdOf_6449_);
lean_ctor_set(v_reuseFailAlloc_6516_, 2, v_exprToStructId_6450_);
lean_ctor_set(v_reuseFailAlloc_6516_, 3, v_exprToStructIdEntries_6451_);
lean_ctor_set(v_reuseFailAlloc_6516_, 4, v_forbiddenNatModules_6452_);
lean_ctor_set(v_reuseFailAlloc_6516_, 5, v_natStructs_6453_);
lean_ctor_set(v_reuseFailAlloc_6516_, 6, v_natTypeIdOf_6454_);
lean_ctor_set(v_reuseFailAlloc_6516_, 7, v_exprToNatStructId_6455_);
v___x_6515_ = v_reuseFailAlloc_6516_;
goto v_reusejp_6514_;
}
v_reusejp_6514_:
{
return v___x_6515_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__1___boxed(lean_object* v___y_6528_, lean_object* v_head_6529_, lean_object* v___x_6530_, lean_object* v_s_6531_){
_start:
{
lean_object* v_res_6532_; 
v_res_6532_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__1(v___y_6528_, v_head_6529_, v___x_6530_, v_s_6531_);
lean_dec(v_head_6529_);
lean_dec(v___y_6528_);
return v_res_6532_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__1(void){
_start:
{
lean_object* v___x_6534_; lean_object* v___x_6535_; 
v___x_6534_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__0));
v___x_6535_ = l_Lean_stringToMessageData(v___x_6534_);
return v___x_6535_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go(lean_object* v_xs_6536_, lean_object* v_a_6537_, lean_object* v_a_6538_, lean_object* v_a_6539_, lean_object* v_a_6540_, lean_object* v_a_6541_, lean_object* v_a_6542_, lean_object* v_a_6543_, lean_object* v_a_6544_, lean_object* v_a_6545_, lean_object* v_a_6546_, lean_object* v_a_6547_, lean_object* v_a_6548_){
_start:
{
if (!lean_is_scalar(v_xs_6536_))
{
lean_object* v_head_6552_; lean_object* v_tail_6553_; lean_object* v___y_6555_; lean_object* v___y_6556_; lean_object* v___y_6557_; lean_object* v___y_6558_; lean_object* v___y_6559_; lean_object* v___y_6560_; lean_object* v___y_6561_; lean_object* v___y_6562_; lean_object* v___y_6563_; lean_object* v___y_6564_; lean_object* v___y_6565_; lean_object* v___y_6566_; lean_object* v___y_6567_; lean_object* v___y_6568_; lean_object* v___y_6569_; lean_object* v___x_6590_; lean_object* v___y_6591_; uint8_t v___y_6592_; 
v_head_6552_ = lean_ctor_get(v_xs_6536_, 0);
lean_inc(v_head_6552_);
v_tail_6553_ = lean_ctor_get(v_xs_6536_, 1);
lean_inc(v_tail_6553_);
lean_dec_ref_known(v_xs_6536_, 2);
v___x_6590_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_6538_, v_a_6539_, v_a_6540_, v_a_6541_, v_a_6542_, v_a_6543_, v_a_6544_, v_a_6545_, v_a_6546_, v_a_6547_, v_a_6548_);
v___y_6591_ = _res.v0;
v___y_6592_ = _res.v1;
}
if (v___y_6592_ == 0)
{
lean_object* v___y_6594_; lean_object* v_elimEqs_6605_; lean_object* v_size_6606_; uint8_t v___x_6607_; 
v_elimEqs_6605_ = lean_ctor_get(v___y_6591_, 38);
lean_inc_ref(v_elimEqs_6605_);
lean_dec(v___y_6591_);
v_size_6606_ = lean_ctor_get(v_elimEqs_6605_, 2);
v___x_6607_ = lean_nat_dec_lt(v_head_6552_, v_size_6606_);
if (v___x_6607_ == 0)
{
lean_object* v___x_6608_; 
lean_dec_ref(v_elimEqs_6605_);
v___x_6608_ = l_outOfBounds___redArg(v___x_6590_);
v___y_6594_ = v___x_6608_;
goto v___jp_6593_;
}
else
{
lean_object* v___x_6609_; 
v___x_6609_ = l_Lean_PersistentArray_get_x21___redArg(v___x_6590_, v_elimEqs_6605_, v_head_6552_);
lean_dec_ref(v_elimEqs_6605_);
v___y_6594_ = v___x_6609_;
goto v___jp_6593_;
}
v___jp_6593_:
{
if (lean_obj_tag(v___y_6594_) == 1)
{
lean_object* v_val_6595_; lean_object* v_p_6596_; lean_object* v___x_6597_; lean_object* v___x_6598_; uint8_t v___x_6599_; 
v_val_6595_ = lean_ctor_get(v___y_6594_, 0);
lean_inc(v_val_6595_);
lean_dec_ref_known(v___y_6594_, 1);
v_p_6596_ = lean_ctor_get(v_val_6595_, 0);
v___x_6597_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_6596_, v_head_6552_);
v___x_6598_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerDiseqConflict___closed__0);
v___x_6599_ = lean_int_dec_eq(v___x_6597_, v___x_6598_);
if (v___x_6599_ == 0)
{
lean_inc(v_p_6596_);
v___y_6555_ = v___x_6597_;
v___y_6556_ = v_val_6595_;
v___y_6557_ = v_p_6596_;
v___y_6558_ = v_a_6537_;
v___y_6559_ = v_a_6538_;
v___y_6560_ = v_a_6539_;
v___y_6561_ = v_a_6540_;
v___y_6562_ = v_a_6541_;
v___y_6563_ = v_a_6542_;
v___y_6564_ = v_a_6543_;
v___y_6565_ = v_a_6544_;
v___y_6566_ = v_a_6545_;
v___y_6567_ = v_a_6546_;
v___y_6568_ = v_a_6547_;
v___y_6569_ = v_a_6548_;
goto v___jp_6554_;
}
else
{
lean_object* v___y_6600_; uint8_t v___y_6601_; 
lean_dec(v___x_6597_);
lean_dec(v_tail_6553_);
lean_dec(v_head_6552_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg(v_val_6595_, v_a_6538_, v_a_6539_, v_a_6540_, v_a_6541_, v_a_6542_, v_a_6543_, v_a_6544_, v_a_6545_, v_a_6546_, v_a_6547_, v_a_6548_);
v___y_6600_ = _res.v0;
v___y_6601_ = _res.v1;
}
lean_dec(v_val_6595_);
struct lean_results_1 _res = {v___y_6600_, v___y_6601_};
return _res;
}
}
else
{
lean_object* v___x_6602_; 
lean_dec(v___y_6594_);
lean_dec(v_tail_6553_);
lean_dec(v_head_6552_);
v___x_6602_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_findCase_spec__1___redArg(v___x_6602_, v_a_6545_, v_a_6546_, v_a_6547_, v_a_6548_);
}
}
}
else
{
uint8_t v_tag_6610_; 
lean_dec(v_tail_6553_);
lean_dec(v_head_6552_);
v_tag_6610_ = 1;
struct lean_results_1 _res = {v___y_6591_, v_tag_6610_};
return _res;
}
v___jp_6554_:
{
lean_object* v___f_6570_; lean_object* v___x_6571_; lean_object* v___y_6572_; uint8_t v___y_6573_; 
lean_inc(v_head_6552_);
lean_inc(v___y_6559_);
v___f_6570_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__0___boxed), 3, 2);
lean_closure_set(v___f_6570_, 0, v___y_6559_);
lean_closure_set(v___f_6570_, 1, v_head_6552_);
v___x_6571_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_6571_, v___f_6570_, v___y_6560_);
v___y_6572_ = _res.v0;
v___y_6573_ = _res.v1;
}
if (v___y_6573_ == 0)
{
lean_object* v___y_6574_; uint8_t v___y_6575_; 
lean_dec(v___y_6572_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v___y_6557_, v___y_6559_, v___y_6560_, v___y_6561_, v___y_6562_, v___y_6563_, v___y_6564_, v___y_6565_, v___y_6566_, v___y_6567_, v___y_6568_, v___y_6569_);
v___y_6574_ = _res.v0;
v___y_6575_ = _res.v1;
}
if (v___y_6575_ == 0)
{
if (lean_obj_tag(v___y_6574_) == 1)
{
lean_object* v_val_6576_; lean_object* v___x_6577_; lean_object* v___x_6578_; lean_object* v___x_6579_; lean_object* v___f_6580_; lean_object* v___y_6581_; uint8_t v___y_6582_; 
lean_dec_ref(v___y_6556_);
v_val_6576_ = lean_ctor_get(v___y_6574_, 0);
lean_inc(v_val_6576_);
lean_dec_ref_known(v___y_6574_, 1);
v___x_6577_ = l_Rat_neg(v_val_6576_);
v___x_6578_ = l_Rat_ofInt(v___y_6555_);
v___x_6579_ = l_Rat_div(v___x_6577_, v___x_6578_);
lean_dec_ref(v___x_6577_);
lean_inc_ref(v___x_6579_);
lean_inc(v_head_6552_);
lean_inc(v___y_6559_);
v___f_6580_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___lam__1___boxed), 4, 3);
lean_closure_set(v___f_6580_, 0, v___y_6559_);
lean_closure_set(v___f_6580_, 1, v_head_6552_);
lean_closure_set(v___f_6580_, 2, v___x_6579_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment(v_head_6552_, v___x_6579_, v___y_6559_, v___y_6560_, v___y_6561_, v___y_6562_, v___y_6563_, v___y_6564_, v___y_6565_, v___y_6566_, v___y_6567_, v___y_6568_, v___y_6569_);
v___y_6581_ = _res.v0;
v___y_6582_ = _res.v1;
}
lean_dec(v_head_6552_);
if (v___y_6582_ == 0)
{
lean_object* v___y_6583_; uint8_t v___y_6584_; 
lean_dec(v___y_6581_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_6571_, v___f_6580_, v___y_6560_);
v___y_6583_ = _res.v0;
v___y_6584_ = _res.v1;
}
if (v___y_6584_ == 0)
{
lean_dec(v___y_6583_);
v_xs_6536_ = v_tail_6553_;
v_a_6537_ = v___y_6558_;
v_a_6538_ = v___y_6559_;
v_a_6539_ = v___y_6560_;
v_a_6540_ = v___y_6561_;
v_a_6541_ = v___y_6562_;
v_a_6542_ = v___y_6563_;
v_a_6543_ = v___y_6564_;
v_a_6544_ = v___y_6565_;
v_a_6545_ = v___y_6566_;
v_a_6546_ = v___y_6567_;
v_a_6547_ = v___y_6568_;
v_a_6548_ = v___y_6569_;
goto _start;
}
else
{
lean_dec(v_tail_6553_);
struct lean_results_1 _res = {v___y_6583_, v___y_6584_};
return _res;
}
}
else
{
lean_dec_ref(v___f_6580_);
lean_dec(v_tail_6553_);
struct lean_results_1 _res = {v___y_6581_, v___y_6582_};
return _res;
}
}
else
{
lean_object* v___y_6587_; uint8_t v___y_6588_; 
lean_dec(v___y_6574_);
lean_dec(v___y_6555_);
lean_dec(v_tail_6553_);
lean_dec(v_head_6552_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_EqCnstr_throwUnexpected___redArg(v___y_6556_, v___y_6559_, v___y_6560_, v___y_6561_, v___y_6562_, v___y_6563_, v___y_6564_, v___y_6565_, v___y_6566_, v___y_6567_, v___y_6568_, v___y_6569_);
v___y_6587_ = _res.v0;
v___y_6588_ = _res.v1;
}
lean_dec_ref(v___y_6556_);
struct lean_results_1 _res = {v___y_6587_, v___y_6588_};
return _res;
}
}
else
{
uint8_t v_tag_6589_; 
lean_dec_ref(v___y_6556_);
lean_dec(v___y_6555_);
lean_dec(v_tail_6553_);
lean_dec(v_head_6552_);
v_tag_6589_ = 1;
struct lean_results_1 _res = {v___y_6574_, v_tag_6589_};
return _res;
}
}
else
{
lean_dec(v___y_6557_);
lean_dec_ref(v___y_6556_);
lean_dec(v___y_6555_);
lean_dec(v_tail_6553_);
lean_dec(v_head_6552_);
struct lean_results_1 _res = {v___y_6572_, v___y_6573_};
return _res;
}
}
}
else
{
lean_object* v___x_6550_; uint8_t v_tag_6551_; 
v___x_6550_ = lean_box(0);
v_tag_6551_ = 0;
struct lean_results_1 _res = {v___x_6550_, v_tag_6551_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go___boxed(lean_object* v_xs_6611_, lean_object* v_a_6612_, lean_object* v_a_6613_, lean_object* v_a_6614_, lean_object* v_a_6615_, lean_object* v_a_6616_, lean_object* v_a_6617_, lean_object* v_a_6618_, lean_object* v_a_6619_, lean_object* v_a_6620_, lean_object* v_a_6621_, lean_object* v_a_6622_, lean_object* v_a_6623_, lean_object* v_a_6624_){
_start:
{
lean_object* v_res_6625_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go(v_xs_6611_, v_a_6612_, v_a_6613_, v_a_6614_, v_a_6615_, v_a_6616_, v_a_6617_, v_a_6618_, v_a_6619_, v_a_6620_, v_a_6621_, v_a_6622_, v_a_6623_);
v_res_6625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6625_, 0, _res.v0);
}
lean_dec(v_a_6623_);
lean_dec_ref(v_a_6622_);
lean_dec(v_a_6621_);
lean_dec_ref(v_a_6620_);
lean_dec(v_a_6619_);
lean_dec_ref(v_a_6618_);
lean_dec(v_a_6617_);
lean_dec_ref(v_a_6616_);
lean_dec(v_a_6615_);
lean_dec(v_a_6614_);
lean_dec(v_a_6613_);
lean_dec(v_a_6612_);
return v_res_6625_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars(lean_object* v_a_6626_, lean_object* v_a_6627_, lean_object* v_a_6628_, lean_object* v_a_6629_, lean_object* v_a_6630_, lean_object* v_a_6631_, lean_object* v_a_6632_, lean_object* v_a_6633_, lean_object* v_a_6634_, lean_object* v_a_6635_, lean_object* v_a_6636_, lean_object* v_a_6637_){
_start:
{
lean_object* v___y_6639_; uint8_t v___y_6640_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_6627_, v_a_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_, v_a_6633_, v_a_6634_, v_a_6635_, v_a_6636_, v_a_6637_);
v___y_6639_ = _res.v0;
v___y_6640_ = _res.v1;
}
if (v___y_6640_ == 0)
{
uint8_t v___x_6641_; 
v___x_6641_ = lean_unbox(v___y_6639_);
lean_dec(v___y_6639_);
if (v___x_6641_ == 0)
{
lean_object* v___y_6642_; uint8_t v___y_6643_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_6627_, v_a_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_, v_a_6633_, v_a_6634_, v_a_6635_, v_a_6636_, v_a_6637_);
v___y_6642_ = _res.v0;
v___y_6643_ = _res.v1;
}
if (v___y_6643_ == 0)
{
lean_object* v_elimStack_6644_; 
v_elimStack_6644_ = lean_ctor_get(v___y_6642_, 39);
lean_inc(v_elimStack_6644_);
lean_dec(v___y_6642_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars_go(v_elimStack_6644_, v_a_6626_, v_a_6627_, v_a_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_, v_a_6633_, v_a_6634_, v_a_6635_, v_a_6636_, v_a_6637_);
}
else
{
uint8_t v_tag_6647_; 
v_tag_6647_ = 1;
struct lean_results_1 _res = {v___y_6642_, v_tag_6647_};
return _res;
}
}
else
{
lean_object* v___x_6648_; uint8_t v_tag_6649_; 
v___x_6648_ = lean_box(0);
v_tag_6649_ = 0;
struct lean_results_1 _res = {v___x_6648_, v_tag_6649_};
return _res;
}
}
else
{
uint8_t v_tag_6650_; 
v_tag_6650_ = 1;
struct lean_results_1 _res = {v___y_6639_, v_tag_6650_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars___boxed(lean_object* v_a_6651_, lean_object* v_a_6652_, lean_object* v_a_6653_, lean_object* v_a_6654_, lean_object* v_a_6655_, lean_object* v_a_6656_, lean_object* v_a_6657_, lean_object* v_a_6658_, lean_object* v_a_6659_, lean_object* v_a_6660_, lean_object* v_a_6661_, lean_object* v_a_6662_, lean_object* v_a_6663_){
_start:
{
lean_object* v_res_6664_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars(v_a_6651_, v_a_6652_, v_a_6653_, v_a_6654_, v_a_6655_, v_a_6656_, v_a_6657_, v_a_6658_, v_a_6659_, v_a_6660_, v_a_6661_, v_a_6662_);
v_res_6664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6664_, 0, _res.v0);
}
lean_dec(v_a_6662_);
lean_dec_ref(v_a_6661_);
lean_dec(v_a_6660_);
lean_dec_ref(v_a_6659_);
lean_dec(v_a_6658_);
lean_dec_ref(v_a_6657_);
lean_dec(v_a_6656_);
lean_dec_ref(v_a_6655_);
lean_dec(v_a_6654_);
lean_dec(v_a_6653_);
lean_dec(v_a_6652_);
lean_dec(v_a_6651_);
return v_res_6664_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_6666_; lean_object* v___x_6667_; 
v___x_6666_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__0));
v___x_6667_ = l_Lean_stringToMessageData(v___x_6666_);
return v___x_6667_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_6669_; lean_object* v___x_6670_; 
v___x_6669_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__2));
v___x_6670_ = l_Lean_stringToMessageData(v___x_6669_);
return v___x_6670_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1(lean_object* v___x_6671_, lean_object* v___x_6672_, lean_object* v___x_6673_, lean_object* v___x_6674_, lean_object* v___f_6675_, lean_object* v_____r_6676_, lean_object* v___y_6677_, lean_object* v___y_6678_, lean_object* v___y_6679_, lean_object* v___y_6680_, lean_object* v___y_6681_, lean_object* v___y_6682_, lean_object* v___y_6683_, lean_object* v___y_6684_, lean_object* v___y_6685_, lean_object* v___y_6686_, lean_object* v___y_6687_, lean_object* v___y_6688_){
_start:
{
lean_object* v___y_6698_; uint8_t v___y_6699_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_6672_, v___y_6687_, v___y_6688_);
v___y_6698_ = _res.v0;
v___y_6699_ = _res.v1;
}
if (v___y_6699_ == 0)
{
lean_object* v___y_6700_; uint8_t v___y_6701_; 
lean_dec(v___y_6698_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasAssignment(v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6700_ = _res.v0;
v___y_6701_ = _res.v1;
}
if (v___y_6701_ == 0)
{
uint8_t v___x_6702_; 
v___x_6702_ = lean_unbox(v___y_6700_);
lean_dec(v___y_6700_);
if (v___x_6702_ == 0)
{
lean_object* v___y_6703_; uint8_t v___y_6704_; 
lean_dec_ref(v___f_6675_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_6679_);
v___y_6703_ = _res.v0;
v___y_6704_ = _res.v1;
}
if (v___y_6704_ == 0)
{
uint8_t v___x_6705_; 
v___x_6705_ = lean_unbox(v___y_6703_);
lean_dec(v___y_6703_);
if (v___x_6705_ == 0)
{
lean_object* v___y_6706_; uint8_t v___y_6707_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6706_ = _res.v0;
v___y_6707_ = _res.v1;
}
if (v___y_6707_ == 0)
{
lean_object* v_conflict_x3f_6708_; 
v_conflict_x3f_6708_ = lean_ctor_get(v___y_6706_, 36);
lean_inc(v_conflict_x3f_6708_);
lean_dec(v___y_6706_);
if (lean_obj_tag(v_conflict_x3f_6708_) == 1)
{
lean_object* v_val_6709_; lean_object* v___x_6711_; uint8_t v_isShared_6712_; uint8_t v_isSharedCheck_6720_; 
lean_dec(v___x_6674_);
v_val_6709_ = lean_ctor_get(v_conflict_x3f_6708_, 0);
v_isSharedCheck_6720_ = !lean_is_exclusive(v_conflict_x3f_6708_);
if (v_isSharedCheck_6720_ == 0)
{
v___x_6711_ = v_conflict_x3f_6708_;
v_isShared_6712_ = v_isSharedCheck_6720_;
goto v_resetjp_6710_;
}
else
{
lean_inc(v_val_6709_);
lean_dec(v_conflict_x3f_6708_);
v___x_6711_ = lean_box(0);
v_isShared_6712_ = v_isSharedCheck_6720_;
goto v_resetjp_6710_;
}
v_resetjp_6710_:
{
lean_object* v___y_6713_; uint8_t v___y_6714_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resolveConflict(v_val_6709_, v___y_6677_, v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6713_ = _res.v0;
v___y_6714_ = _res.v1;
}
if (v___y_6714_ == 0)
{
lean_object* v___x_6716_; 
lean_dec(v___y_6713_);
if (v_isShared_6712_ == 0)
{
lean_ctor_set(v___x_6711_, 0, v___x_6673_);
v___x_6716_ = v___x_6711_;
goto v_reusejp_6715_;
}
else
{
lean_object* v_reuseFailAlloc_6718_; 
v_reuseFailAlloc_6718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6718_, 0, v___x_6673_);
v___x_6716_ = v_reuseFailAlloc_6718_;
goto v_reusejp_6715_;
}
v_reusejp_6715_:
{
uint8_t v_tag_6717_; 
v_tag_6717_ = 0;
struct lean_results_1 _res = {v___x_6716_, v_tag_6717_};
return _res;
}
}
else
{
uint8_t v_tag_6719_; 
lean_del_object(v___x_6711_);
lean_dec_ref(v___x_6673_);
v_tag_6719_ = 1;
struct lean_results_1 _res = {v___y_6713_, v_tag_6719_};
return _res;
}
}
}
else
{
lean_object* v___y_6721_; uint8_t v___y_6722_; 
lean_dec(v_conflict_x3f_6708_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6721_ = _res.v0;
v___y_6722_ = _res.v1;
}
if (v___y_6722_ == 0)
{
lean_object* v_assignment_6723_; lean_object* v_size_6724_; lean_object* v___y_6726_; lean_object* v___y_6727_; lean_object* v___y_6728_; lean_object* v___y_6729_; lean_object* v___y_6730_; lean_object* v___y_6731_; lean_object* v___y_6732_; lean_object* v___y_6733_; lean_object* v___y_6734_; lean_object* v___y_6735_; lean_object* v___y_6736_; lean_object* v___y_6737_; lean_object* v_toCold_6743_; lean_object* v_options_6744_; uint8_t v_hasTrace_6745_; 
v_assignment_6723_ = lean_ctor_get(v___y_6721_, 35);
lean_inc_ref(v_assignment_6723_);
lean_dec(v___y_6721_);
v_size_6724_ = lean_ctor_get(v_assignment_6723_, 2);
lean_inc(v_size_6724_);
lean_dec_ref(v_assignment_6723_);
v_toCold_6743_ = lean_ctor_get(v___y_6687_, 0);
v_options_6744_ = lean_ctor_get(v_toCold_6743_, 2);
v_hasTrace_6745_ = lean_ctor_get_uint8(v_options_6744_, sizeof(void*)*1);
if (v_hasTrace_6745_ == 0)
{
lean_dec(v___x_6674_);
v___y_6726_ = v___y_6677_;
v___y_6727_ = v___y_6678_;
v___y_6728_ = v___y_6679_;
v___y_6729_ = v___y_6680_;
v___y_6730_ = v___y_6681_;
v___y_6731_ = v___y_6682_;
v___y_6732_ = v___y_6683_;
v___y_6733_ = v___y_6684_;
v___y_6734_ = v___y_6685_;
v___y_6735_ = v___y_6686_;
v___y_6736_ = v___y_6687_;
v___y_6737_ = v___y_6688_;
goto v___jp_6725_;
}
else
{
lean_object* v_inheritedTraceOptions_6746_; lean_object* v___x_6747_; lean_object* v___x_6748_; uint8_t v___x_6749_; 
v_inheritedTraceOptions_6746_ = lean_ctor_get(v_toCold_6743_, 11);
v___x_6747_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
lean_inc(v___x_6674_);
v___x_6748_ = l_Lean_Name_append(v___x_6747_, v___x_6674_);
v___x_6749_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6746_, v_options_6744_, v___x_6748_);
lean_dec(v___x_6748_);
if (v___x_6749_ == 0)
{
lean_dec(v___x_6674_);
v___y_6726_ = v___y_6677_;
v___y_6727_ = v___y_6678_;
v___y_6728_ = v___y_6679_;
v___y_6729_ = v___y_6680_;
v___y_6730_ = v___y_6681_;
v___y_6731_ = v___y_6682_;
v___y_6732_ = v___y_6683_;
v___y_6733_ = v___y_6684_;
v___y_6734_ = v___y_6685_;
v___y_6735_ = v___y_6686_;
v___y_6736_ = v___y_6687_;
v___y_6737_ = v___y_6688_;
goto v___jp_6725_;
}
else
{
lean_object* v___y_6750_; uint8_t v___y_6751_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_size_6724_, v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6750_ = _res.v0;
v___y_6751_ = _res.v1;
}
if (v___y_6751_ == 0)
{
lean_object* v___y_6752_; uint8_t v___y_6753_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6752_ = _res.v0;
v___y_6753_ = _res.v1;
}
if (v___y_6753_ == 0)
{
lean_object* v_assignment_6754_; lean_object* v___x_6755_; lean_object* v___x_6756_; lean_object* v___x_6757_; lean_object* v___x_6758_; lean_object* v___x_6759_; lean_object* v___x_6760_; lean_object* v___x_6761_; lean_object* v___x_6762_; lean_object* v___x_6763_; lean_object* v___x_6764_; lean_object* v___x_6765_; lean_object* v___x_6766_; lean_object* v___x_6767_; lean_object* v___x_6768_; lean_object* v___x_6769_; lean_object* v___y_6770_; uint8_t v___y_6771_; 
v_assignment_6754_ = lean_ctor_get(v___y_6752_, 35);
lean_inc_ref(v_assignment_6754_);
lean_dec(v___y_6752_);
v___x_6755_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__1, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__1);
v___x_6756_ = l_Lean_MessageData_ofExpr(v___y_6750_);
v___x_6757_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6757_, 0, v___x_6755_);
lean_ctor_set(v___x_6757_, 1, v___x_6756_);
v___x_6758_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4, &l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Linear_resolveLowerUpperConflict___closed__4);
v___x_6759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6759_, 0, v___x_6757_);
lean_ctor_set(v___x_6759_, 1, v___x_6758_);
v___x_6760_ = l_Nat_reprFast(v_size_6724_);
v___x_6761_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_6761_, 0, v___x_6760_);
v___x_6762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6762_, 0, v___x_6761_);
v___x_6763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6763_, 0, v___x_6759_);
lean_ctor_set(v___x_6763_, 1, v___x_6762_);
v___x_6764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6764_, 0, v___x_6763_);
lean_ctor_set(v___x_6764_, 1, v___x_6758_);
v___x_6765_ = l_Lean_PersistentArray_toList___redArg(v_assignment_6754_);
lean_dec_ref(v_assignment_6754_);
v___x_6766_ = lean_box(0);
v___x_6767_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Linear_processVar_spec__1(v___x_6765_, v___x_6766_);
v___x_6768_ = l_Lean_MessageData_ofList(v___x_6767_);
v___x_6769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6769_, 0, v___x_6764_);
lean_ctor_set(v___x_6769_, 1, v___x_6768_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_6674_, v___x_6769_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6770_ = _res.v0;
v___y_6771_ = _res.v1;
}
if (v___y_6771_ == 0)
{
lean_dec(v___y_6770_);
v___y_6726_ = v___y_6677_;
v___y_6727_ = v___y_6678_;
v___y_6728_ = v___y_6679_;
v___y_6729_ = v___y_6680_;
v___y_6730_ = v___y_6681_;
v___y_6731_ = v___y_6682_;
v___y_6732_ = v___y_6683_;
v___y_6733_ = v___y_6684_;
v___y_6734_ = v___y_6685_;
v___y_6735_ = v___y_6686_;
v___y_6736_ = v___y_6687_;
v___y_6737_ = v___y_6688_;
goto v___jp_6725_;
}
else
{
uint8_t v_tag_6772_; 
lean_dec(v_size_6724_);
lean_dec_ref(v___x_6673_);
v_tag_6772_ = 1;
struct lean_results_1 _res = {v___y_6770_, v_tag_6772_};
return _res;
}
}
else
{
uint8_t v_tag_6773_; 
lean_dec(v___y_6750_);
lean_dec(v_size_6724_);
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v_tag_6773_ = 1;
struct lean_results_1 _res = {v___y_6752_, v_tag_6773_};
return _res;
}
}
else
{
uint8_t v_tag_6774_; 
lean_dec(v_size_6724_);
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v_tag_6774_ = 1;
struct lean_results_1 _res = {v___y_6750_, v_tag_6774_};
return _res;
}
}
}
v___jp_6725_:
{
lean_object* v___y_6738_; uint8_t v___y_6739_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_processVar(v_size_6724_, v___y_6726_, v___y_6727_, v___y_6728_, v___y_6729_, v___y_6730_, v___y_6731_, v___y_6732_, v___y_6733_, v___y_6734_, v___y_6735_, v___y_6736_, v___y_6737_);
v___y_6738_ = _res.v0;
v___y_6739_ = _res.v1;
}
lean_dec(v_size_6724_);
if (v___y_6739_ == 0)
{
lean_object* v___x_6740_; uint8_t v_tag_6741_; 
lean_dec(v___y_6738_);
v___x_6740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6740_, 0, v___x_6673_);
v_tag_6741_ = 0;
struct lean_results_1 _res = {v___x_6740_, v_tag_6741_};
return _res;
}
else
{
uint8_t v_tag_6742_; 
lean_dec_ref(v___x_6673_);
v_tag_6742_ = 1;
struct lean_results_1 _res = {v___y_6738_, v_tag_6742_};
return _res;
}
}
}
else
{
uint8_t v_tag_6775_; 
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v_tag_6775_ = 1;
struct lean_results_1 _res = {v___y_6721_, v_tag_6775_};
return _res;
}
}
}
else
{
uint8_t v_tag_6776_; 
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v_tag_6776_ = 1;
struct lean_results_1 _res = {v___y_6706_, v_tag_6776_};
return _res;
}
}
else
{
lean_object* v___x_6777_; lean_object* v___x_6778_; lean_object* v___x_6779_; uint8_t v_tag_6780_; 
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v___x_6777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6777_, 0, v___x_6671_);
v___x_6778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6778_, 0, v___x_6777_);
lean_ctor_set(v___x_6778_, 1, v___x_6671_);
v___x_6779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6779_, 0, v___x_6778_);
v_tag_6780_ = 0;
struct lean_results_1 _res = {v___x_6779_, v_tag_6780_};
return _res;
}
}
else
{
uint8_t v_tag_6781_; 
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v_tag_6781_ = 1;
struct lean_results_1 _res = {v___y_6703_, v_tag_6781_};
return _res;
}
}
else
{
lean_object* v_toCold_6782_; lean_object* v_inheritedTraceOptions_6783_; lean_object* v___x_6784_; 
lean_dec_ref(v___x_6673_);
v_toCold_6782_ = lean_ctor_get(v___y_6687_, 0);
v_inheritedTraceOptions_6783_ = lean_ctor_get(v_toCold_6782_, 11);
lean_inc(v___y_6688_);
lean_inc_ref(v___y_6687_);
lean_inc(v___y_6686_);
lean_inc_ref(v___y_6685_);
lean_inc(v___y_6684_);
lean_inc_ref(v___y_6683_);
lean_inc(v___y_6682_);
lean_inc_ref(v___y_6681_);
lean_inc(v___y_6680_);
lean_inc(v___y_6679_);
lean_inc(v___y_6678_);
lean_inc(v___y_6677_);
lean_inc_ref(v_inheritedTraceOptions_6783_);
v___x_6784_ = lean_apply_14(v___f_6675_, v_inheritedTraceOptions_6783_, v___y_6677_, v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_, lean_box(0));
if (lean_ptr_tag(v___x_6784_) == 0)
{
lean_object* v_a_6785_; uint8_t v___x_6786_; 
v_a_6785_ = lean_ctor_get(v___x_6784_, 0);
lean_inc(v_a_6785_);
lean_dec_ref_known(v___x_6784_, 1);
v___x_6786_ = lean_unbox(v_a_6785_);
lean_dec(v_a_6785_);
if (v___x_6786_ == 0)
{
lean_dec(v___x_6674_);
goto v___jp_6690_;
}
else
{
lean_object* v___x_6787_; lean_object* v___y_6788_; uint8_t v___y_6789_; 
v___x_6787_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___closed__3);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_6674_, v___x_6787_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6788_ = _res.v0;
v___y_6789_ = _res.v1;
}
if (v___y_6789_ == 0)
{
lean_dec(v___y_6788_);
goto v___jp_6690_;
}
else
{
uint8_t v_tag_6790_; 
v_tag_6790_ = 1;
struct lean_results_1 _res = {v___y_6788_, v_tag_6790_};
return _res;
}
}
}
else
{
lean_object* v_a_6791_; uint8_t v_tag_6792_; 
lean_dec(v___x_6674_);
v_a_6791_ = lean_ctor_get(v___x_6784_, 0);
lean_inc(v_a_6791_);
lean_dec_ref_known(v___x_6784_, 1);
v_tag_6792_ = 1;
struct lean_results_1 _res = {v_a_6791_, v_tag_6792_};
return _res;
}
}
}
else
{
uint8_t v_tag_6793_; 
lean_dec_ref(v___f_6675_);
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v_tag_6793_ = 1;
struct lean_results_1 _res = {v___y_6700_, v_tag_6793_};
return _res;
}
}
else
{
uint8_t v_tag_6794_; 
lean_dec_ref(v___f_6675_);
lean_dec(v___x_6674_);
lean_dec_ref(v___x_6673_);
v_tag_6794_ = 1;
struct lean_results_1 _res = {v___y_6698_, v_tag_6794_};
return _res;
}
v___jp_6690_:
{
lean_object* v___y_6691_; uint8_t v___y_6692_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_assignElimVars(v___y_6677_, v___y_6678_, v___y_6679_, v___y_6680_, v___y_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v___y_6691_ = _res.v0;
v___y_6692_ = _res.v1;
}
if (v___y_6692_ == 0)
{
lean_object* v___x_6693_; lean_object* v___x_6694_; lean_object* v___x_6695_; uint8_t v_tag_6696_; 
lean_dec(v___y_6691_);
v___x_6693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6693_, 0, v___x_6671_);
v___x_6694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6694_, 0, v___x_6693_);
lean_ctor_set(v___x_6694_, 1, v___x_6671_);
v___x_6695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6695_, 0, v___x_6694_);
v_tag_6696_ = 0;
struct lean_results_1 _res = {v___x_6695_, v_tag_6696_};
return _res;
}
else
{
uint8_t v_tag_6697_; 
v_tag_6697_ = 1;
struct lean_results_1 _res = {v___y_6691_, v_tag_6697_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_6795_ = _args[0];
lean_object* v___x_6796_ = _args[1];
lean_object* v___x_6797_ = _args[2];
lean_object* v___x_6798_ = _args[3];
lean_object* v___f_6799_ = _args[4];
lean_object* v_____r_6800_ = _args[5];
lean_object* v___y_6801_ = _args[6];
lean_object* v___y_6802_ = _args[7];
lean_object* v___y_6803_ = _args[8];
lean_object* v___y_6804_ = _args[9];
lean_object* v___y_6805_ = _args[10];
lean_object* v___y_6806_ = _args[11];
lean_object* v___y_6807_ = _args[12];
lean_object* v___y_6808_ = _args[13];
lean_object* v___y_6809_ = _args[14];
lean_object* v___y_6810_ = _args[15];
lean_object* v___y_6811_ = _args[16];
lean_object* v___y_6812_ = _args[17];
lean_object* v___y_6813_ = _args[18];
_start:
{
lean_object* v_res_6814_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1(v___x_6795_, v___x_6796_, v___x_6797_, v___x_6798_, v___f_6799_, v_____r_6800_, v___y_6801_, v___y_6802_, v___y_6803_, v___y_6804_, v___y_6805_, v___y_6806_, v___y_6807_, v___y_6808_, v___y_6809_, v___y_6810_, v___y_6811_, v___y_6812_);
v_res_6814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6814_, 0, _res.v0);
}
lean_dec(v___y_6812_);
lean_dec_ref(v___y_6811_);
lean_dec(v___y_6810_);
lean_dec_ref(v___y_6809_);
lean_dec(v___y_6808_);
lean_dec_ref(v___y_6807_);
lean_dec(v___y_6806_);
lean_dec_ref(v___y_6805_);
lean_dec(v___y_6804_);
lean_dec(v___y_6803_);
lean_dec(v___y_6802_);
lean_dec(v___y_6801_);
return v_res_6814_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__0(lean_object* v___x_6815_, lean_object* v_____do__lift_6816_, lean_object* v___y_6817_, lean_object* v___y_6818_, lean_object* v___y_6819_, lean_object* v___y_6820_, lean_object* v___y_6821_, lean_object* v___y_6822_, lean_object* v___y_6823_, lean_object* v___y_6824_, lean_object* v___y_6825_, lean_object* v___y_6826_, lean_object* v___y_6827_, lean_object* v___y_6828_){
_start:
{
lean_object* v_toCold_6830_; lean_object* v_options_6831_; uint8_t v_hasTrace_6832_; 
v_toCold_6830_ = lean_ctor_get(v___y_6827_, 0);
v_options_6831_ = lean_ctor_get(v_toCold_6830_, 2);
v_hasTrace_6832_ = lean_ctor_get_uint8(v_options_6831_, sizeof(void*)*1);
if (v_hasTrace_6832_ == 0)
{
uint8_t v_tag_6833_; lean_object* v___x_6834_; 
lean_dec(v___x_6815_);
v_tag_6833_ = 0;
v___x_6834_ = lean_box(v_hasTrace_6832_);
struct lean_results_1 _res = {v___x_6834_, v_tag_6833_};
return _res;
}
else
{
lean_object* v___x_6835_; lean_object* v___x_6836_; uint8_t v___x_6837_; uint8_t v_tag_6838_; lean_object* v___x_6839_; 
v___x_6835_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__7));
v___x_6836_ = l_Lean_Name_append(v___x_6835_, v___x_6815_);
v___x_6837_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_6816_, v_options_6831_, v___x_6836_);
lean_dec(v___x_6836_);
v_tag_6838_ = 0;
v___x_6839_ = lean_box(v___x_6837_);
struct lean_results_1 _res = {v___x_6839_, v_tag_6838_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__0___boxed(lean_object* v___x_6840_, lean_object* v_____do__lift_6841_, lean_object* v___y_6842_, lean_object* v___y_6843_, lean_object* v___y_6844_, lean_object* v___y_6845_, lean_object* v___y_6846_, lean_object* v___y_6847_, lean_object* v___y_6848_, lean_object* v___y_6849_, lean_object* v___y_6850_, lean_object* v___y_6851_, lean_object* v___y_6852_, lean_object* v___y_6853_, lean_object* v___y_6854_){
_start:
{
lean_object* v_res_6855_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__0(v___x_6840_, v_____do__lift_6841_, v___y_6842_, v___y_6843_, v___y_6844_, v___y_6845_, v___y_6846_, v___y_6847_, v___y_6848_, v___y_6849_, v___y_6850_, v___y_6851_, v___y_6852_, v___y_6853_);
v_res_6855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6855_, 0, _res.v0);
}
lean_dec(v___y_6853_);
lean_dec_ref(v___y_6852_);
lean_dec(v___y_6851_);
lean_dec_ref(v___y_6850_);
lean_dec(v___y_6849_);
lean_dec_ref(v___y_6848_);
lean_dec(v___y_6847_);
lean_dec_ref(v___y_6846_);
lean_dec(v___y_6845_);
lean_dec(v___y_6844_);
lean_dec(v___y_6843_);
lean_dec(v___y_6842_);
lean_dec_ref(v_____do__lift_6841_);
return v_res_6855_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_6862_; lean_object* v___x_6863_; 
v___x_6862_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__2));
v___x_6863_ = l_Lean_stringToMessageData(v___x_6862_);
return v___x_6863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg(lean_object* v___y_6864_, lean_object* v___y_6865_, lean_object* v___y_6866_, lean_object* v___y_6867_, lean_object* v___y_6868_, lean_object* v___y_6869_, lean_object* v___y_6870_, lean_object* v___y_6871_, lean_object* v___y_6872_, lean_object* v___y_6873_, lean_object* v___y_6874_, lean_object* v___y_6875_){
_start:
{
lean_object* v___y_6878_; lean_object* v_toCold_6886_; lean_object* v_inheritedTraceOptions_6887_; lean_object* v___x_6888_; lean_object* v___x_6889_; lean_object* v___x_6890_; lean_object* v___x_6891_; lean_object* v___f_6892_; lean_object* v___y_6893_; uint8_t v___y_6894_; 
v_toCold_6886_ = lean_ctor_get(v___y_6874_, 0);
v_inheritedTraceOptions_6887_ = lean_ctor_get(v_toCold_6886_, 11);
v___x_6888_ = lean_box(0);
v___x_6889_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__0));
v___x_6890_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_traceAssignment___closed__2));
v___x_6891_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_processVar___closed__3));
v___f_6892_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__1));
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__0(v___x_6891_, v_inheritedTraceOptions_6887_, v___y_6864_, v___y_6865_, v___y_6866_, v___y_6867_, v___y_6868_, v___y_6869_, v___y_6870_, v___y_6871_, v___y_6872_, v___y_6873_, v___y_6874_, v___y_6875_);
v___y_6893_ = _res.v0;
v___y_6894_ = _res.v1;
}
if (v___y_6894_ == 0)
{
uint8_t v___x_6895_; 
v___x_6895_ = lean_unbox(v___y_6893_);
lean_dec(v___y_6893_);
if (v___x_6895_ == 0)
{
lean_object* v___x_6896_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1(v___x_6888_, v___x_6890_, v___x_6889_, v___x_6891_, v___f_6892_, v___x_6888_, v___y_6864_, v___y_6865_, v___y_6866_, v___y_6867_, v___y_6868_, v___y_6869_, v___y_6870_, v___y_6871_, v___y_6872_, v___y_6873_, v___y_6874_, v___y_6875_);
v___x_6896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6896_, 0, _res.v0);
}
v___y_6878_ = v___x_6896_;
goto v___jp_6877_;
}
else
{
lean_object* v___x_6897_; lean_object* v___y_6898_; uint8_t v___y_6899_; 
v___x_6897_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Linear_DiseqCnstr_split_spec__2___redArg(v___x_6891_, v___x_6897_, v___y_6872_, v___y_6873_, v___y_6874_, v___y_6875_);
v___y_6898_ = _res.v0;
v___y_6899_ = _res.v1;
}
if (v___y_6899_ == 0)
{
lean_object* v___x_6900_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___lam__1(v___x_6888_, v___x_6890_, v___x_6889_, v___x_6891_, v___f_6892_, v___y_6898_, v___y_6864_, v___y_6865_, v___y_6866_, v___y_6867_, v___y_6868_, v___y_6869_, v___y_6870_, v___y_6871_, v___y_6872_, v___y_6873_, v___y_6874_, v___y_6875_);
v___x_6900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6900_, 0, _res.v0);
}
v___y_6878_ = v___x_6900_;
goto v___jp_6877_;
}
else
{
uint8_t v_tag_6901_; 
v_tag_6901_ = 1;
struct lean_results_1 _res = {v___y_6898_, v_tag_6901_};
return _res;
}
}
}
else
{
uint8_t v_tag_6902_; 
v_tag_6902_ = 1;
struct lean_results_1 _res = {v___y_6893_, v_tag_6902_};
return _res;
}
v___jp_6877_:
{
if (lean_ptr_tag(v___y_6878_) == 0)
{
lean_object* v_a_6879_; 
v_a_6879_ = lean_ctor_get(v___y_6878_, 0);
lean_inc(v_a_6879_);
lean_dec_ref_known(v___y_6878_, 1);
if (lean_obj_tag(v_a_6879_) == 0)
{
lean_object* v_a_6880_; uint8_t v_tag_6881_; 
v_a_6880_ = lean_ctor_get(v_a_6879_, 0);
lean_inc(v_a_6880_);
lean_dec_ref_known(v_a_6879_, 1);
v_tag_6881_ = 0;
struct lean_results_1 _res = {v_a_6880_, v_tag_6881_};
return _res;
}
else
{
lean_dec_ref_known(v_a_6879_, 1);
goto _start;
}
}
else
{
lean_object* v_a_6884_; uint8_t v_tag_6885_; 
v_a_6884_ = lean_ctor_get(v___y_6878_, 0);
lean_inc(v_a_6884_);
lean_dec_ref_known(v___y_6878_, 1);
v_tag_6885_ = 1;
struct lean_results_1 _res = {v_a_6884_, v_tag_6885_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg___boxed(lean_object* v___y_6903_, lean_object* v___y_6904_, lean_object* v___y_6905_, lean_object* v___y_6906_, lean_object* v___y_6907_, lean_object* v___y_6908_, lean_object* v___y_6909_, lean_object* v___y_6910_, lean_object* v___y_6911_, lean_object* v___y_6912_, lean_object* v___y_6913_, lean_object* v___y_6914_, lean_object* v___y_6915_){
_start:
{
lean_object* v_res_6916_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg(v___y_6903_, v___y_6904_, v___y_6905_, v___y_6906_, v___y_6907_, v___y_6908_, v___y_6909_, v___y_6910_, v___y_6911_, v___y_6912_, v___y_6913_, v___y_6914_);
v_res_6916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6916_, 0, _res.v0);
}
lean_dec(v___y_6914_);
lean_dec_ref(v___y_6913_);
lean_dec(v___y_6912_);
lean_dec_ref(v___y_6911_);
lean_dec(v___y_6910_);
lean_dec_ref(v___y_6909_);
lean_dec(v___y_6908_);
lean_dec_ref(v___y_6907_);
lean_dec(v___y_6906_);
lean_dec(v___y_6905_);
lean_dec(v___y_6904_);
lean_dec(v___y_6903_);
return v_res_6916_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain(lean_object* v_a_6917_, lean_object* v_a_6918_, lean_object* v_a_6919_, lean_object* v_a_6920_, lean_object* v_a_6921_, lean_object* v_a_6922_, lean_object* v_a_6923_, lean_object* v_a_6924_, lean_object* v_a_6925_, lean_object* v_a_6926_, lean_object* v_a_6927_, lean_object* v_a_6928_){
_start:
{
lean_object* v___x_6930_; lean_object* v___y_6931_; uint8_t v___y_6932_; 
v___x_6930_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg(v_a_6917_, v_a_6918_, v_a_6919_, v_a_6920_, v_a_6921_, v_a_6922_, v_a_6923_, v_a_6924_, v_a_6925_, v_a_6926_, v_a_6927_, v_a_6928_);
v___y_6931_ = _res.v0;
v___y_6932_ = _res.v1;
}
if (v___y_6932_ == 0)
{
lean_object* v_fst_6933_; 
v_fst_6933_ = lean_ctor_get(v___y_6931_, 0);
lean_inc(v_fst_6933_);
lean_dec(v___y_6931_);
if (!lean_is_scalar(v_fst_6933_))
{
lean_object* v_val_6935_; uint8_t v_tag_6936_; 
v_val_6935_ = lean_ctor_get(v_fst_6933_, 0);
lean_inc(v_val_6935_);
lean_dec_ref_known(v_fst_6933_, 1);
v_tag_6936_ = 0;
struct lean_results_1 _res = {v_val_6935_, v_tag_6936_};
return _res;
}
else
{
uint8_t v_tag_6934_; 
v_tag_6934_ = 0;
struct lean_results_1 _res = {v___x_6930_, v_tag_6934_};
return _res;
}
}
else
{
uint8_t v_tag_6937_; 
v_tag_6937_ = 1;
struct lean_results_1 _res = {v___y_6931_, v_tag_6937_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain___boxed(lean_object* v_a_6938_, lean_object* v_a_6939_, lean_object* v_a_6940_, lean_object* v_a_6941_, lean_object* v_a_6942_, lean_object* v_a_6943_, lean_object* v_a_6944_, lean_object* v_a_6945_, lean_object* v_a_6946_, lean_object* v_a_6947_, lean_object* v_a_6948_, lean_object* v_a_6949_, lean_object* v_a_6950_){
_start:
{
lean_object* v_res_6951_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain(v_a_6938_, v_a_6939_, v_a_6940_, v_a_6941_, v_a_6942_, v_a_6943_, v_a_6944_, v_a_6945_, v_a_6946_, v_a_6947_, v_a_6948_, v_a_6949_);
v_res_6951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6951_, 0, _res.v0);
}
lean_dec(v_a_6949_);
lean_dec_ref(v_a_6948_);
lean_dec(v_a_6947_);
lean_dec_ref(v_a_6946_);
lean_dec(v_a_6945_);
lean_dec_ref(v_a_6944_);
lean_dec(v_a_6943_);
lean_dec_ref(v_a_6942_);
lean_dec(v_a_6941_);
lean_dec(v_a_6940_);
lean_dec(v_a_6939_);
lean_dec(v_a_6938_);
return v_res_6951_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0(lean_object* v_inst_6952_, lean_object* v_a_6953_, lean_object* v___y_6954_, lean_object* v___y_6955_, lean_object* v___y_6956_, lean_object* v___y_6957_, lean_object* v___y_6958_, lean_object* v___y_6959_, lean_object* v___y_6960_, lean_object* v___y_6961_, lean_object* v___y_6962_, lean_object* v___y_6963_, lean_object* v___y_6964_, lean_object* v___y_6965_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___redArg(v___y_6954_, v___y_6955_, v___y_6956_, v___y_6957_, v___y_6958_, v___y_6959_, v___y_6960_, v___y_6961_, v___y_6962_, v___y_6963_, v___y_6964_, v___y_6965_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0___boxed(lean_object* v_inst_6969_, lean_object* v_a_6970_, lean_object* v___y_6971_, lean_object* v___y_6972_, lean_object* v___y_6973_, lean_object* v___y_6974_, lean_object* v___y_6975_, lean_object* v___y_6976_, lean_object* v___y_6977_, lean_object* v___y_6978_, lean_object* v___y_6979_, lean_object* v___y_6980_, lean_object* v___y_6981_, lean_object* v___y_6982_, lean_object* v___y_6983_){
_start:
{
lean_object* v_res_6984_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain_spec__0(v_inst_6969_, v_a_6970_, v___y_6971_, v___y_6972_, v___y_6973_, v___y_6974_, v___y_6975_, v___y_6976_, v___y_6977_, v___y_6978_, v___y_6979_, v___y_6980_, v___y_6981_, v___y_6982_);
v_res_6984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6984_, 0, _res.v0);
}
lean_dec(v___y_6982_);
lean_dec_ref(v___y_6981_);
lean_dec(v___y_6980_);
lean_dec_ref(v___y_6979_);
lean_dec(v___y_6978_);
lean_dec_ref(v___y_6977_);
lean_dec(v___y_6976_);
lean_dec_ref(v___y_6975_);
lean_dec(v___y_6974_);
lean_dec(v___y_6973_);
lean_dec(v___y_6972_);
lean_dec(v___y_6971_);
lean_dec_ref(v_a_6970_);
return v_res_6984_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__0(void){
_start:
{
lean_object* v___x_6985_; lean_object* v___x_6986_; lean_object* v___x_6987_; 
v___x_6985_ = lean_unsigned_to_nat(32u);
v___x_6986_ = lean_mk_empty_array_with_capacity(v___x_6985_);
v___x_6987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6987_, 0, v___x_6986_);
return v___x_6987_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__1(void){
_start:
{
size_t v___x_6988_; lean_object* v___x_6989_; lean_object* v___x_6990_; lean_object* v___x_6991_; lean_object* v___x_6992_; lean_object* v___x_6993_; 
v___x_6988_ = ((size_t)5ULL);
v___x_6989_ = lean_unsigned_to_nat(0u);
v___x_6990_ = lean_unsigned_to_nat(32u);
v___x_6991_ = lean_mk_empty_array_with_capacity(v___x_6990_);
v___x_6992_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__0);
v___x_6993_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_6993_, 0, v___x_6992_);
lean_ctor_set(v___x_6993_, 1, v___x_6991_);
lean_ctor_set(v___x_6993_, 2, v___x_6989_);
lean_ctor_set(v___x_6993_, 3, v___x_6989_);
lean_ctor_set_usize(v___x_6993_, 4, v___x_6988_);
return v___x_6993_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__2(void){
_start:
{
lean_object* v___x_6994_; lean_object* v___x_6995_; lean_object* v___x_6996_; 
v___x_6994_ = lean_box(1);
v___x_6995_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__1);
v___x_6996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6996_, 0, v___x_6995_);
lean_ctor_set(v___x_6996_, 1, v___x_6994_);
return v___x_6996_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment(lean_object* v_a_6997_, lean_object* v_a_6998_, lean_object* v_a_6999_, lean_object* v_a_7000_, lean_object* v_a_7001_, lean_object* v_a_7002_, lean_object* v_a_7003_, lean_object* v_a_7004_, lean_object* v_a_7005_, lean_object* v_a_7006_, lean_object* v_a_7007_){
_start:
{
lean_object* v___x_7009_; lean_object* v___x_7010_; lean_object* v___y_7011_; uint8_t v___y_7012_; 
v___x_7009_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___closed__2);
v___x_7010_ = lean_st_mk_ref(v___x_7009_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignmentMain(v___x_7010_, v_a_6997_, v_a_6998_, v_a_6999_, v_a_7000_, v_a_7001_, v_a_7002_, v_a_7003_, v_a_7004_, v_a_7005_, v_a_7006_, v_a_7007_);
v___y_7011_ = _res.v0;
v___y_7012_ = _res.v1;
}
if (v___y_7012_ == 0)
{
lean_object* v___y_7013_; uint8_t v___y_7014_; 
lean_dec(v___y_7011_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_resetDecisionStack___redArg(v___x_7010_, v_a_6997_, v_a_6998_);
v___y_7013_ = _res.v0;
v___y_7014_ = _res.v1;
}
if (v___y_7014_ == 0)
{
lean_object* v___x_7015_; uint8_t v_tag_7016_; 
v___x_7015_ = lean_st_ref_get(v___x_7010_);
lean_dec(v___x_7010_);
lean_dec(v___x_7015_);
v_tag_7016_ = 0;
struct lean_results_1 _res = {v___y_7013_, v_tag_7016_};
return _res;
}
else
{
lean_dec(v___x_7010_);
struct lean_results_1 _res = {v___y_7013_, v___y_7014_};
return _res;
}
}
else
{
lean_dec(v___x_7010_);
struct lean_results_1 _res = {v___y_7011_, v___y_7012_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment___boxed(lean_object* v_a_7017_, lean_object* v_a_7018_, lean_object* v_a_7019_, lean_object* v_a_7020_, lean_object* v_a_7021_, lean_object* v_a_7022_, lean_object* v_a_7023_, lean_object* v_a_7024_, lean_object* v_a_7025_, lean_object* v_a_7026_, lean_object* v_a_7027_, lean_object* v_a_7028_){
_start:
{
lean_object* v_res_7029_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment(v_a_7017_, v_a_7018_, v_a_7019_, v_a_7020_, v_a_7021_, v_a_7022_, v_a_7023_, v_a_7024_, v_a_7025_, v_a_7026_, v_a_7027_);
v_res_7029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7029_, 0, _res.v0);
}
lean_dec(v_a_7027_);
lean_dec_ref(v_a_7026_);
lean_dec(v_a_7025_);
lean_dec_ref(v_a_7024_);
lean_dec(v_a_7023_);
lean_dec_ref(v_a_7022_);
lean_dec(v_a_7021_);
lean_dec_ref(v_a_7020_);
lean_dec(v_a_7019_);
lean_dec(v_a_7018_);
lean_dec(v_a_7017_);
return v_res_7029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___redArg(lean_object* v_category_7030_, lean_object* v_opts_7031_, lean_object* v_act_7032_, lean_object* v_decl_7033_, lean_object* v___y_7034_, lean_object* v___y_7035_, lean_object* v___y_7036_, lean_object* v___y_7037_, lean_object* v___y_7038_, lean_object* v___y_7039_, lean_object* v___y_7040_, lean_object* v___y_7041_, lean_object* v___y_7042_, lean_object* v___y_7043_){
_start:
{
lean_object* v___x_7045_; 
lean_inc(v___y_7043_);
lean_inc_ref(v___y_7042_);
lean_inc(v___y_7041_);
lean_inc_ref(v___y_7040_);
lean_inc(v___y_7039_);
lean_inc_ref(v___y_7038_);
lean_inc(v___y_7037_);
lean_inc_ref(v___y_7036_);
lean_inc(v___y_7035_);
lean_inc(v___y_7034_);
v___x_7045_ = lean_apply_10(v_act_7032_, v___y_7034_, v___y_7035_, v___y_7036_, v___y_7037_, v___y_7038_, v___y_7039_, v___y_7040_, v___y_7041_, v___y_7042_, v___y_7043_);
return l_Lean_profileitIOUnsafe___redArg(v_category_7030_, v_opts_7031_, v___x_7045_, v_decl_7033_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___redArg___boxed(lean_object* v_category_7048_, lean_object* v_opts_7049_, lean_object* v_act_7050_, lean_object* v_decl_7051_, lean_object* v___y_7052_, lean_object* v___y_7053_, lean_object* v___y_7054_, lean_object* v___y_7055_, lean_object* v___y_7056_, lean_object* v___y_7057_, lean_object* v___y_7058_, lean_object* v___y_7059_, lean_object* v___y_7060_, lean_object* v___y_7061_, lean_object* v___y_7062_){
_start:
{
lean_object* v_res_7063_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___redArg(v_category_7048_, v_opts_7049_, v_act_7050_, v_decl_7051_, v___y_7052_, v___y_7053_, v___y_7054_, v___y_7055_, v___y_7056_, v___y_7057_, v___y_7058_, v___y_7059_, v___y_7060_, v___y_7061_);
v_res_7063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7063_, 0, _res.v0);
}
lean_dec(v___y_7061_);
lean_dec_ref(v___y_7060_);
lean_dec(v___y_7059_);
lean_dec_ref(v___y_7058_);
lean_dec(v___y_7057_);
lean_dec_ref(v___y_7056_);
lean_dec(v___y_7055_);
lean_dec_ref(v___y_7054_);
lean_dec(v___y_7053_);
lean_dec(v___y_7052_);
lean_dec_ref(v_opts_7049_);
lean_dec_ref(v_category_7048_);
return v_res_7063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1(lean_object* v_00_u03b1_7064_, lean_object* v_category_7065_, lean_object* v_opts_7066_, lean_object* v_act_7067_, lean_object* v_decl_7068_, lean_object* v___y_7069_, lean_object* v___y_7070_, lean_object* v___y_7071_, lean_object* v___y_7072_, lean_object* v___y_7073_, lean_object* v___y_7074_, lean_object* v___y_7075_, lean_object* v___y_7076_, lean_object* v___y_7077_, lean_object* v___y_7078_){
_start:
{
return l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___redArg(v_category_7065_, v_opts_7066_, v_act_7067_, v_decl_7068_, v___y_7069_, v___y_7070_, v___y_7071_, v___y_7072_, v___y_7073_, v___y_7074_, v___y_7075_, v___y_7076_, v___y_7077_, v___y_7078_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___boxed(lean_object* v_00_u03b1_7082_, lean_object* v_category_7083_, lean_object* v_opts_7084_, lean_object* v_act_7085_, lean_object* v_decl_7086_, lean_object* v___y_7087_, lean_object* v___y_7088_, lean_object* v___y_7089_, lean_object* v___y_7090_, lean_object* v___y_7091_, lean_object* v___y_7092_, lean_object* v___y_7093_, lean_object* v___y_7094_, lean_object* v___y_7095_, lean_object* v___y_7096_, lean_object* v___y_7097_){
_start:
{
lean_object* v_res_7098_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1(v_00_u03b1_7082_, v_category_7083_, v_opts_7084_, v_act_7085_, v_decl_7086_, v___y_7087_, v___y_7088_, v___y_7089_, v___y_7090_, v___y_7091_, v___y_7092_, v___y_7093_, v___y_7094_, v___y_7095_, v___y_7096_);
v_res_7098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7098_, 0, _res.v0);
}
lean_dec(v___y_7096_);
lean_dec_ref(v___y_7095_);
lean_dec(v___y_7094_);
lean_dec_ref(v___y_7093_);
lean_dec(v___y_7092_);
lean_dec_ref(v___y_7091_);
lean_dec(v___y_7090_);
lean_dec_ref(v___y_7089_);
lean_dec(v___y_7088_);
lean_dec(v___y_7087_);
lean_dec_ref(v_opts_7084_);
lean_dec_ref(v_category_7083_);
return v_res_7098_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___redArg(lean_object* v_upperBound_7099_, lean_object* v_a_7100_, lean_object* v_b_7101_, lean_object* v___y_7102_, lean_object* v___y_7103_, lean_object* v___y_7104_, lean_object* v___y_7105_, lean_object* v___y_7106_, lean_object* v___y_7107_, lean_object* v___y_7108_, lean_object* v___y_7109_, lean_object* v___y_7110_, lean_object* v___y_7111_){
_start:
{
uint8_t v___x_7113_; 
v___x_7113_ = lean_nat_dec_lt(v_a_7100_, v_upperBound_7099_);
if (v___x_7113_ == 0)
{
uint8_t v_tag_7114_; 
lean_dec(v_a_7100_);
v_tag_7114_ = 0;
struct lean_results_1 _res = {v_b_7101_, v_tag_7114_};
return _res;
}
else
{
lean_object* v_snd_7115_; lean_object* v___x_7117_; uint8_t v_isShared_7118_; uint8_t v_isSharedCheck_7153_; 
v_snd_7115_ = lean_ctor_get(v_b_7101_, 1);
v_isSharedCheck_7153_ = !lean_is_exclusive(v_b_7101_);
if (v_isSharedCheck_7153_ == 0)
{
lean_object* v_unused_7154_; 
v_unused_7154_ = lean_ctor_get(v_b_7101_, 0);
lean_dec(v_unused_7154_);
v___x_7117_ = v_b_7101_;
v_isShared_7118_ = v_isSharedCheck_7153_;
goto v_resetjp_7116_;
}
else
{
lean_inc(v_snd_7115_);
lean_dec(v_b_7101_);
v___x_7117_ = lean_box(0);
v_isShared_7118_ = v_isSharedCheck_7153_;
goto v_resetjp_7116_;
}
v_resetjp_7116_:
{
lean_object* v___x_7119_; uint8_t v___y_7121_; uint8_t v_a_7142_; uint8_t v___x_7145_; lean_object* v___y_7146_; uint8_t v___y_7147_; 
v___x_7119_ = lean_box(0);
v___x_7145_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasAssignment(v_a_7100_, v___y_7102_, v___y_7103_, v___y_7104_, v___y_7105_, v___y_7106_, v___y_7107_, v___y_7108_, v___y_7109_, v___y_7110_, v___y_7111_);
v___y_7146_ = _res.v0;
v___y_7147_ = _res.v1;
}
if (v___y_7147_ == 0)
{
uint8_t v___x_7148_; 
v___x_7148_ = lean_unbox(v___y_7146_);
lean_dec(v___y_7146_);
if (v___x_7148_ == 0)
{
lean_object* v___y_7149_; uint8_t v___y_7150_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Search_0__Lean_Meta_Grind_Arith_Linear_searchAssignment(v_a_7100_, v___y_7102_, v___y_7103_, v___y_7104_, v___y_7105_, v___y_7106_, v___y_7107_, v___y_7108_, v___y_7109_, v___y_7110_, v___y_7111_);
v___y_7149_ = _res.v0;
v___y_7150_ = _res.v1;
}
if (v___y_7150_ == 0)
{
lean_dec(v___y_7149_);
v_a_7142_ = v___x_7113_;
goto v___jp_7141_;
}
else
{
uint8_t v_tag_7151_; 
lean_del_object(v___x_7117_);
lean_dec(v_snd_7115_);
lean_dec(v_a_7100_);
v_tag_7151_ = 1;
struct lean_results_1 _res = {v___y_7149_, v_tag_7151_};
return _res;
}
}
else
{
v_a_7142_ = v___x_7145_;
goto v___jp_7141_;
}
}
else
{
uint8_t v_tag_7152_; 
lean_del_object(v___x_7117_);
lean_dec(v_snd_7115_);
lean_dec(v_a_7100_);
v_tag_7152_ = 1;
struct lean_results_1 _res = {v___y_7146_, v_tag_7152_};
return _res;
}
v___jp_7120_:
{
lean_object* v___y_7122_; uint8_t v___y_7123_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_7102_);
v___y_7122_ = _res.v0;
v___y_7123_ = _res.v1;
}
if (v___y_7123_ == 0)
{
uint8_t v___x_7124_; 
v___x_7124_ = lean_unbox(v___y_7122_);
lean_dec(v___y_7122_);
if (v___x_7124_ == 0)
{
lean_object* v___x_7125_; lean_object* v___x_7127_; 
v___x_7125_ = lean_box(v___y_7121_);
if (v_isShared_7118_ == 0)
{
lean_ctor_set(v___x_7117_, 1, v___x_7125_);
lean_ctor_set(v___x_7117_, 0, v___x_7119_);
v___x_7127_ = v___x_7117_;
goto v_reusejp_7126_;
}
else
{
lean_object* v_reuseFailAlloc_7132_; 
v_reuseFailAlloc_7132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7132_, 0, v___x_7119_);
lean_ctor_set(v_reuseFailAlloc_7132_, 1, v___x_7125_);
v___x_7127_ = v_reuseFailAlloc_7132_;
goto v_reusejp_7126_;
}
v_reusejp_7126_:
{
lean_object* v___x_7128_; lean_object* v___x_7129_; 
v___x_7128_ = lean_unsigned_to_nat(1u);
v___x_7129_ = lean_nat_add(v_a_7100_, v___x_7128_);
lean_dec(v_a_7100_);
v_a_7100_ = v___x_7129_;
v_b_7101_ = v___x_7127_;
goto _start;
}
}
else
{
lean_object* v___x_7133_; lean_object* v___x_7134_; lean_object* v___x_7135_; lean_object* v___x_7137_; 
lean_dec(v_a_7100_);
v___x_7133_ = lean_box(v___x_7113_);
v___x_7134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7134_, 0, v___x_7133_);
v___x_7135_ = lean_box(v___y_7121_);
if (v_isShared_7118_ == 0)
{
lean_ctor_set(v___x_7117_, 1, v___x_7135_);
lean_ctor_set(v___x_7117_, 0, v___x_7134_);
v___x_7137_ = v___x_7117_;
goto v_reusejp_7136_;
}
else
{
lean_object* v_reuseFailAlloc_7139_; 
v_reuseFailAlloc_7139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7139_, 0, v___x_7134_);
lean_ctor_set(v_reuseFailAlloc_7139_, 1, v___x_7135_);
v___x_7137_ = v_reuseFailAlloc_7139_;
goto v_reusejp_7136_;
}
v_reusejp_7136_:
{
uint8_t v_tag_7138_; 
v_tag_7138_ = 0;
struct lean_results_1 _res = {v___x_7137_, v_tag_7138_};
return _res;
}
}
}
else
{
uint8_t v_tag_7140_; 
lean_del_object(v___x_7117_);
lean_dec(v_a_7100_);
v_tag_7140_ = 1;
struct lean_results_1 _res = {v___y_7122_, v_tag_7140_};
return _res;
}
}
v___jp_7141_:
{
uint8_t v___x_7143_; 
v___x_7143_ = lean_unbox(v_snd_7115_);
if (v___x_7143_ == 0)
{
lean_dec(v_snd_7115_);
v___y_7121_ = v_a_7142_;
goto v___jp_7120_;
}
else
{
uint8_t v___x_7144_; 
v___x_7144_ = lean_unbox(v_snd_7115_);
lean_dec(v_snd_7115_);
v___y_7121_ = v___x_7144_;
goto v___jp_7120_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___redArg___boxed(lean_object* v_upperBound_7155_, lean_object* v_a_7156_, lean_object* v_b_7157_, lean_object* v___y_7158_, lean_object* v___y_7159_, lean_object* v___y_7160_, lean_object* v___y_7161_, lean_object* v___y_7162_, lean_object* v___y_7163_, lean_object* v___y_7164_, lean_object* v___y_7165_, lean_object* v___y_7166_, lean_object* v___y_7167_, lean_object* v___y_7168_){
_start:
{
lean_object* v_res_7169_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___redArg(v_upperBound_7155_, v_a_7156_, v_b_7157_, v___y_7158_, v___y_7159_, v___y_7160_, v___y_7161_, v___y_7162_, v___y_7163_, v___y_7164_, v___y_7165_, v___y_7166_, v___y_7167_);
v_res_7169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7169_, 0, _res.v0);
}
lean_dec(v___y_7167_);
lean_dec_ref(v___y_7166_);
lean_dec(v___y_7165_);
lean_dec_ref(v___y_7164_);
lean_dec(v___y_7163_);
lean_dec_ref(v___y_7162_);
lean_dec(v___y_7161_);
lean_dec_ref(v___y_7160_);
lean_dec(v___y_7159_);
lean_dec(v___y_7158_);
lean_dec(v_upperBound_7155_);
return v_res_7169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_check___lam__0(uint8_t v___x_7170_, lean_object* v___y_7171_, lean_object* v___y_7172_, lean_object* v___y_7173_, lean_object* v___y_7174_, lean_object* v___y_7175_, lean_object* v___y_7176_, lean_object* v___y_7177_, lean_object* v___y_7178_, lean_object* v___y_7179_, lean_object* v___y_7180_){
_start:
{
lean_object* v___y_7182_; uint8_t v___y_7183_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v___y_7171_, v___y_7179_);
v___y_7182_ = _res.v0;
v___y_7183_ = _res.v1;
}
if (v___y_7183_ == 0)
{
lean_object* v_structs_7184_; lean_object* v___x_7185_; lean_object* v___x_7186_; lean_object* v___x_7187_; lean_object* v___x_7188_; lean_object* v___x_7189_; lean_object* v___y_7190_; uint8_t v___y_7191_; 
v_structs_7184_ = lean_ctor_get(v___y_7182_, 0);
lean_inc_ref(v_structs_7184_);
lean_dec(v___y_7182_);
v___x_7185_ = lean_array_get_size(v_structs_7184_);
lean_dec_ref(v_structs_7184_);
v___x_7186_ = lean_unsigned_to_nat(0u);
v___x_7187_ = lean_box(0);
v___x_7188_ = lean_box(v___x_7170_);
v___x_7189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7189_, 0, v___x_7187_);
lean_ctor_set(v___x_7189_, 1, v___x_7188_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___redArg(v___x_7185_, v___x_7186_, v___x_7189_, v___y_7171_, v___y_7172_, v___y_7173_, v___y_7174_, v___y_7175_, v___y_7176_, v___y_7177_, v___y_7178_, v___y_7179_, v___y_7180_);
v___y_7190_ = _res.v0;
v___y_7191_ = _res.v1;
}
if (v___y_7191_ == 0)
{
lean_object* v_fst_7192_; 
v_fst_7192_ = lean_ctor_get(v___y_7190_, 0);
if (!lean_is_scalar(v_fst_7192_))
{
lean_object* v_val_7195_; uint8_t v_tag_7196_; 
lean_inc_ref(v_fst_7192_);
lean_dec(v___y_7190_);
v_val_7195_ = lean_ctor_get(v_fst_7192_, 0);
lean_inc(v_val_7195_);
lean_dec_ref_known(v_fst_7192_, 1);
v_tag_7196_ = 0;
struct lean_results_1 _res = {v_val_7195_, v_tag_7196_};
return _res;
}
else
{
lean_object* v_snd_7193_; uint8_t v_tag_7194_; 
v_snd_7193_ = lean_ctor_get(v___y_7190_, 1);
lean_inc(v_snd_7193_);
lean_dec(v___y_7190_);
v_tag_7194_ = 0;
struct lean_results_1 _res = {v_snd_7193_, v_tag_7194_};
return _res;
}
}
else
{
uint8_t v_tag_7197_; 
v_tag_7197_ = 1;
struct lean_results_1 _res = {v___y_7190_, v_tag_7197_};
return _res;
}
}
else
{
uint8_t v_tag_7198_; 
v_tag_7198_ = 1;
struct lean_results_1 _res = {v___y_7182_, v_tag_7198_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_check___lam__0___boxed(lean_object* v___x_7199_, lean_object* v___y_7200_, lean_object* v___y_7201_, lean_object* v___y_7202_, lean_object* v___y_7203_, lean_object* v___y_7204_, lean_object* v___y_7205_, lean_object* v___y_7206_, lean_object* v___y_7207_, lean_object* v___y_7208_, lean_object* v___y_7209_, lean_object* v___y_7210_){
_start:
{
uint8_t v___x_12613__boxed_7211_; lean_object* v_res_7212_; 
v___x_12613__boxed_7211_ = lean_unbox(v___x_7199_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_check___lam__0(v___x_12613__boxed_7211_, v___y_7200_, v___y_7201_, v___y_7202_, v___y_7203_, v___y_7204_, v___y_7205_, v___y_7206_, v___y_7207_, v___y_7208_, v___y_7209_);
v_res_7212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7212_, 0, _res.v0);
}
lean_dec(v___y_7209_);
lean_dec_ref(v___y_7208_);
lean_dec(v___y_7207_);
lean_dec_ref(v___y_7206_);
lean_dec(v___y_7205_);
lean_dec_ref(v___y_7204_);
lean_dec(v___y_7203_);
lean_dec_ref(v___y_7202_);
lean_dec(v___y_7201_);
lean_dec(v___y_7200_);
return v_res_7212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_check(lean_object* v_a_7217_, lean_object* v_a_7218_, lean_object* v_a_7219_, lean_object* v_a_7220_, lean_object* v_a_7221_, lean_object* v_a_7222_, lean_object* v_a_7223_, lean_object* v_a_7224_, lean_object* v_a_7225_, lean_object* v_a_7226_){
_start:
{
lean_object* v___x_7228_; lean_object* v___x_7229_; lean_object* v___f_7230_; lean_object* v___x_7231_; lean_object* v___y_7232_; uint8_t v___y_7233_; 
v___x_7228_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_7225_);
v___x_7229_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_check___closed__0));
v___f_7230_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_check___closed__1));
v___x_7231_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_Grind_Arith_Linear_check_spec__1___redArg(v___x_7229_, v___x_7228_, v___f_7230_, v___x_7231_, v_a_7217_, v_a_7218_, v_a_7219_, v_a_7220_, v_a_7221_, v_a_7222_, v_a_7223_, v_a_7224_, v_a_7225_, v_a_7226_);
v___y_7232_ = _res.v0;
v___y_7233_ = _res.v1;
}
lean_dec_ref(v___x_7228_);
struct lean_results_1 _res = {v___y_7232_, v___y_7233_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_check___boxed(lean_object* v_a_7234_, lean_object* v_a_7235_, lean_object* v_a_7236_, lean_object* v_a_7237_, lean_object* v_a_7238_, lean_object* v_a_7239_, lean_object* v_a_7240_, lean_object* v_a_7241_, lean_object* v_a_7242_, lean_object* v_a_7243_, lean_object* v_a_7244_){
_start:
{
lean_object* v_res_7245_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_check(v_a_7234_, v_a_7235_, v_a_7236_, v_a_7237_, v_a_7238_, v_a_7239_, v_a_7240_, v_a_7241_, v_a_7242_, v_a_7243_);
v_res_7245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7245_, 0, _res.v0);
}
lean_dec(v_a_7243_);
lean_dec_ref(v_a_7242_);
lean_dec(v_a_7241_);
lean_dec_ref(v_a_7240_);
lean_dec(v_a_7239_);
lean_dec_ref(v_a_7238_);
lean_dec(v_a_7237_);
lean_dec_ref(v_a_7236_);
lean_dec(v_a_7235_);
lean_dec(v_a_7234_);
return v_res_7245_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0(lean_object* v_upperBound_7246_, lean_object* v_inst_7247_, lean_object* v_R_7248_, lean_object* v_a_7249_, lean_object* v_b_7250_, lean_object* v_c_7251_, lean_object* v___y_7252_, lean_object* v___y_7253_, lean_object* v___y_7254_, lean_object* v___y_7255_, lean_object* v___y_7256_, lean_object* v___y_7257_, lean_object* v___y_7258_, lean_object* v___y_7259_, lean_object* v___y_7260_, lean_object* v___y_7261_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___redArg(v_upperBound_7246_, v_a_7249_, v_b_7250_, v___y_7252_, v___y_7253_, v___y_7254_, v___y_7255_, v___y_7256_, v___y_7257_, v___y_7258_, v___y_7259_, v___y_7260_, v___y_7261_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0___boxed(lean_object** _args){
lean_object* v_upperBound_7265_ = _args[0];
lean_object* v_inst_7266_ = _args[1];
lean_object* v_R_7267_ = _args[2];
lean_object* v_a_7268_ = _args[3];
lean_object* v_b_7269_ = _args[4];
lean_object* v_c_7270_ = _args[5];
lean_object* v___y_7271_ = _args[6];
lean_object* v___y_7272_ = _args[7];
lean_object* v___y_7273_ = _args[8];
lean_object* v___y_7274_ = _args[9];
lean_object* v___y_7275_ = _args[10];
lean_object* v___y_7276_ = _args[11];
lean_object* v___y_7277_ = _args[12];
lean_object* v___y_7278_ = _args[13];
lean_object* v___y_7279_ = _args[14];
lean_object* v___y_7280_ = _args[15];
lean_object* v___y_7281_ = _args[16];
_start:
{
lean_object* v_res_7282_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Grind_Arith_Linear_check_spec__0(v_upperBound_7265_, v_inst_7266_, v_R_7267_, v_a_7268_, v_b_7269_, v_c_7270_, v___y_7271_, v___y_7272_, v___y_7273_, v___y_7274_, v___y_7275_, v___y_7276_, v___y_7277_, v___y_7278_, v___y_7279_, v___y_7280_);
v_res_7282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7282_, 0, _res.v0);
}
lean_dec(v___y_7280_);
lean_dec_ref(v___y_7279_);
lean_dec(v___y_7278_);
lean_dec_ref(v___y_7277_);
lean_dec(v___y_7276_);
lean_dec_ref(v___y_7275_);
lean_dec(v___y_7274_);
lean_dec_ref(v___y_7273_);
lean_dec(v___y_7272_);
lean_dec(v___y_7271_);
lean_dec(v_upperBound_7265_);
return v_res_7282_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_SearchM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Search(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_SearchM(builtin);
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
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Search(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_SearchM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Search(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_SearchM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Search(builtin);
}
#ifdef __cplusplus
}
#endif
