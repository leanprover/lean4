// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.CommRing.SafePoly
// Imports: public import Lean.Meta.Tactic.Grind.Arith.CommRing.RingM public import Lean.Meta.Sym.Arith.Poly public import Lean.Meta.Sym.Arith.SafePoly import Init.Data.Nat.Internal.Linear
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
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Grind_CommRing_Mon_lcm(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Mon_div(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_gcd(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_combine(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Grind_CommRing_Mon_divides(lean_object*, lean_object*);
lean_object* lean_int_div(lean_object*, lean_object*);
lean_object* lean_int_mod(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM;
lean_object* l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_toPoly_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__7;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__9;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__10;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__12;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__13;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__15;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__16;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__18;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__19;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__21;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__22;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__24;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__25;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__29_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__31;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__32;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__33;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__34;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__35;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__36;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__37;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__38;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__40;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__41;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__42;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__43;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__44;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__45;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`grind` internal error, polynomial computation failed"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__47 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__47_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Expr_toPolyM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_mulConstM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_mulMonM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_mulM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_combineM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combineM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Poly_spolM_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_spolM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_spolM___closed__0;
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_spolM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_spolM___closed__1;
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_spolM___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_spolM___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_spolM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_spolM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Inv"};
static const lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__0_value;
static const lean_string_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inv"};
static const lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 68, 231, 210, 96, 163, 154, 19)}};
static const lean_ctor_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 31, 248, 222, 13, 64, 40, 141)}};
static const lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__2_value;
static const lean_string_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__3 = (const lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__3_value;
static const lean_string_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__4 = (const lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__5 = (const lean_object*)&l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_simpM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_simpM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_instMonadEIO___redArg();
return v___x_1_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__0);
v___x_3_ = l_StateRefT_x27_instMonad___redArg(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg(lean_object* v_x_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v___x_21_; lean_object* v_toApplicative_22_; lean_object* v_toFunctor_23_; lean_object* v_toSeq_24_; lean_object* v_toSeqLeft_25_; lean_object* v_toSeqRight_26_; lean_object* v___f_27_; lean_object* v___f_28_; lean_object* v___f_29_; lean_object* v___f_30_; lean_object* v___x_31_; lean_object* v___f_32_; lean_object* v___f_33_; lean_object* v___f_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v_toApplicative_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_92_; 
v___x_21_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1);
v_toApplicative_22_ = lean_ctor_get(v___x_21_, 0);
v_toFunctor_23_ = lean_ctor_get(v_toApplicative_22_, 0);
v_toSeq_24_ = lean_ctor_get(v_toApplicative_22_, 2);
v_toSeqLeft_25_ = lean_ctor_get(v_toApplicative_22_, 3);
v_toSeqRight_26_ = lean_ctor_get(v_toApplicative_22_, 4);
v___f_27_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__2));
v___f_28_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_23_, 2);
v___f_29_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_29_, 0, v_toFunctor_23_);
v___f_30_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_30_, 0, v_toFunctor_23_);
v___x_31_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_31_, 0, v___f_29_);
lean_ctor_set(v___x_31_, 1, v___f_30_);
lean_inc(v_toSeqRight_26_);
v___f_32_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_32_, 0, v_toSeqRight_26_);
lean_inc(v_toSeqLeft_25_);
v___f_33_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_33_, 0, v_toSeqLeft_25_);
lean_inc(v_toSeq_24_);
v___f_34_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_34_, 0, v_toSeq_24_);
v___x_35_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_35_, 0, v___x_31_);
lean_ctor_set(v___x_35_, 1, v___f_27_);
lean_ctor_set(v___x_35_, 2, v___f_34_);
lean_ctor_set(v___x_35_, 3, v___f_33_);
lean_ctor_set(v___x_35_, 4, v___f_32_);
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v___f_28_);
v___x_37_ = l_StateRefT_x27_instMonad___redArg(v___x_36_);
v_toApplicative_38_ = lean_ctor_get(v___x_37_, 0);
v_isSharedCheck_92_ = !lean_is_exclusive(v___x_37_);
if (v_isSharedCheck_92_ == 0)
{
lean_object* v_unused_93_; 
v_unused_93_ = lean_ctor_get(v___x_37_, 1);
lean_dec(v_unused_93_);
v___x_40_ = v___x_37_;
v_isShared_41_ = v_isSharedCheck_92_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_toApplicative_38_);
lean_dec(v___x_37_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_92_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v_toFunctor_42_; lean_object* v_toSeq_43_; lean_object* v_toSeqLeft_44_; lean_object* v_toSeqRight_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_90_; 
v_toFunctor_42_ = lean_ctor_get(v_toApplicative_38_, 0);
v_toSeq_43_ = lean_ctor_get(v_toApplicative_38_, 2);
v_toSeqLeft_44_ = lean_ctor_get(v_toApplicative_38_, 3);
v_toSeqRight_45_ = lean_ctor_get(v_toApplicative_38_, 4);
v_isSharedCheck_90_ = !lean_is_exclusive(v_toApplicative_38_);
if (v_isSharedCheck_90_ == 0)
{
lean_object* v_unused_91_; 
v_unused_91_ = lean_ctor_get(v_toApplicative_38_, 1);
lean_dec(v_unused_91_);
v___x_47_ = v_toApplicative_38_;
v_isShared_48_ = v_isSharedCheck_90_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_toSeqRight_45_);
lean_inc(v_toSeqLeft_44_);
lean_inc(v_toSeq_43_);
lean_inc(v_toFunctor_42_);
lean_dec(v_toApplicative_38_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_90_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v___f_49_; lean_object* v___f_50_; lean_object* v___f_51_; lean_object* v___f_52_; lean_object* v___x_53_; lean_object* v___f_54_; lean_object* v___f_55_; lean_object* v___f_56_; lean_object* v___x_58_; 
v___f_49_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__4));
v___f_50_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__5));
lean_inc_ref(v_toFunctor_42_);
v___f_51_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_51_, 0, v_toFunctor_42_);
v___f_52_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_52_, 0, v_toFunctor_42_);
v___x_53_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_53_, 0, v___f_51_);
lean_ctor_set(v___x_53_, 1, v___f_52_);
v___f_54_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_54_, 0, v_toSeqRight_45_);
v___f_55_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_55_, 0, v_toSeqLeft_44_);
v___f_56_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_56_, 0, v_toSeq_43_);
if (v_isShared_48_ == 0)
{
lean_ctor_set(v___x_47_, 4, v___f_54_);
lean_ctor_set(v___x_47_, 3, v___f_55_);
lean_ctor_set(v___x_47_, 2, v___f_56_);
lean_ctor_set(v___x_47_, 1, v___f_49_);
lean_ctor_set(v___x_47_, 0, v___x_53_);
v___x_58_ = v___x_47_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v___x_53_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v___f_49_);
lean_ctor_set(v_reuseFailAlloc_89_, 2, v___f_56_);
lean_ctor_set(v_reuseFailAlloc_89_, 3, v___f_55_);
lean_ctor_set(v_reuseFailAlloc_89_, 4, v___f_54_);
v___x_58_ = v_reuseFailAlloc_89_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_60_; 
if (v_isShared_41_ == 0)
{
lean_ctor_set(v___x_40_, 1, v___f_50_);
lean_ctor_set(v___x_40_, 0, v___x_58_);
v___x_60_ = v___x_40_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_58_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v___f_50_);
v___x_60_ = v_reuseFailAlloc_88_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v_toApplicative_69_; lean_object* v_toBind_70_; lean_object* v_getCommRing_71_; lean_object* v_modifyCommRing_72_; lean_object* v_toPure_73_; lean_object* v___f_74_; lean_object* v___f_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_656__overap_78_; lean_object* v___x_79_; 
v___x_61_ = l_StateRefT_x27_instMonad___redArg(v___x_60_);
v___x_62_ = l_ReaderT_instMonad___redArg(v___x_61_);
v___x_63_ = l_StateRefT_x27_instMonad___redArg(v___x_62_);
v___x_64_ = l_ReaderT_instMonad___redArg(v___x_63_);
v___x_65_ = l_ReaderT_instMonad___redArg(v___x_64_);
v___x_66_ = l_StateRefT_x27_instMonad___redArg(v___x_65_);
v___x_67_ = l_ReaderT_instMonad___redArg(v___x_66_);
v___x_68_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM;
v_toApplicative_69_ = lean_ctor_get(v___x_67_, 0);
v_toBind_70_ = lean_ctor_get(v___x_67_, 1);
v_getCommRing_71_ = lean_ctor_get(v___x_68_, 0);
v_modifyCommRing_72_ = lean_ctor_get(v___x_68_, 1);
v_toPure_73_ = lean_ctor_get(v_toApplicative_69_, 1);
lean_inc(v_modifyCommRing_72_);
v___f_74_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__1), 2, 1);
lean_closure_set(v___f_74_, 0, v_modifyCommRing_72_);
lean_inc(v_toPure_73_);
v___f_75_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__2), 2, 1);
lean_closure_set(v___f_75_, 0, v_toPure_73_);
lean_inc(v_toBind_70_);
lean_inc(v_getCommRing_71_);
v___x_76_ = lean_apply_4(v_toBind_70_, lean_box(0), lean_box(0), v_getCommRing_71_, v___f_75_);
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v___f_74_);
v___x_656__overap_78_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v___x_67_, v___x_77_);
lean_inc(v_a_19_);
lean_inc_ref(v_a_18_);
lean_inc(v_a_17_);
lean_inc_ref(v_a_16_);
lean_inc(v_a_15_);
lean_inc_ref(v_a_14_);
lean_inc(v_a_13_);
lean_inc_ref(v_a_12_);
lean_inc(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
v___x_79_ = lean_apply_12(v___x_656__overap_78_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_, lean_box(0));
if (lean_obj_tag(v___x_79_) == 0)
{
lean_object* v_a_80_; uint8_t v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v_a_80_ = lean_ctor_get(v___x_79_, 0);
lean_inc(v_a_80_);
lean_dec_ref_known(v___x_79_, 1);
v___x_81_ = 0;
v___x_82_ = 1;
v___x_83_ = lean_box(0);
v___x_84_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_84_, 0, v_a_80_);
lean_ctor_set(v___x_84_, 1, v___x_83_);
lean_ctor_set(v___x_84_, 2, v___x_83_);
lean_ctor_set_uint8(v___x_84_, sizeof(void*)*3, v___x_81_);
lean_ctor_set_uint8(v___x_84_, sizeof(void*)*3 + 1, v___x_82_);
lean_inc(v_a_19_);
lean_inc_ref(v_a_18_);
lean_inc(v_a_17_);
lean_inc_ref(v_a_16_);
lean_inc(v_a_15_);
lean_inc_ref(v_a_14_);
v___x_85_ = lean_apply_8(v_x_8_, v___x_84_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_85_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_85_);
lean_dec_ref(v___x_85_);
return _res;
}
else
{
lean_object* v_a_86_; uint8_t v_tag_87_; 
lean_dec_ref(v_x_8_);
v_a_86_ = lean_ctor_get(v___x_79_, 0);
lean_inc(v_a_86_);
lean_dec_ref_known(v___x_79_, 1);
v_tag_87_ = 1;
struct lean_results_1 _res = {v_a_86_, v_tag_87_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___boxed(lean_object* v_x_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg(v_x_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly(lean_object* v_00_u03b1_108_, lean_object* v_x_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___x_122_; lean_object* v_toApplicative_123_; lean_object* v_toFunctor_124_; lean_object* v_toSeq_125_; lean_object* v_toSeqLeft_126_; lean_object* v_toSeqRight_127_; lean_object* v___f_128_; lean_object* v___f_129_; lean_object* v___f_130_; lean_object* v___f_131_; lean_object* v___x_132_; lean_object* v___f_133_; lean_object* v___f_134_; lean_object* v___f_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v_toApplicative_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_193_; 
v___x_122_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1);
v_toApplicative_123_ = lean_ctor_get(v___x_122_, 0);
v_toFunctor_124_ = lean_ctor_get(v_toApplicative_123_, 0);
v_toSeq_125_ = lean_ctor_get(v_toApplicative_123_, 2);
v_toSeqLeft_126_ = lean_ctor_get(v_toApplicative_123_, 3);
v_toSeqRight_127_ = lean_ctor_get(v_toApplicative_123_, 4);
v___f_128_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__2));
v___f_129_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_124_, 2);
v___f_130_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_130_, 0, v_toFunctor_124_);
v___f_131_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_131_, 0, v_toFunctor_124_);
v___x_132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_132_, 0, v___f_130_);
lean_ctor_set(v___x_132_, 1, v___f_131_);
lean_inc(v_toSeqRight_127_);
v___f_133_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_133_, 0, v_toSeqRight_127_);
lean_inc(v_toSeqLeft_126_);
v___f_134_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_134_, 0, v_toSeqLeft_126_);
lean_inc(v_toSeq_125_);
v___f_135_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_135_, 0, v_toSeq_125_);
v___x_136_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_136_, 0, v___x_132_);
lean_ctor_set(v___x_136_, 1, v___f_128_);
lean_ctor_set(v___x_136_, 2, v___f_135_);
lean_ctor_set(v___x_136_, 3, v___f_134_);
lean_ctor_set(v___x_136_, 4, v___f_133_);
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v___f_129_);
v___x_138_ = l_StateRefT_x27_instMonad___redArg(v___x_137_);
v_toApplicative_139_ = lean_ctor_get(v___x_138_, 0);
v_isSharedCheck_193_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_193_ == 0)
{
lean_object* v_unused_194_; 
v_unused_194_ = lean_ctor_get(v___x_138_, 1);
lean_dec(v_unused_194_);
v___x_141_ = v___x_138_;
v_isShared_142_ = v_isSharedCheck_193_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_toApplicative_139_);
lean_dec(v___x_138_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_193_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v_toFunctor_143_; lean_object* v_toSeq_144_; lean_object* v_toSeqLeft_145_; lean_object* v_toSeqRight_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_191_; 
v_toFunctor_143_ = lean_ctor_get(v_toApplicative_139_, 0);
v_toSeq_144_ = lean_ctor_get(v_toApplicative_139_, 2);
v_toSeqLeft_145_ = lean_ctor_get(v_toApplicative_139_, 3);
v_toSeqRight_146_ = lean_ctor_get(v_toApplicative_139_, 4);
v_isSharedCheck_191_ = !lean_is_exclusive(v_toApplicative_139_);
if (v_isSharedCheck_191_ == 0)
{
lean_object* v_unused_192_; 
v_unused_192_ = lean_ctor_get(v_toApplicative_139_, 1);
lean_dec(v_unused_192_);
v___x_148_ = v_toApplicative_139_;
v_isShared_149_ = v_isSharedCheck_191_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_toSeqRight_146_);
lean_inc(v_toSeqLeft_145_);
lean_inc(v_toSeq_144_);
lean_inc(v_toFunctor_143_);
lean_dec(v_toApplicative_139_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_191_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___f_150_; lean_object* v___f_151_; lean_object* v___f_152_; lean_object* v___f_153_; lean_object* v___x_154_; lean_object* v___f_155_; lean_object* v___f_156_; lean_object* v___f_157_; lean_object* v___x_159_; 
v___f_150_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__4));
v___f_151_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__5));
lean_inc_ref(v_toFunctor_143_);
v___f_152_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_152_, 0, v_toFunctor_143_);
v___f_153_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_153_, 0, v_toFunctor_143_);
v___x_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_154_, 0, v___f_152_);
lean_ctor_set(v___x_154_, 1, v___f_153_);
v___f_155_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_155_, 0, v_toSeqRight_146_);
v___f_156_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_156_, 0, v_toSeqLeft_145_);
v___f_157_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_157_, 0, v_toSeq_144_);
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 4, v___f_155_);
lean_ctor_set(v___x_148_, 3, v___f_156_);
lean_ctor_set(v___x_148_, 2, v___f_157_);
lean_ctor_set(v___x_148_, 1, v___f_150_);
lean_ctor_set(v___x_148_, 0, v___x_154_);
v___x_159_ = v___x_148_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_154_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v___f_150_);
lean_ctor_set(v_reuseFailAlloc_190_, 2, v___f_157_);
lean_ctor_set(v_reuseFailAlloc_190_, 3, v___f_156_);
lean_ctor_set(v_reuseFailAlloc_190_, 4, v___f_155_);
v___x_159_ = v_reuseFailAlloc_190_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
lean_object* v___x_161_; 
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 1, v___f_151_);
lean_ctor_set(v___x_141_, 0, v___x_159_);
v___x_161_ = v___x_141_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_159_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v___f_151_);
v___x_161_ = v_reuseFailAlloc_189_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v_toApplicative_170_; lean_object* v_toBind_171_; lean_object* v_getCommRing_172_; lean_object* v_modifyCommRing_173_; lean_object* v_toPure_174_; lean_object* v___f_175_; lean_object* v___f_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_695__overap_179_; lean_object* v___x_180_; 
v___x_162_ = l_StateRefT_x27_instMonad___redArg(v___x_161_);
v___x_163_ = l_ReaderT_instMonad___redArg(v___x_162_);
v___x_164_ = l_StateRefT_x27_instMonad___redArg(v___x_163_);
v___x_165_ = l_ReaderT_instMonad___redArg(v___x_164_);
v___x_166_ = l_ReaderT_instMonad___redArg(v___x_165_);
v___x_167_ = l_StateRefT_x27_instMonad___redArg(v___x_166_);
v___x_168_ = l_ReaderT_instMonad___redArg(v___x_167_);
v___x_169_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM;
v_toApplicative_170_ = lean_ctor_get(v___x_168_, 0);
v_toBind_171_ = lean_ctor_get(v___x_168_, 1);
v_getCommRing_172_ = lean_ctor_get(v___x_169_, 0);
v_modifyCommRing_173_ = lean_ctor_get(v___x_169_, 1);
v_toPure_174_ = lean_ctor_get(v_toApplicative_170_, 1);
lean_inc(v_modifyCommRing_173_);
v___f_175_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__1), 2, 1);
lean_closure_set(v___f_175_, 0, v_modifyCommRing_173_);
lean_inc(v_toPure_174_);
v___f_176_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__2), 2, 1);
lean_closure_set(v___f_176_, 0, v_toPure_174_);
lean_inc(v_toBind_171_);
lean_inc(v_getCommRing_172_);
v___x_177_ = lean_apply_4(v_toBind_171_, lean_box(0), lean_box(0), v_getCommRing_172_, v___f_176_);
v___x_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
lean_ctor_set(v___x_178_, 1, v___f_175_);
v___x_695__overap_179_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v___x_168_, v___x_178_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
lean_inc(v_a_116_);
lean_inc_ref(v_a_115_);
lean_inc(v_a_114_);
lean_inc_ref(v_a_113_);
lean_inc(v_a_112_);
lean_inc(v_a_111_);
lean_inc_ref(v_a_110_);
v___x_180_ = lean_apply_12(v___x_695__overap_179_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, lean_box(0));
if (lean_obj_tag(v___x_180_) == 0)
{
lean_object* v_a_181_; uint8_t v___x_182_; uint8_t v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_a_181_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_a_181_);
lean_dec_ref_known(v___x_180_, 1);
v___x_182_ = 0;
v___x_183_ = 1;
v___x_184_ = lean_box(0);
v___x_185_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_185_, 0, v_a_181_);
lean_ctor_set(v___x_185_, 1, v___x_184_);
lean_ctor_set(v___x_185_, 2, v___x_184_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*3, v___x_182_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*3 + 1, v___x_183_);
lean_inc(v_a_120_);
lean_inc_ref(v_a_119_);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
lean_inc(v_a_116_);
lean_inc_ref(v_a_115_);
v___x_186_ = lean_apply_8(v_x_109_, v___x_185_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_186_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_186_);
lean_dec_ref(v___x_186_);
return _res;
}
else
{
lean_object* v_a_187_; uint8_t v_tag_188_; 
lean_dec_ref(v_x_109_);
v_a_187_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_a_187_);
lean_dec_ref_known(v___x_180_, 1);
v_tag_188_ = 1;
struct lean_results_1 _res = {v_a_187_, v_tag_188_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___boxed(lean_object* v_00_u03b1_195_, lean_object* v_x_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_){
_start:
{
lean_object* v_res_209_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly(v_00_u03b1_195_, v_x_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec(v_a_207_);
lean_dec_ref(v_a_206_);
lean_dec(v_a_205_);
lean_dec_ref(v_a_204_);
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
lean_dec(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
return v_res_209_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__0(void){
_start:
{
lean_object* v___x_210_; lean_object* v___f_211_; 
v___x_210_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_211_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_211_, 0, v___x_210_);
return v___f_211_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_212_; lean_object* v___f_213_; 
v___x_212_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_213_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_213_, 0, v___x_212_);
return v___f_213_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2(void){
_start:
{
lean_object* v___f_214_; lean_object* v___f_215_; lean_object* v___x_216_; 
v___f_214_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__1);
v___f_215_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__0);
v___x_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_216_, 0, v___f_215_);
lean_ctor_set(v___x_216_, 1, v___f_214_);
return v___x_216_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_217_; lean_object* v___f_218_; 
v___x_217_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2);
v___f_218_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_218_, 0, v___x_217_);
return v___f_218_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__4(void){
_start:
{
lean_object* v___x_219_; lean_object* v___f_220_; 
v___x_219_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__2);
v___f_220_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_220_, 0, v___x_219_);
return v___f_220_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5(void){
_start:
{
lean_object* v___f_221_; lean_object* v___f_222_; lean_object* v___x_223_; 
v___f_221_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__4);
v___f_222_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__3);
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v___f_222_);
lean_ctor_set(v___x_223_, 1, v___f_221_);
return v___x_223_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__6(void){
_start:
{
lean_object* v___x_224_; lean_object* v___f_225_; 
v___x_224_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5);
v___f_225_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_225_, 0, v___x_224_);
return v___f_225_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__7(void){
_start:
{
lean_object* v___x_226_; lean_object* v___f_227_; 
v___x_226_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__5);
v___f_227_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_227_, 0, v___x_226_);
return v___f_227_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8(void){
_start:
{
lean_object* v___f_228_; lean_object* v___f_229_; lean_object* v___x_230_; 
v___f_228_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__7);
v___f_229_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__6, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__6);
v___x_230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_230_, 0, v___f_229_);
lean_ctor_set(v___x_230_, 1, v___f_228_);
return v___x_230_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__9(void){
_start:
{
lean_object* v___x_231_; lean_object* v___f_232_; 
v___x_231_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8);
v___f_232_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_232_, 0, v___x_231_);
return v___f_232_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__10(void){
_start:
{
lean_object* v___x_233_; lean_object* v___f_234_; 
v___x_233_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__8);
v___f_234_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_234_, 0, v___x_233_);
return v___f_234_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11(void){
_start:
{
lean_object* v___f_235_; lean_object* v___f_236_; lean_object* v___x_237_; 
v___f_235_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__10, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__10);
v___f_236_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__9, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__9);
v___x_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_237_, 0, v___f_236_);
lean_ctor_set(v___x_237_, 1, v___f_235_);
return v___x_237_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__12(void){
_start:
{
lean_object* v___x_238_; lean_object* v___f_239_; 
v___x_238_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11);
v___f_239_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_239_, 0, v___x_238_);
return v___f_239_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__13(void){
_start:
{
lean_object* v___x_240_; lean_object* v___f_241_; 
v___x_240_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__11);
v___f_241_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_241_, 0, v___x_240_);
return v___f_241_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14(void){
_start:
{
lean_object* v___f_242_; lean_object* v___f_243_; lean_object* v___x_244_; 
v___f_242_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__13, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__13_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__13);
v___f_243_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__12, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__12);
v___x_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_244_, 0, v___f_243_);
lean_ctor_set(v___x_244_, 1, v___f_242_);
return v___x_244_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__15(void){
_start:
{
lean_object* v___x_245_; lean_object* v___f_246_; 
v___x_245_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14);
v___f_246_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_246_, 0, v___x_245_);
return v___f_246_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__16(void){
_start:
{
lean_object* v___x_247_; lean_object* v___f_248_; 
v___x_247_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__14);
v___f_248_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_248_, 0, v___x_247_);
return v___f_248_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17(void){
_start:
{
lean_object* v___f_249_; lean_object* v___f_250_; lean_object* v___x_251_; 
v___f_249_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__16, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__16);
v___f_250_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__15, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__15);
v___x_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_251_, 0, v___f_250_);
lean_ctor_set(v___x_251_, 1, v___f_249_);
return v___x_251_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__18(void){
_start:
{
lean_object* v___x_252_; lean_object* v___f_253_; 
v___x_252_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17);
v___f_253_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_253_, 0, v___x_252_);
return v___f_253_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__19(void){
_start:
{
lean_object* v___x_254_; lean_object* v___f_255_; 
v___x_254_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__17);
v___f_255_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_255_, 0, v___x_254_);
return v___f_255_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20(void){
_start:
{
lean_object* v___f_256_; lean_object* v___f_257_; lean_object* v___x_258_; 
v___f_256_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__19, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__19_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__19);
v___f_257_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__18, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__18_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__18);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v___f_257_);
lean_ctor_set(v___x_258_, 1, v___f_256_);
return v___x_258_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__21(void){
_start:
{
lean_object* v___x_259_; lean_object* v___f_260_; 
v___x_259_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20);
v___f_260_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_260_, 0, v___x_259_);
return v___f_260_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__22(void){
_start:
{
lean_object* v___x_261_; lean_object* v___f_262_; 
v___x_261_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__20);
v___f_262_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_262_, 0, v___x_261_);
return v___f_262_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23(void){
_start:
{
lean_object* v___f_263_; lean_object* v___f_264_; lean_object* v___x_265_; 
v___f_263_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__22, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__22_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__22);
v___f_264_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__21, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__21_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__21);
v___x_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_265_, 0, v___f_264_);
lean_ctor_set(v___x_265_, 1, v___f_263_);
return v___x_265_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__24(void){
_start:
{
lean_object* v___x_266_; lean_object* v___f_267_; 
v___x_266_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23);
v___f_267_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_267_, 0, v___x_266_);
return v___f_267_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__25(void){
_start:
{
lean_object* v___x_268_; lean_object* v___f_269_; 
v___x_268_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__23);
v___f_269_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_269_, 0, v___x_268_);
return v___f_269_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26(void){
_start:
{
lean_object* v___f_270_; lean_object* v___f_271_; lean_object* v___x_272_; 
v___f_270_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__25, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__25_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__25);
v___f_271_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__24, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__24_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__24);
v___x_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_272_, 0, v___f_271_);
lean_ctor_set(v___x_272_, 1, v___f_270_);
return v___x_272_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__31(void){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_277_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_278_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30));
v___x_279_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__29));
v___x_280_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_279_, v___x_278_, v___x_277_);
return v___x_280_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__32(void){
_start:
{
lean_object* v___x_281_; lean_object* v___f_282_; lean_object* v___f_283_; lean_object* v___x_284_; 
v___x_281_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__31, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__31_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__31);
v___f_282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_283_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27));
v___x_284_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_283_, v___f_282_, v___x_281_);
return v___x_284_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__33(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_285_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__32, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__32_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__32);
v___x_286_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30));
v___x_287_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__29));
v___x_288_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_287_, v___x_286_, v___x_285_);
return v___x_288_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__34(void){
_start:
{
lean_object* v___x_289_; lean_object* v___f_290_; lean_object* v___f_291_; lean_object* v___x_292_; 
v___x_289_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__33, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__33_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__33);
v___f_290_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_291_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27));
v___x_292_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_291_, v___f_290_, v___x_289_);
return v___x_292_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__35(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_293_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__34, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__34_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__34);
v___x_294_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30));
v___x_295_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__29));
v___x_296_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_295_, v___x_294_, v___x_293_);
return v___x_296_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__36(void){
_start:
{
lean_object* v___x_297_; lean_object* v___f_298_; lean_object* v___f_299_; lean_object* v___x_300_; 
v___x_297_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__35, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__35_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__35);
v___f_298_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_299_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27));
v___x_300_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_299_, v___f_298_, v___x_297_);
return v___x_300_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__37(void){
_start:
{
lean_object* v___x_301_; lean_object* v___f_302_; lean_object* v___f_303_; lean_object* v___x_304_; 
v___x_301_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__36, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__36_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__36);
v___f_302_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_303_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27));
v___x_304_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_303_, v___f_302_, v___x_301_);
return v___x_304_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__38(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_305_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__37, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__37_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__37);
v___x_306_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30));
v___x_307_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__29));
v___x_308_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_307_, v___x_306_, v___x_305_);
return v___x_308_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39(void){
_start:
{
lean_object* v___x_309_; lean_object* v___f_310_; lean_object* v___f_311_; lean_object* v___x_312_; 
v___x_309_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__38, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__38_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__38);
v___f_310_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_311_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__27));
v___x_312_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_311_, v___f_310_, v___x_309_);
return v___x_312_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__40(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___f_315_; 
v___x_313_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30));
v___x_314_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_315_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_315_, 0, v___x_314_);
lean_closure_set(v___f_315_, 1, v___x_313_);
return v___f_315_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__41(void){
_start:
{
lean_object* v___f_316_; lean_object* v___f_317_; lean_object* v___f_318_; 
v___f_316_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_317_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__40, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__40_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__40);
v___f_318_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_318_, 0, v___f_317_);
lean_closure_set(v___f_318_, 1, v___f_316_);
return v___f_318_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__42(void){
_start:
{
lean_object* v___x_319_; lean_object* v___f_320_; lean_object* v___f_321_; 
v___x_319_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30));
v___f_320_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__41, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__41_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__41);
v___f_321_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_321_, 0, v___f_320_);
lean_closure_set(v___f_321_, 1, v___x_319_);
return v___f_321_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__43(void){
_start:
{
lean_object* v___f_322_; lean_object* v___f_323_; lean_object* v___f_324_; 
v___f_322_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_323_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__42, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__42_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__42);
v___f_324_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_324_, 0, v___f_323_);
lean_closure_set(v___f_324_, 1, v___f_322_);
return v___f_324_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__44(void){
_start:
{
lean_object* v___f_325_; lean_object* v___f_326_; lean_object* v___f_327_; 
v___f_325_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_326_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__43, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__43_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__43);
v___f_327_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_327_, 0, v___f_326_);
lean_closure_set(v___f_327_, 1, v___f_325_);
return v___f_327_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__45(void){
_start:
{
lean_object* v___x_328_; lean_object* v___f_329_; lean_object* v___f_330_; 
v___x_328_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__30));
v___f_329_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__44, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__44_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__44);
v___f_330_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_330_, 0, v___f_329_);
lean_closure_set(v___f_330_, 1, v___x_328_);
return v___f_330_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46(void){
_start:
{
lean_object* v___f_331_; lean_object* v___f_332_; lean_object* v___f_333_; 
v___f_331_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__28));
v___f_332_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__45, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__45_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__45);
v___f_333_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_333_, 0, v___f_332_);
lean_closure_set(v___f_333_, 1, v___f_331_);
return v___f_333_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_335_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__47));
v___x_336_ = l_Lean_stringToMessageData(v___x_335_);
return v___x_336_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg(lean_object* v_x_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
lean_object* v___x_350_; lean_object* v_toApplicative_351_; lean_object* v_toFunctor_352_; lean_object* v_toSeq_353_; lean_object* v_toSeqLeft_354_; lean_object* v_toSeqRight_355_; lean_object* v___f_356_; lean_object* v___f_357_; lean_object* v___f_358_; lean_object* v___f_359_; lean_object* v___x_360_; lean_object* v___f_361_; lean_object* v___f_362_; lean_object* v___f_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v_toApplicative_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_435_; 
v___x_350_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1);
v_toApplicative_351_ = lean_ctor_get(v___x_350_, 0);
v_toFunctor_352_ = lean_ctor_get(v_toApplicative_351_, 0);
v_toSeq_353_ = lean_ctor_get(v_toApplicative_351_, 2);
v_toSeqLeft_354_ = lean_ctor_get(v_toApplicative_351_, 3);
v_toSeqRight_355_ = lean_ctor_get(v_toApplicative_351_, 4);
v___f_356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__2));
v___f_357_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_352_, 2);
v___f_358_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_358_, 0, v_toFunctor_352_);
v___f_359_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_359_, 0, v_toFunctor_352_);
v___x_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_360_, 0, v___f_358_);
lean_ctor_set(v___x_360_, 1, v___f_359_);
lean_inc(v_toSeqRight_355_);
v___f_361_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_361_, 0, v_toSeqRight_355_);
lean_inc(v_toSeqLeft_354_);
v___f_362_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_362_, 0, v_toSeqLeft_354_);
lean_inc(v_toSeq_353_);
v___f_363_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_363_, 0, v_toSeq_353_);
v___x_364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_364_, 0, v___x_360_);
lean_ctor_set(v___x_364_, 1, v___f_356_);
lean_ctor_set(v___x_364_, 2, v___f_363_);
lean_ctor_set(v___x_364_, 3, v___f_362_);
lean_ctor_set(v___x_364_, 4, v___f_361_);
v___x_365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
lean_ctor_set(v___x_365_, 1, v___f_357_);
v___x_366_ = l_StateRefT_x27_instMonad___redArg(v___x_365_);
v_toApplicative_367_ = lean_ctor_get(v___x_366_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_366_);
if (v_isSharedCheck_435_ == 0)
{
lean_object* v_unused_436_; 
v_unused_436_ = lean_ctor_get(v___x_366_, 1);
lean_dec(v_unused_436_);
v___x_369_ = v___x_366_;
v_isShared_370_ = v_isSharedCheck_435_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_toApplicative_367_);
lean_dec(v___x_366_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_435_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v_toFunctor_371_; lean_object* v_toSeq_372_; lean_object* v_toSeqLeft_373_; lean_object* v_toSeqRight_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_433_; 
v_toFunctor_371_ = lean_ctor_get(v_toApplicative_367_, 0);
v_toSeq_372_ = lean_ctor_get(v_toApplicative_367_, 2);
v_toSeqLeft_373_ = lean_ctor_get(v_toApplicative_367_, 3);
v_toSeqRight_374_ = lean_ctor_get(v_toApplicative_367_, 4);
v_isSharedCheck_433_ = !lean_is_exclusive(v_toApplicative_367_);
if (v_isSharedCheck_433_ == 0)
{
lean_object* v_unused_434_; 
v_unused_434_ = lean_ctor_get(v_toApplicative_367_, 1);
lean_dec(v_unused_434_);
v___x_376_ = v_toApplicative_367_;
v_isShared_377_ = v_isSharedCheck_433_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_toSeqRight_374_);
lean_inc(v_toSeqLeft_373_);
lean_inc(v_toSeq_372_);
lean_inc(v_toFunctor_371_);
lean_dec(v_toApplicative_367_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_433_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___f_378_; lean_object* v___f_379_; lean_object* v___f_380_; lean_object* v___f_381_; lean_object* v___x_382_; lean_object* v___f_383_; lean_object* v___f_384_; lean_object* v___f_385_; lean_object* v___x_387_; 
v___f_378_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__4));
v___f_379_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__5));
lean_inc_ref(v_toFunctor_371_);
v___f_380_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_380_, 0, v_toFunctor_371_);
v___f_381_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_381_, 0, v_toFunctor_371_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v___f_380_);
lean_ctor_set(v___x_382_, 1, v___f_381_);
v___f_383_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_383_, 0, v_toSeqRight_374_);
v___f_384_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_384_, 0, v_toSeqLeft_373_);
v___f_385_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_385_, 0, v_toSeq_372_);
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 4, v___f_383_);
lean_ctor_set(v___x_376_, 3, v___f_384_);
lean_ctor_set(v___x_376_, 2, v___f_385_);
lean_ctor_set(v___x_376_, 1, v___f_378_);
lean_ctor_set(v___x_376_, 0, v___x_382_);
v___x_387_ = v___x_376_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v___x_382_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v___f_378_);
lean_ctor_set(v_reuseFailAlloc_432_, 2, v___f_385_);
lean_ctor_set(v_reuseFailAlloc_432_, 3, v___f_384_);
lean_ctor_set(v_reuseFailAlloc_432_, 4, v___f_383_);
v___x_387_ = v_reuseFailAlloc_432_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_389_; 
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 1, v___f_379_);
lean_ctor_set(v___x_369_, 0, v___x_387_);
v___x_389_ = v___x_369_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v___f_379_);
v___x_389_ = v_reuseFailAlloc_431_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v_toMonadRef_399_; lean_object* v___f_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v_toApplicative_404_; lean_object* v_toBind_405_; lean_object* v_getCommRing_406_; lean_object* v_modifyCommRing_407_; lean_object* v_toPure_408_; lean_object* v___f_409_; lean_object* v___f_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_844__overap_413_; lean_object* v___x_414_; 
v___x_390_ = l_StateRefT_x27_instMonad___redArg(v___x_389_);
v___x_391_ = l_ReaderT_instMonad___redArg(v___x_390_);
v___x_392_ = l_StateRefT_x27_instMonad___redArg(v___x_391_);
v___x_393_ = l_ReaderT_instMonad___redArg(v___x_392_);
v___x_394_ = l_ReaderT_instMonad___redArg(v___x_393_);
v___x_395_ = l_StateRefT_x27_instMonad___redArg(v___x_394_);
v___x_396_ = l_ReaderT_instMonad___redArg(v___x_395_);
v___x_397_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26);
v___x_398_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39);
v_toMonadRef_399_ = lean_ctor_get(v___x_398_, 0);
v___f_400_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46);
lean_inc_ref_n(v___x_396_, 2);
v___x_401_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_400_, v___x_396_);
lean_inc_ref(v_toMonadRef_399_);
v___x_402_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_402_, 0, v___x_397_);
lean_ctor_set(v___x_402_, 1, v_toMonadRef_399_);
lean_ctor_set(v___x_402_, 2, v___x_401_);
v___x_403_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM;
v_toApplicative_404_ = lean_ctor_get(v___x_396_, 0);
v_toBind_405_ = lean_ctor_get(v___x_396_, 1);
v_getCommRing_406_ = lean_ctor_get(v___x_403_, 0);
v_modifyCommRing_407_ = lean_ctor_get(v___x_403_, 1);
v_toPure_408_ = lean_ctor_get(v_toApplicative_404_, 1);
lean_inc(v_modifyCommRing_407_);
v___f_409_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__1), 2, 1);
lean_closure_set(v___f_409_, 0, v_modifyCommRing_407_);
lean_inc(v_toPure_408_);
v___f_410_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__2), 2, 1);
lean_closure_set(v___f_410_, 0, v_toPure_408_);
lean_inc(v_toBind_405_);
lean_inc(v_getCommRing_406_);
v___x_411_ = lean_apply_4(v_toBind_405_, lean_box(0), lean_box(0), v_getCommRing_406_, v___f_410_);
v___x_412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v___f_409_);
v___x_844__overap_413_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v___x_396_, v___x_412_);
lean_inc(v_a_348_);
lean_inc_ref(v_a_347_);
lean_inc(v_a_346_);
lean_inc_ref(v_a_345_);
lean_inc(v_a_344_);
lean_inc_ref(v_a_343_);
lean_inc(v_a_342_);
lean_inc_ref(v_a_341_);
lean_inc(v_a_340_);
lean_inc(v_a_339_);
lean_inc_ref(v_a_338_);
v___x_414_ = lean_apply_12(v___x_844__overap_413_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, lean_box(0));
if (lean_obj_tag(v___x_414_) == 0)
{
lean_object* v_a_415_; uint8_t v___x_416_; uint8_t v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
v_a_415_ = lean_ctor_get(v___x_414_, 0);
lean_inc(v_a_415_);
lean_dec_ref_known(v___x_414_, 1);
v___x_416_ = 0;
v___x_417_ = 1;
v___x_418_ = lean_box(0);
v___x_419_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_419_, 0, v_a_415_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
lean_ctor_set(v___x_419_, 2, v___x_418_);
lean_ctor_set_uint8(v___x_419_, sizeof(void*)*3, v___x_416_);
lean_ctor_set_uint8(v___x_419_, sizeof(void*)*3 + 1, v___x_417_);
lean_inc(v_a_348_);
lean_inc_ref(v_a_347_);
lean_inc(v_a_346_);
lean_inc_ref(v_a_345_);
lean_inc(v_a_344_);
lean_inc_ref(v_a_343_);
v___x_420_ = lean_apply_8(v_x_337_, v___x_419_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, lean_box(0));
if (lean_ptr_tag(v___x_420_) == 0)
{
lean_object* v_a_421_; 
v_a_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_a_421_);
lean_dec_ref_known(v___x_420_, 1);
if (lean_obj_tag(v_a_421_) == 1)
{
lean_object* v_val_422_; uint8_t v_tag_423_; 
lean_dec_ref_known(v___x_402_, 3);
lean_dec_ref(v___x_396_);
v_val_422_ = lean_ctor_get(v_a_421_, 0);
lean_inc(v_val_422_);
lean_dec_ref_known(v_a_421_, 1);
v_tag_423_ = 0;
struct lean_results_1 _res = {v_val_422_, v_tag_423_};
return _res;
}
else
{
lean_object* v___x_424_; lean_object* v___x_847__overap_425_; lean_object* v___x_426_; 
lean_dec(v_a_421_);
v___x_424_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48);
v___x_847__overap_425_ = l_Lean_throwError___redArg(v___x_396_, v___x_402_, v___x_424_);
lean_inc(v_a_348_);
lean_inc_ref(v_a_347_);
lean_inc(v_a_346_);
lean_inc_ref(v_a_345_);
lean_inc(v_a_344_);
lean_inc_ref(v_a_343_);
lean_inc(v_a_342_);
lean_inc_ref(v_a_341_);
lean_inc(v_a_340_);
lean_inc(v_a_339_);
lean_inc_ref(v_a_338_);
v___x_426_ = lean_apply_12(v___x_847__overap_425_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_426_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_426_);
lean_dec_ref(v___x_426_);
return _res;
}
}
else
{
lean_object* v_a_427_; uint8_t v_tag_428_; 
lean_dec_ref_known(v___x_402_, 3);
lean_dec_ref(v___x_396_);
v_a_427_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_a_427_);
lean_dec_ref_known(v___x_420_, 1);
v_tag_428_ = 1;
struct lean_results_1 _res = {v_a_427_, v_tag_428_};
return _res;
}
}
else
{
lean_object* v_a_429_; uint8_t v_tag_430_; 
lean_dec_ref_known(v___x_402_, 3);
lean_dec_ref(v___x_396_);
lean_dec_ref(v_x_337_);
v_a_429_ = lean_ctor_get(v___x_414_, 0);
lean_inc(v_a_429_);
lean_dec_ref_known(v___x_414_, 1);
v_tag_430_ = 1;
struct lean_results_1 _res = {v_a_429_, v_tag_430_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___boxed(lean_object* v_x_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg(v_x_437_, v_a_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
lean_dec(v_a_446_);
lean_dec_ref(v_a_445_);
lean_dec(v_a_444_);
lean_dec_ref(v_a_443_);
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v_a_440_);
lean_dec(v_a_439_);
lean_dec_ref(v_a_438_);
return v_res_450_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21(lean_object* v_00_u03b1_451_, lean_object* v_x_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
lean_object* v___x_465_; lean_object* v_toApplicative_466_; lean_object* v_toFunctor_467_; lean_object* v_toSeq_468_; lean_object* v_toSeqLeft_469_; lean_object* v_toSeqRight_470_; lean_object* v___f_471_; lean_object* v___f_472_; lean_object* v___f_473_; lean_object* v___f_474_; lean_object* v___x_475_; lean_object* v___f_476_; lean_object* v___f_477_; lean_object* v___f_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v_toApplicative_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_550_; 
v___x_465_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__1);
v_toApplicative_466_ = lean_ctor_get(v___x_465_, 0);
v_toFunctor_467_ = lean_ctor_get(v_toApplicative_466_, 0);
v_toSeq_468_ = lean_ctor_get(v_toApplicative_466_, 2);
v_toSeqLeft_469_ = lean_ctor_get(v_toApplicative_466_, 3);
v_toSeqRight_470_ = lean_ctor_get(v_toApplicative_466_, 4);
v___f_471_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__2));
v___f_472_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_467_, 2);
v___f_473_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_473_, 0, v_toFunctor_467_);
v___f_474_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_474_, 0, v_toFunctor_467_);
v___x_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_475_, 0, v___f_473_);
lean_ctor_set(v___x_475_, 1, v___f_474_);
lean_inc(v_toSeqRight_470_);
v___f_476_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_476_, 0, v_toSeqRight_470_);
lean_inc(v_toSeqLeft_469_);
v___f_477_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_477_, 0, v_toSeqLeft_469_);
lean_inc(v_toSeq_468_);
v___f_478_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_478_, 0, v_toSeq_468_);
v___x_479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_479_, 0, v___x_475_);
lean_ctor_set(v___x_479_, 1, v___f_471_);
lean_ctor_set(v___x_479_, 2, v___f_478_);
lean_ctor_set(v___x_479_, 3, v___f_477_);
lean_ctor_set(v___x_479_, 4, v___f_476_);
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v___f_472_);
v___x_481_ = l_StateRefT_x27_instMonad___redArg(v___x_480_);
v_toApplicative_482_ = lean_ctor_get(v___x_481_, 0);
v_isSharedCheck_550_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_550_ == 0)
{
lean_object* v_unused_551_; 
v_unused_551_ = lean_ctor_get(v___x_481_, 1);
lean_dec(v_unused_551_);
v___x_484_ = v___x_481_;
v_isShared_485_ = v_isSharedCheck_550_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_toApplicative_482_);
lean_dec(v___x_481_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_550_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v_toFunctor_486_; lean_object* v_toSeq_487_; lean_object* v_toSeqLeft_488_; lean_object* v_toSeqRight_489_; lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_548_; 
v_toFunctor_486_ = lean_ctor_get(v_toApplicative_482_, 0);
v_toSeq_487_ = lean_ctor_get(v_toApplicative_482_, 2);
v_toSeqLeft_488_ = lean_ctor_get(v_toApplicative_482_, 3);
v_toSeqRight_489_ = lean_ctor_get(v_toApplicative_482_, 4);
v_isSharedCheck_548_ = !lean_is_exclusive(v_toApplicative_482_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; 
v_unused_549_ = lean_ctor_get(v_toApplicative_482_, 1);
lean_dec(v_unused_549_);
v___x_491_ = v_toApplicative_482_;
v_isShared_492_ = v_isSharedCheck_548_;
goto v_resetjp_490_;
}
else
{
lean_inc(v_toSeqRight_489_);
lean_inc(v_toSeqLeft_488_);
lean_inc(v_toSeq_487_);
lean_inc(v_toFunctor_486_);
lean_dec(v_toApplicative_482_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_548_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
lean_object* v___f_493_; lean_object* v___f_494_; lean_object* v___f_495_; lean_object* v___f_496_; lean_object* v___x_497_; lean_object* v___f_498_; lean_object* v___f_499_; lean_object* v___f_500_; lean_object* v___x_502_; 
v___f_493_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__4));
v___f_494_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly___redArg___closed__5));
lean_inc_ref(v_toFunctor_486_);
v___f_495_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_495_, 0, v_toFunctor_486_);
v___f_496_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_496_, 0, v_toFunctor_486_);
v___x_497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_497_, 0, v___f_495_);
lean_ctor_set(v___x_497_, 1, v___f_496_);
v___f_498_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_498_, 0, v_toSeqRight_489_);
v___f_499_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_499_, 0, v_toSeqLeft_488_);
v___f_500_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_500_, 0, v_toSeq_487_);
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 4, v___f_498_);
lean_ctor_set(v___x_491_, 3, v___f_499_);
lean_ctor_set(v___x_491_, 2, v___f_500_);
lean_ctor_set(v___x_491_, 1, v___f_493_);
lean_ctor_set(v___x_491_, 0, v___x_497_);
v___x_502_ = v___x_491_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v___f_493_);
lean_ctor_set(v_reuseFailAlloc_547_, 2, v___f_500_);
lean_ctor_set(v_reuseFailAlloc_547_, 3, v___f_499_);
lean_ctor_set(v_reuseFailAlloc_547_, 4, v___f_498_);
v___x_502_ = v_reuseFailAlloc_547_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
lean_object* v___x_504_; 
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 1, v___f_494_);
lean_ctor_set(v___x_484_, 0, v___x_502_);
v___x_504_ = v___x_484_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v___f_494_);
v___x_504_ = v_reuseFailAlloc_546_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v_toMonadRef_514_; lean_object* v___f_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v_toApplicative_519_; lean_object* v_toBind_520_; lean_object* v_getCommRing_521_; lean_object* v_modifyCommRing_522_; lean_object* v_toPure_523_; lean_object* v___f_524_; lean_object* v___f_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_951__overap_528_; lean_object* v___x_529_; 
v___x_505_ = l_StateRefT_x27_instMonad___redArg(v___x_504_);
v___x_506_ = l_ReaderT_instMonad___redArg(v___x_505_);
v___x_507_ = l_StateRefT_x27_instMonad___redArg(v___x_506_);
v___x_508_ = l_ReaderT_instMonad___redArg(v___x_507_);
v___x_509_ = l_ReaderT_instMonad___redArg(v___x_508_);
v___x_510_ = l_StateRefT_x27_instMonad___redArg(v___x_509_);
v___x_511_ = l_ReaderT_instMonad___redArg(v___x_510_);
v___x_512_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__26);
v___x_513_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__39);
v_toMonadRef_514_ = lean_ctor_get(v___x_513_, 0);
v___f_515_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__46);
lean_inc_ref_n(v___x_511_, 2);
v___x_516_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_515_, v___x_511_);
lean_inc_ref(v_toMonadRef_514_);
v___x_517_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_517_, 0, v___x_512_);
lean_ctor_set(v___x_517_, 1, v_toMonadRef_514_);
lean_ctor_set(v___x_517_, 2, v___x_516_);
v___x_518_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingRingM;
v_toApplicative_519_ = lean_ctor_get(v___x_511_, 0);
v_toBind_520_ = lean_ctor_get(v___x_511_, 1);
v_getCommRing_521_ = lean_ctor_get(v___x_518_, 0);
v_modifyCommRing_522_ = lean_ctor_get(v___x_518_, 1);
v_toPure_523_ = lean_ctor_get(v_toApplicative_519_, 1);
lean_inc(v_modifyCommRing_522_);
v___f_524_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__1), 2, 1);
lean_closure_set(v___f_524_, 0, v_modifyCommRing_522_);
lean_inc(v_toPure_523_);
v___f_525_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_instMonadRingOfMonadOfMonadCommRing___redArg___lam__2), 2, 1);
lean_closure_set(v___f_525_, 0, v_toPure_523_);
lean_inc(v_toBind_520_);
lean_inc(v_getCommRing_521_);
v___x_526_ = lean_apply_4(v_toBind_520_, lean_box(0), lean_box(0), v_getCommRing_521_, v___f_525_);
v___x_527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v___f_524_);
v___x_951__overap_528_ = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___redArg(v___x_511_, v___x_527_);
lean_inc(v_a_463_);
lean_inc_ref(v_a_462_);
lean_inc(v_a_461_);
lean_inc_ref(v_a_460_);
lean_inc(v_a_459_);
lean_inc_ref(v_a_458_);
lean_inc(v_a_457_);
lean_inc_ref(v_a_456_);
lean_inc(v_a_455_);
lean_inc(v_a_454_);
lean_inc_ref(v_a_453_);
v___x_529_ = lean_apply_12(v___x_951__overap_528_, v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, lean_box(0));
if (lean_obj_tag(v___x_529_) == 0)
{
lean_object* v_a_530_; uint8_t v___x_531_; uint8_t v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_a_530_ = lean_ctor_get(v___x_529_, 0);
lean_inc(v_a_530_);
lean_dec_ref_known(v___x_529_, 1);
v___x_531_ = 0;
v___x_532_ = 1;
v___x_533_ = lean_box(0);
v___x_534_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_534_, 0, v_a_530_);
lean_ctor_set(v___x_534_, 1, v___x_533_);
lean_ctor_set(v___x_534_, 2, v___x_533_);
lean_ctor_set_uint8(v___x_534_, sizeof(void*)*3, v___x_531_);
lean_ctor_set_uint8(v___x_534_, sizeof(void*)*3 + 1, v___x_532_);
lean_inc(v_a_463_);
lean_inc_ref(v_a_462_);
lean_inc(v_a_461_);
lean_inc_ref(v_a_460_);
lean_inc(v_a_459_);
lean_inc_ref(v_a_458_);
v___x_535_ = lean_apply_8(v_x_452_, v___x_534_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, lean_box(0));
if (lean_ptr_tag(v___x_535_) == 0)
{
lean_object* v_a_536_; 
v_a_536_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_a_536_);
lean_dec_ref_known(v___x_535_, 1);
if (lean_obj_tag(v_a_536_) == 1)
{
lean_object* v_val_537_; uint8_t v_tag_538_; 
lean_dec_ref_known(v___x_517_, 3);
lean_dec_ref(v___x_511_);
v_val_537_ = lean_ctor_get(v_a_536_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v_a_536_, 1);
v_tag_538_ = 0;
struct lean_results_1 _res = {v_val_537_, v_tag_538_};
return _res;
}
else
{
lean_object* v___x_539_; lean_object* v___x_965__overap_540_; lean_object* v___x_541_; 
lean_dec(v_a_536_);
v___x_539_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48);
v___x_965__overap_540_ = l_Lean_throwError___redArg(v___x_511_, v___x_517_, v___x_539_);
lean_inc(v_a_463_);
lean_inc_ref(v_a_462_);
lean_inc(v_a_461_);
lean_inc_ref(v_a_460_);
lean_inc(v_a_459_);
lean_inc_ref(v_a_458_);
lean_inc(v_a_457_);
lean_inc_ref(v_a_456_);
lean_inc(v_a_455_);
lean_inc(v_a_454_);
lean_inc_ref(v_a_453_);
v___x_541_ = lean_apply_12(v___x_965__overap_540_, v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_541_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_541_);
lean_dec_ref(v___x_541_);
return _res;
}
}
else
{
lean_object* v_a_542_; uint8_t v_tag_543_; 
lean_dec_ref_known(v___x_517_, 3);
lean_dec_ref(v___x_511_);
v_a_542_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_a_542_);
lean_dec_ref_known(v___x_535_, 1);
v_tag_543_ = 1;
struct lean_results_1 _res = {v_a_542_, v_tag_543_};
return _res;
}
}
else
{
lean_object* v_a_544_; uint8_t v_tag_545_; 
lean_dec_ref_known(v___x_517_, 3);
lean_dec_ref(v___x_511_);
lean_dec_ref(v_x_452_);
v_a_544_ = lean_ctor_get(v___x_529_, 0);
lean_inc(v_a_544_);
lean_dec_ref_known(v___x_529_, 1);
v_tag_545_ = 1;
struct lean_results_1 _res = {v_a_544_, v_tag_545_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___boxed(lean_object* v_00_u03b1_552_, lean_object* v_x_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_){
_start:
{
lean_object* v_res_566_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21(v_00_u03b1_552_, v_x_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_);
v_res_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_566_, 0, _res.v0);
}
lean_dec(v_a_564_);
lean_dec_ref(v_a_563_);
lean_dec(v_a_562_);
lean_dec_ref(v_a_561_);
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
lean_dec(v_a_556_);
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
return v_res_566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
lean_object* v___y_579_; uint8_t v___y_580_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
lean_object* v_toRing_584_; lean_object* v_charInst_x3f_585_; 
v_toRing_584_ = lean_ctor_get(v___y_579_, 0);
lean_inc_ref(v_toRing_584_);
lean_dec(v___y_579_);
v_charInst_x3f_585_ = lean_ctor_get(v_toRing_584_, 5);
lean_inc(v_charInst_x3f_585_);
lean_dec_ref(v_toRing_584_);
if (lean_obj_tag(v_charInst_x3f_585_) == 1)
{
lean_object* v_val_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_597_; 
v_val_586_ = lean_ctor_get(v_charInst_x3f_585_, 0);
v_isSharedCheck_597_ = !lean_is_exclusive(v_charInst_x3f_585_);
if (v_isSharedCheck_597_ == 0)
{
v___x_588_ = v_charInst_x3f_585_;
v_isShared_589_ = v_isSharedCheck_597_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_val_586_);
lean_dec(v_charInst_x3f_585_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_597_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v_snd_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v_snd_590_ = lean_ctor_get(v_val_586_, 1);
lean_inc(v_snd_590_);
lean_dec(v_val_586_);
v___x_591_ = lean_unsigned_to_nat(0u);
v___x_592_ = lean_nat_dec_eq(v_snd_590_, v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_594_; 
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 0, v_snd_590_);
v___x_594_ = v___x_588_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v_snd_590_);
v___x_594_ = v_reuseFailAlloc_596_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
uint8_t v_tag_595_; 
v_tag_595_ = 0;
struct lean_results_1 _res = {v___x_594_, v_tag_595_};
return _res;
}
}
else
{
lean_dec(v_snd_590_);
lean_del_object(v___x_588_);
goto v___jp_581_;
}
}
}
else
{
lean_dec(v_charInst_x3f_585_);
goto v___jp_581_;
}
v___jp_581_:
{
lean_object* v___x_582_; uint8_t v_tag_583_; 
v___x_582_ = lean_box(0);
v_tag_583_ = 0;
struct lean_results_1 _res = {v___x_582_, v_tag_583_};
return _res;
}
}
else
{
uint8_t v_tag_598_; 
v_tag_598_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_598_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0___boxed(lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v_res_611_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Expr_toPolyM_x3f(lean_object* v_e_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_){
_start:
{
lean_object* v___y_625_; uint8_t v___y_626_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(v_a_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
uint8_t v___x_627_; uint8_t v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___y_631_; uint8_t v___y_632_; 
v___x_627_ = 0;
v___x_628_ = 1;
v___x_629_ = lean_box(0);
v___x_630_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_630_, 0, v___y_625_);
lean_ctor_set(v___x_630_, 1, v___x_629_);
lean_ctor_set(v___x_630_, 2, v___x_629_);
lean_ctor_set_uint8(v___x_630_, sizeof(void*)*3, v___x_627_);
lean_ctor_set_uint8(v___x_630_, sizeof(void*)*3 + 1, v___x_628_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_toPoly_x3f(v_e_612_, v___x_630_, v_a_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v___y_631_ = _res.v0;
v___y_632_ = _res.v1;
}
lean_dec_ref_known(v___x_630_, 3);
struct lean_results_1 _res = {v___y_631_, v___y_632_};
return _res;
}
else
{
uint8_t v_tag_633_; 
lean_dec_ref(v_e_612_);
v_tag_633_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_633_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyM_x3f___boxed(lean_object* v_e_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_){
_start:
{
lean_object* v_res_647_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Expr_toPolyM_x3f(v_e_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_, v_a_645_);
v_res_647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_647_, 0, _res.v0);
}
lean_dec(v_a_645_);
lean_dec_ref(v_a_644_);
lean_dec(v_a_643_);
lean_dec_ref(v_a_642_);
lean_dec(v_a_641_);
lean_dec_ref(v_a_640_);
lean_dec(v_a_639_);
lean_dec_ref(v_a_638_);
lean_dec(v_a_637_);
lean_dec(v_a_636_);
lean_dec_ref(v_a_635_);
return v_res_647_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0_spec__0(lean_object* v_msgData_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
lean_object* v___x_654_; lean_object* v_env_655_; uint8_t v___x_656_; lean_object* v_env_657_; lean_object* v___x_658_; lean_object* v_toCold_659_; lean_object* v_mctx_660_; lean_object* v_lctx_661_; lean_object* v_options_662_; lean_object* v___x_663_; lean_object* v___x_664_; uint8_t v_tag_665_; 
v___x_654_ = lean_st_ref_get(v___y_652_);
v_env_655_ = lean_ctor_get(v___x_654_, 0);
lean_inc_ref(v_env_655_);
lean_dec(v___x_654_);
v___x_656_ = 0;
v_env_657_ = l_Lean_Environment_setRecordingDeps(v_env_655_, v___x_656_);
v___x_658_ = lean_st_ref_get(v___y_650_);
v_toCold_659_ = lean_ctor_get(v___y_651_, 0);
v_mctx_660_ = lean_ctor_get(v___x_658_, 0);
lean_inc_ref(v_mctx_660_);
lean_dec(v___x_658_);
v_lctx_661_ = lean_ctor_get(v___y_649_, 2);
v_options_662_ = lean_ctor_get(v_toCold_659_, 2);
lean_inc_ref(v_options_662_);
lean_inc_ref(v_lctx_661_);
v___x_663_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_663_, 0, v_env_657_);
lean_ctor_set(v___x_663_, 1, v_mctx_660_);
lean_ctor_set(v___x_663_, 2, v_lctx_661_);
lean_ctor_set(v___x_663_, 3, v_options_662_);
v___x_664_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
lean_ctor_set(v___x_664_, 1, v_msgData_648_);
v_tag_665_ = 0;
struct lean_results_1 _res = {v___x_664_, v_tag_665_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0_spec__0___boxed(lean_object* v_msgData_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
lean_object* v_res_672_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0_spec__0(v_msgData_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
v_res_672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_672_, 0, _res.v0);
}
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
return v_res_672_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(lean_object* v_msg_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_ref_679_; lean_object* v___y_680_; uint8_t v___y_681_; lean_object* v___x_682_; uint8_t v_tag_683_; 
v_ref_679_ = lean_ctor_get(v___y_676_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0_spec__0(v_msg_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
lean_inc(v_ref_679_);
v___x_682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_682_, 0, v_ref_679_);
lean_ctor_set(v___x_682_, 1, v___y_680_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___x_682_, v_tag_683_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg___boxed(lean_object* v_msg_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_){
_start:
{
lean_object* v_res_690_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(v_msg_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_mulConstM(lean_object* v_p_691_, lean_object* v_k_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
lean_object* v___y_705_; uint8_t v___y_706_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
uint8_t v___x_707_; uint8_t v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
v___x_707_ = 0;
v___x_708_ = 1;
v___x_709_ = lean_box(0);
v___x_710_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_710_, 0, v___y_705_);
lean_ctor_set(v___x_710_, 1, v___x_709_);
lean_ctor_set(v___x_710_, 2, v___x_709_);
lean_ctor_set_uint8(v___x_710_, sizeof(void*)*3, v___x_707_);
lean_ctor_set_uint8(v___x_710_, sizeof(void*)*3 + 1, v___x_708_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(v_k_692_, v_p_691_, v___x_710_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
lean_dec_ref_known(v___x_710_, 3);
if (v___y_712_ == 0)
{
if (lean_obj_tag(v___y_711_) == 1)
{
lean_object* v_val_713_; uint8_t v_tag_714_; 
v_val_713_ = lean_ctor_get(v___y_711_, 0);
lean_inc(v_val_713_);
lean_dec_ref_known(v___y_711_, 1);
v_tag_714_ = 0;
struct lean_results_1 _res = {v_val_713_, v_tag_714_};
return _res;
}
else
{
lean_object* v___x_715_; 
lean_dec(v___y_711_);
v___x_715_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48);
return l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(v___x_715_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
}
}
else
{
uint8_t v_tag_718_; 
v_tag_718_ = 1;
struct lean_results_1 _res = {v___y_711_, v_tag_718_};
return _res;
}
}
else
{
uint8_t v_tag_719_; 
lean_dec_ref(v_p_691_);
v_tag_719_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_719_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstM___boxed(lean_object* v_p_720_, lean_object* v_k_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulConstM(v_p_720_, v_k_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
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
lean_dec_ref(v_a_722_);
lean_dec(v_k_721_);
return v_res_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0(lean_object* v_00_u03b1_735_, lean_object* v_msg_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
return l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(v_msg_736_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___boxed(lean_object* v_00_u03b1_751_, lean_object* v_msg_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v_res_765_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0(v_00_u03b1_751_, v_msg_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
v_res_765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_765_, 0, _res.v0);
}
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
lean_dec(v___y_761_);
lean_dec_ref(v___y_760_);
lean_dec(v___y_759_);
lean_dec_ref(v___y_758_);
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
return v_res_765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_mulMonM(lean_object* v_p_766_, lean_object* v_k_767_, lean_object* v_m_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_){
_start:
{
lean_object* v___y_781_; uint8_t v___y_782_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
v___y_781_ = _res.v0;
v___y_782_ = _res.v1;
}
if (v___y_782_ == 0)
{
uint8_t v___x_783_; uint8_t v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___y_787_; uint8_t v___y_788_; 
v___x_783_ = 0;
v___x_784_ = 1;
v___x_785_ = lean_box(0);
v___x_786_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_786_, 0, v___y_781_);
lean_ctor_set(v___x_786_, 1, v___x_785_);
lean_ctor_set(v___x_786_, 2, v___x_785_);
lean_ctor_set_uint8(v___x_786_, sizeof(void*)*3, v___x_783_);
lean_ctor_set_uint8(v___x_786_, sizeof(void*)*3 + 1, v___x_784_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg(v_k_767_, v_m_768_, v_p_766_, v___x_786_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
lean_dec_ref_known(v___x_786_, 3);
if (v___y_788_ == 0)
{
if (lean_obj_tag(v___y_787_) == 1)
{
lean_object* v_val_789_; uint8_t v_tag_790_; 
v_val_789_ = lean_ctor_get(v___y_787_, 0);
lean_inc(v_val_789_);
lean_dec_ref_known(v___y_787_, 1);
v_tag_790_ = 0;
struct lean_results_1 _res = {v_val_789_, v_tag_790_};
return _res;
}
else
{
lean_object* v___x_791_; 
lean_dec(v___y_787_);
v___x_791_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48);
return l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(v___x_791_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
}
else
{
uint8_t v_tag_794_; 
v_tag_794_ = 1;
struct lean_results_1 _res = {v___y_787_, v_tag_794_};
return _res;
}
}
else
{
uint8_t v_tag_795_; 
lean_dec(v_m_768_);
lean_dec_ref(v_p_766_);
v_tag_795_ = 1;
struct lean_results_1 _res = {v___y_781_, v_tag_795_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonM___boxed(lean_object* v_p_796_, lean_object* v_k_797_, lean_object* v_m_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_){
_start:
{
lean_object* v_res_811_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulMonM(v_p_796_, v_k_797_, v_m_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_);
v_res_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_811_, 0, _res.v0);
}
lean_dec(v_a_809_);
lean_dec_ref(v_a_808_);
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
lean_dec(v_a_801_);
lean_dec(v_a_800_);
lean_dec_ref(v_a_799_);
lean_dec(v_k_797_);
return v_res_811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_mulM(lean_object* v_p_u2081_812_, lean_object* v_p_u2082_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_){
_start:
{
lean_object* v___y_826_; uint8_t v___y_827_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(v_a_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v___y_826_ = _res.v0;
v___y_827_ = _res.v1;
}
if (v___y_827_ == 0)
{
uint8_t v___x_828_; uint8_t v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___y_832_; uint8_t v___y_833_; 
v___x_828_ = 0;
v___x_829_ = 1;
v___x_830_ = lean_box(0);
v___x_831_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_831_, 0, v___y_826_);
lean_ctor_set(v___x_831_, 1, v___x_830_);
lean_ctor_set(v___x_831_, 2, v___x_830_);
lean_ctor_set_uint8(v___x_831_, sizeof(void*)*3, v___x_828_);
lean_ctor_set_uint8(v___x_831_, sizeof(void*)*3 + 1, v___x_829_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mul(v_p_u2081_812_, v_p_u2082_813_, v___x_831_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v___y_832_ = _res.v0;
v___y_833_ = _res.v1;
}
lean_dec_ref_known(v___x_831_, 3);
if (v___y_833_ == 0)
{
if (lean_obj_tag(v___y_832_) == 1)
{
lean_object* v_val_834_; uint8_t v_tag_835_; 
v_val_834_ = lean_ctor_get(v___y_832_, 0);
lean_inc(v_val_834_);
lean_dec_ref_known(v___y_832_, 1);
v_tag_835_ = 0;
struct lean_results_1 _res = {v_val_834_, v_tag_835_};
return _res;
}
else
{
lean_object* v___x_836_; 
lean_dec(v___y_832_);
v___x_836_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48);
return l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(v___x_836_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
}
}
else
{
uint8_t v_tag_839_; 
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_832_, v_tag_839_};
return _res;
}
}
else
{
uint8_t v_tag_840_; 
lean_dec_ref(v_p_u2082_813_);
lean_dec_ref(v_p_u2081_812_);
v_tag_840_ = 1;
struct lean_results_1 _res = {v___y_826_, v_tag_840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulM___boxed(lean_object* v_p_u2081_841_, lean_object* v_p_u2082_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_){
_start:
{
lean_object* v_res_855_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulM(v_p_u2081_841_, v_p_u2082_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_);
v_res_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_855_, 0, _res.v0);
}
lean_dec(v_a_853_);
lean_dec_ref(v_a_852_);
lean_dec(v_a_851_);
lean_dec_ref(v_a_850_);
lean_dec(v_a_849_);
lean_dec_ref(v_a_848_);
lean_dec(v_a_847_);
lean_dec_ref(v_a_846_);
lean_dec(v_a_845_);
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
return v_res_855_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_combineM(lean_object* v_p_u2081_856_, lean_object* v_p_u2082_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v___y_870_; uint8_t v___y_871_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
v___y_870_ = _res.v0;
v___y_871_ = _res.v1;
}
if (v___y_871_ == 0)
{
uint8_t v___x_872_; uint8_t v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___y_876_; uint8_t v___y_877_; 
v___x_872_ = 0;
v___x_873_ = 1;
v___x_874_ = lean_box(0);
v___x_875_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_875_, 0, v___y_870_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
lean_ctor_set(v___x_875_, 2, v___x_874_);
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*3, v___x_872_);
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*3 + 1, v___x_873_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_combine(v_p_u2081_856_, v_p_u2082_857_, v___x_875_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
v___y_876_ = _res.v0;
v___y_877_ = _res.v1;
}
lean_dec_ref_known(v___x_875_, 3);
if (v___y_877_ == 0)
{
if (lean_obj_tag(v___y_876_) == 1)
{
lean_object* v_val_878_; uint8_t v_tag_879_; 
v_val_878_ = lean_ctor_get(v___y_876_, 0);
lean_inc(v_val_878_);
lean_dec_ref_known(v___y_876_, 1);
v_tag_879_ = 0;
struct lean_results_1 _res = {v_val_878_, v_tag_879_};
return _res;
}
else
{
lean_object* v___x_880_; 
lean_dec(v___y_876_);
v___x_880_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Meta_Grind_Arith_CommRing_runPoly_x21___redArg___closed__48);
return l_Lean_throwError___at___00Lean_Grind_CommRing_Poly_mulConstM_spec__0___redArg(v___x_880_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
}
}
else
{
uint8_t v_tag_883_; 
v_tag_883_ = 1;
struct lean_results_1 _res = {v___y_876_, v_tag_883_};
return _res;
}
}
else
{
uint8_t v_tag_884_; 
lean_dec_ref(v_p_u2082_857_);
lean_dec_ref(v_p_u2081_856_);
v_tag_884_ = 1;
struct lean_results_1 _res = {v___y_870_, v_tag_884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combineM___boxed(lean_object* v_p_u2081_885_, lean_object* v_p_u2082_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_){
_start:
{
lean_object* v_res_899_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_combineM(v_p_u2081_885_, v_p_u2082_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_);
v_res_899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_899_, 0, _res.v0);
}
lean_dec(v_a_897_);
lean_dec_ref(v_a_896_);
lean_dec(v_a_895_);
lean_dec_ref(v_a_894_);
lean_dec(v_a_893_);
lean_dec_ref(v_a_892_);
lean_dec(v_a_891_);
lean_dec_ref(v_a_890_);
lean_dec(v_a_889_);
lean_dec(v_a_888_);
lean_dec_ref(v_a_887_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Poly_spolM_spec__0(lean_object* v_a_900_){
_start:
{
lean_object* v___x_901_; 
v___x_901_ = lean_nat_to_int(v_a_900_);
return v___x_901_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spolM___closed__0(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_unsigned_to_nat(0u);
v___x_903_ = lean_nat_to_int(v___x_902_);
return v___x_903_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spolM___closed__1(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spolM___closed__0, &l_Lean_Grind_CommRing_Poly_spolM___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spolM___closed__0);
v___x_905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
return v___x_905_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spolM___closed__2(void){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_906_ = lean_box(0);
v___x_907_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spolM___closed__0, &l_Lean_Grind_CommRing_Poly_spolM___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spolM___closed__0);
v___x_908_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spolM___closed__1, &l_Lean_Grind_CommRing_Poly_spolM___closed__1_once, _init_l_Lean_Grind_CommRing_Poly_spolM___closed__1);
v___x_909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
lean_ctor_set(v___x_909_, 1, v___x_907_);
lean_ctor_set(v___x_909_, 2, v___x_906_);
lean_ctor_set(v___x_909_, 3, v___x_907_);
lean_ctor_set(v___x_909_, 4, v___x_906_);
return v___x_909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_spolM(lean_object* v_p_u2081_910_, lean_object* v_p_u2082_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_){
_start:
{
if (lean_ptr_tag(v_p_u2081_910_) == 1)
{
if (lean_ptr_tag(v_p_u2082_911_) == 1)
{
lean_object* v_k_927_; lean_object* v_v_928_; lean_object* v_p_929_; lean_object* v_k_930_; lean_object* v_v_931_; lean_object* v_p_932_; lean_object* v_m_933_; lean_object* v_m_u2081_934_; lean_object* v_m_u2082_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v_g_938_; lean_object* v___x_939_; lean_object* v_c_u2081_940_; lean_object* v___x_941_; lean_object* v_c_u2082_942_; lean_object* v___y_943_; uint8_t v___y_944_; 
v_k_927_ = lean_ctor_get(v_p_u2081_910_, 0);
lean_inc(v_k_927_);
v_v_928_ = lean_ctor_get(v_p_u2081_910_, 1);
lean_inc_n(v_v_928_, 2);
v_p_929_ = lean_ctor_get(v_p_u2081_910_, 2);
lean_inc_ref(v_p_929_);
lean_dec_ref_known(v_p_u2081_910_, 3);
v_k_930_ = lean_ctor_get(v_p_u2082_911_, 0);
lean_inc(v_k_930_);
v_v_931_ = lean_ctor_get(v_p_u2082_911_, 1);
lean_inc_n(v_v_931_, 2);
v_p_932_ = lean_ctor_get(v_p_u2082_911_, 2);
lean_inc_ref(v_p_932_);
lean_dec_ref_known(v_p_u2082_911_, 3);
v_m_933_ = l_Lean_Grind_CommRing_Mon_lcm(v_v_928_, v_v_931_);
lean_inc(v_m_933_);
v_m_u2081_934_ = l_Lean_Grind_CommRing_Mon_div(v_m_933_, v_v_928_);
v_m_u2082_935_ = l_Lean_Grind_CommRing_Mon_div(v_m_933_, v_v_931_);
v___x_936_ = lean_nat_abs(v_k_927_);
v___x_937_ = lean_nat_abs(v_k_930_);
v_g_938_ = lean_nat_gcd(v___x_936_, v___x_937_);
lean_dec(v___x_937_);
lean_dec(v___x_936_);
v___x_939_ = lean_nat_to_int(v_g_938_);
v_c_u2081_940_ = lean_int_ediv(v_k_930_, v___x_939_);
lean_dec(v_k_930_);
v___x_941_ = lean_int_neg(v_k_927_);
lean_dec(v_k_927_);
v_c_u2082_942_ = lean_int_ediv(v___x_941_, v___x_939_);
lean_dec(v___x_939_);
lean_dec(v___x_941_);
lean_inc(v_m_u2081_934_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulMonM(v_p_929_, v_c_u2081_940_, v_m_u2081_934_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
if (v___y_944_ == 0)
{
lean_object* v___y_945_; uint8_t v___y_946_; 
lean_inc(v_m_u2082_935_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulMonM(v_p_932_, v_c_u2082_942_, v_m_u2082_935_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___y_947_; uint8_t v___y_948_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_combineM(v___y_943_, v___y_945_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_object* v___x_949_; uint8_t v_tag_950_; 
v___x_949_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_949_, 0, v___y_947_);
lean_ctor_set(v___x_949_, 1, v_c_u2081_940_);
lean_ctor_set(v___x_949_, 2, v_m_u2081_934_);
lean_ctor_set(v___x_949_, 3, v_c_u2082_942_);
lean_ctor_set(v___x_949_, 4, v_m_u2082_935_);
v_tag_950_ = 0;
struct lean_results_1 _res = {v___x_949_, v_tag_950_};
return _res;
}
else
{
uint8_t v_tag_951_; 
lean_dec(v_c_u2082_942_);
lean_dec(v_c_u2081_940_);
lean_dec(v_m_u2082_935_);
lean_dec(v_m_u2081_934_);
v_tag_951_ = 1;
struct lean_results_1 _res = {v___y_947_, v_tag_951_};
return _res;
}
}
else
{
uint8_t v_tag_952_; 
lean_dec(v___y_943_);
lean_dec(v_c_u2082_942_);
lean_dec(v_c_u2081_940_);
lean_dec(v_m_u2082_935_);
lean_dec(v_m_u2081_934_);
v_tag_952_ = 1;
struct lean_results_1 _res = {v___y_945_, v_tag_952_};
return _res;
}
}
else
{
uint8_t v_tag_953_; 
lean_dec(v_c_u2082_942_);
lean_dec(v_c_u2081_940_);
lean_dec(v_m_u2082_935_);
lean_dec(v_m_u2081_934_);
lean_dec_ref(v_p_932_);
v_tag_953_ = 1;
struct lean_results_1 _res = {v___y_943_, v_tag_953_};
return _res;
}
}
else
{
lean_dec_ref_known(v_p_u2081_910_, 3);
lean_dec_ref(v_p_u2082_911_);
goto v___jp_924_;
}
}
else
{
lean_dec_ref(v_p_u2082_911_);
lean_dec_ref(v_p_u2081_910_);
goto v___jp_924_;
}
v___jp_924_:
{
lean_object* v___x_925_; uint8_t v_tag_926_; 
v___x_925_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spolM___closed__2, &l_Lean_Grind_CommRing_Poly_spolM___closed__2_once, _init_l_Lean_Grind_CommRing_Poly_spolM___closed__2);
v_tag_926_ = 0;
struct lean_results_1 _res = {v___x_925_, v_tag_926_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_spolM___boxed(lean_object* v_p_u2081_954_, lean_object* v_p_u2082_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
lean_object* v_res_968_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_spolM(v_p_u2081_954_, v_p_u2082_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_, v_a_964_, v_a_965_, v_a_966_);
v_res_968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_968_, 0, _res.v0);
}
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
lean_dec(v_a_962_);
lean_dec_ref(v_a_961_);
lean_dec(v_a_960_);
lean_dec_ref(v_a_959_);
lean_dec(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
return v_res_968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg(lean_object* v_m_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
if (!lean_is_scalar(v_m_979_))
{
lean_object* v_p_989_; lean_object* v_m_990_; lean_object* v___x_991_; lean_object* v___y_992_; uint8_t v___y_993_; 
v_p_989_ = lean_ctor_get(v_m_979_, 0);
lean_inc_ref(v_p_989_);
v_m_990_ = lean_ctor_get(v_m_979_, 1);
lean_inc(v_m_990_);
lean_dec_ref_known(v_m_979_, 2);
v___x_991_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_980_, v_a_981_, v_a_984_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
if (v___y_993_ == 0)
{
lean_object* v_toRingState_994_; lean_object* v_vars_995_; lean_object* v_x_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1059_; 
v_toRingState_994_ = lean_ctor_get(v___y_992_, 0);
lean_inc_ref(v_toRingState_994_);
lean_dec(v___y_992_);
v_vars_995_ = lean_ctor_get(v_toRingState_994_, 0);
lean_inc_ref(v_vars_995_);
lean_dec_ref(v_toRingState_994_);
v_x_996_ = lean_ctor_get(v_p_989_, 0);
v_isSharedCheck_1059_ = !lean_is_exclusive(v_p_989_);
if (v_isSharedCheck_1059_ == 0)
{
lean_object* v_unused_1060_; 
v_unused_1060_ = lean_ctor_get(v_p_989_, 1);
lean_dec(v_unused_1060_);
v___x_998_ = v_p_989_;
v_isShared_999_ = v_isSharedCheck_1059_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_x_996_);
lean_dec(v_p_989_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1059_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v___y_1001_; lean_object* v_size_1055_; uint8_t v___x_1056_; 
v_size_1055_ = lean_ctor_get(v_vars_995_, 2);
v___x_1056_ = lean_nat_dec_lt(v_x_996_, v_size_1055_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; 
lean_dec_ref(v_vars_995_);
v___x_1057_ = l_outOfBounds___redArg(v___x_991_);
v___y_1001_ = v___x_1057_;
goto v___jp_1000_;
}
else
{
lean_object* v___x_1058_; 
v___x_1058_ = l_Lean_PersistentArray_get_x21___redArg(v___x_991_, v_vars_995_, v_x_996_);
lean_dec_ref(v_vars_995_);
v___y_1001_ = v___x_1058_;
goto v___jp_1000_;
}
v___jp_1000_:
{
lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1002_ = l_Lean_Expr_cleanupAnnotations(v___y_1001_);
lean_dec_ref(v___y_1001_);
v___x_1003_ = l_Lean_Expr_isApp(v___x_1002_);
if (v___x_1003_ == 0)
{
lean_dec_ref(v___x_1002_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_1006_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1002_);
v___x_1007_ = l_Lean_Expr_isApp(v___x_1006_);
if (v___x_1007_ == 0)
{
lean_dec_ref(v___x_1006_);
lean_dec_ref(v___x_1002_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v___x_1010_; uint8_t v___x_1011_; 
v___x_1010_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1006_);
lean_dec_ref(v___x_1006_);
v___x_1011_ = l_Lean_Expr_isApp(v___x_1010_);
if (v___x_1011_ == 0)
{
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1002_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1014_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1010_);
lean_dec_ref(v___x_1010_);
v___x_1015_ = ((lean_object*)(l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__2));
v___x_1016_ = l_Lean_Expr_isConstOf(v___x_1014_, v___x_1015_);
lean_dec_ref(v___x_1014_);
if (v___x_1016_ == 0)
{
lean_dec_ref(v___x_1002_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v_arg_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; 
v_arg_1019_ = lean_ctor_get(v___x_1002_, 1);
lean_inc_ref(v_arg_1019_);
lean_dec_ref(v___x_1002_);
v___x_1020_ = l_Lean_Expr_cleanupAnnotations(v_arg_1019_);
lean_dec_ref(v_arg_1019_);
v___x_1021_ = l_Lean_Expr_isApp(v___x_1020_);
if (v___x_1021_ == 0)
{
lean_dec_ref(v___x_1020_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v___x_1024_; uint8_t v___x_1025_; 
v___x_1024_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1020_);
lean_dec_ref(v___x_1020_);
v___x_1025_ = l_Lean_Expr_isApp(v___x_1024_);
if (v___x_1025_ == 0)
{
lean_dec_ref(v___x_1024_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v___x_1028_; uint8_t v___x_1029_; 
v___x_1028_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1024_);
v___x_1029_ = l_Lean_Expr_isApp(v___x_1028_);
if (v___x_1029_ == 0)
{
lean_dec_ref(v___x_1028_);
lean_dec_ref(v___x_1024_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
v___x_1032_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1028_);
lean_dec_ref(v___x_1028_);
v___x_1033_ = ((lean_object*)(l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___closed__5));
v___x_1034_ = l_Lean_Expr_isConstOf(v___x_1032_, v___x_1033_);
lean_dec_ref(v___x_1032_);
if (v___x_1034_ == 0)
{
lean_dec_ref(v___x_1024_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
else
{
lean_object* v_arg_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v_arg_1037_ = lean_ctor_get(v___x_1024_, 1);
lean_inc_ref(v_arg_1037_);
lean_dec_ref(v___x_1024_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_1037_, v_a_982_, v_a_983_, v_a_984_, v_a_985_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
lean_dec_ref(v_arg_1037_);
if (v___y_1039_ == 0)
{
if (lean_obj_tag(v___y_1038_) == 1)
{
lean_object* v_val_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1051_; 
lean_dec(v_m_990_);
v_val_1040_ = lean_ctor_get(v___y_1038_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___y_1038_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1042_ = v___y_1038_;
v_isShared_1043_ = v_isSharedCheck_1051_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_val_1040_);
lean_dec(v___y_1038_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1051_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1045_; 
if (v_isShared_999_ == 0)
{
lean_ctor_set(v___x_998_, 1, v_x_996_);
lean_ctor_set(v___x_998_, 0, v_val_1040_);
v___x_1045_ = v___x_998_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_val_1040_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v_x_996_);
v___x_1045_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
lean_object* v___x_1047_; 
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1045_);
v___x_1047_ = v___x_1042_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1049_; 
v_reuseFailAlloc_1049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1049_, 0, v___x_1045_);
v___x_1047_ = v_reuseFailAlloc_1049_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
uint8_t v_tag_1048_; 
v_tag_1048_ = 0;
struct lean_results_1 _res = {v___x_1047_, v_tag_1048_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1038_);
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
v_m_979_ = v_m_990_;
goto _start;
}
}
else
{
uint8_t v_tag_1054_; 
lean_del_object(v___x_998_);
lean_dec(v_x_996_);
lean_dec(v_m_990_);
v_tag_1054_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1054_};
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
}
}
else
{
uint8_t v_tag_1061_; 
lean_dec(v_m_990_);
lean_dec_ref(v_p_989_);
v_tag_1061_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_1061_};
return _res;
}
}
else
{
lean_object* v___x_987_; uint8_t v_tag_988_; 
v___x_987_ = lean_box(0);
v_tag_988_ = 0;
struct lean_results_1 _res = {v___x_987_, v_tag_988_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg___boxed(lean_object* v_m_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v_res_1070_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg(v_m_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec(v_a_1068_);
lean_dec_ref(v_a_1067_);
lean_dec(v_a_1066_);
lean_dec_ref(v_a_1065_);
lean_dec(v_a_1064_);
lean_dec_ref(v_a_1063_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f(lean_object* v_m_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_){
_start:
{
return l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg(v_m_1071_, v_a_1072_, v_a_1073_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_);
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___boxed(lean_object* v_m_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_){
_start:
{
lean_object* v_res_1099_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f(v_m_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_);
v_res_1099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1099_, 0, _res.v0);
}
lean_dec(v_a_1097_);
lean_dec_ref(v_a_1096_);
lean_dec(v_a_1095_);
lean_dec_ref(v_a_1094_);
lean_dec(v_a_1093_);
lean_dec_ref(v_a_1092_);
lean_dec(v_a_1091_);
lean_dec_ref(v_a_1090_);
lean_dec(v_a_1089_);
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
return v_res_1099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___redArg(lean_object* v_p_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_){
_start:
{
if (lean_ptr_tag(v_p_1100_) == 0)
{
lean_object* v___x_1108_; uint8_t v_tag_1109_; 
lean_dec_ref_known(v_p_1100_, 1);
v___x_1108_ = lean_box(0);
v_tag_1109_ = 0;
struct lean_results_1 _res = {v___x_1108_, v_tag_1109_};
return _res;
}
else
{
lean_object* v_v_1110_; lean_object* v_p_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; 
v_v_1110_ = lean_ctor_get(v_p_1100_, 1);
lean_inc(v_v_1110_);
v_p_1111_ = lean_ctor_get(v_p_1100_, 2);
lean_inc_ref(v_p_1111_);
lean_dec_ref_known(v_p_1100_, 3);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Mon_findInvNumeralVar_x3f___redArg(v_v_1110_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
if (v___y_1113_ == 0)
{
if (lean_obj_tag(v___y_1112_) == 1)
{
lean_dec_ref(v_p_1111_);
struct lean_results_1 _res = {v___y_1112_, v___y_1113_};
return _res;
}
else
{
lean_dec(v___y_1112_);
v_p_1100_ = v_p_1111_;
goto _start;
}
}
else
{
lean_dec_ref(v_p_1111_);
struct lean_results_1 _res = {v___y_1112_, v___y_1113_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___redArg___boxed(lean_object* v_p_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_){
_start:
{
lean_object* v_res_1124_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___redArg(v_p_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_, v_a_1122_);
v_res_1124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1124_, 0, _res.v0);
}
lean_dec(v_a_1122_);
lean_dec_ref(v_a_1121_);
lean_dec(v_a_1120_);
lean_dec_ref(v_a_1119_);
lean_dec(v_a_1118_);
lean_dec_ref(v_a_1117_);
return v_res_1124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f(lean_object* v_p_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_){
_start:
{
return l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___redArg(v_p_1125_, v_a_1126_, v_a_1127_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_);
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f___boxed(lean_object* v_p_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_){
_start:
{
lean_object* v_res_1153_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_findInvNumeralVar_x3f(v_p_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v_a_1151_);
lean_dec_ref(v_a_1150_);
lean_dec(v_a_1149_);
lean_dec_ref(v_a_1148_);
lean_dec(v_a_1147_);
lean_dec_ref(v_a_1146_);
lean_dec(v_a_1145_);
lean_dec_ref(v_a_1144_);
lean_dec(v_a_1143_);
lean_dec(v_a_1142_);
lean_dec_ref(v_a_1141_);
return v_res_1153_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___closed__0(void){
_start:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1154_ = lean_unsigned_to_nat(1u);
v___x_1155_ = lean_nat_to_int(v___x_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f(lean_object* v_k_u2082_x27_1156_, lean_object* v_m_u2082_1157_, lean_object* v_p_u2082_1158_, uint8_t v_checkCoeff_1159_, lean_object* v_p_u2081_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_){
_start:
{
if (lean_ptr_tag(v_p_u2081_1160_) == 0)
{
lean_object* v___x_1173_; uint8_t v_tag_1174_; 
lean_dec_ref_known(v_p_u2081_1160_, 1);
lean_dec_ref(v_p_u2082_1158_);
lean_dec(v_m_u2082_1157_);
v___x_1173_ = lean_box(0);
v_tag_1174_ = 0;
struct lean_results_1 _res = {v___x_1173_, v_tag_1174_};
return _res;
}
else
{
lean_object* v_k_1175_; lean_object* v_v_1176_; lean_object* v_p_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1287_; 
v_k_1175_ = lean_ctor_get(v_p_u2081_1160_, 0);
v_v_1176_ = lean_ctor_get(v_p_u2081_1160_, 1);
v_p_1177_ = lean_ctor_get(v_p_u2081_1160_, 2);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_p_u2081_1160_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1179_ = v_p_u2081_1160_;
v_isShared_1180_ = v_isSharedCheck_1287_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_p_1177_);
lean_inc(v_v_1176_);
lean_inc(v_k_1175_);
lean_dec(v_p_u2081_1160_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1287_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
uint8_t v___x_1264_; 
v___x_1264_ = l_Lean_Grind_CommRing_Mon_divides(v_m_u2082_1157_, v_v_1176_);
if (v___x_1264_ == 0)
{
goto v___jp_1265_;
}
else
{
if (v_checkCoeff_1159_ == 0)
{
lean_del_object(v___x_1179_);
goto v___jp_1243_;
}
else
{
lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___x_1284_ = lean_int_emod(v_k_1175_, v_k_u2082_x27_1156_);
v___x_1285_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spolM___closed__0, &l_Lean_Grind_CommRing_Poly_spolM___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spolM___closed__0);
v___x_1286_ = lean_int_dec_eq(v___x_1284_, v___x_1285_);
lean_dec(v___x_1284_);
if (v___x_1286_ == 0)
{
goto v___jp_1265_;
}
else
{
lean_del_object(v___x_1179_);
goto v___jp_1243_;
}
}
}
v___jp_1181_:
{
lean_object* v___y_1182_; uint8_t v___y_1183_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f(v_k_u2082_x27_1156_, v_m_u2082_1157_, v_p_u2082_1158_, v_checkCoeff_1159_, v_p_1177_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1182_ = _res.v0;
v___y_1183_ = _res.v1;
}
if (v___y_1183_ == 0)
{
if (lean_obj_tag(v___y_1182_) == 1)
{
lean_object* v_val_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
v_val_1184_ = lean_ctor_get(v___y_1182_, 0);
lean_inc(v_val_1184_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_nonzeroChar_x3f___at___00Lean_Grind_CommRing_Expr_toPolyM_x3f_spec__0(v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
if (lean_obj_tag(v___y_1185_) == 1)
{
lean_object* v_val_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1215_; 
v_val_1187_ = lean_ctor_get(v___y_1185_, 0);
v_isSharedCheck_1215_ = !lean_is_exclusive(v___y_1185_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1189_ = v___y_1185_;
v_isShared_1190_ = v_isSharedCheck_1215_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_val_1187_);
lean_dec(v___y_1185_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1215_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v_p_1191_; lean_object* v_k_u2081_1192_; lean_object* v_k_u2082_1193_; lean_object* v_m_u2082_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1214_; 
v_p_1191_ = lean_ctor_get(v_val_1184_, 0);
v_k_u2081_1192_ = lean_ctor_get(v_val_1184_, 1);
v_k_u2082_1193_ = lean_ctor_get(v_val_1184_, 2);
v_m_u2082_1194_ = lean_ctor_get(v_val_1184_, 3);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_val_1184_);
if (v_isSharedCheck_1214_ == 0)
{
v___x_1196_ = v_val_1184_;
v_isShared_1197_ = v_isSharedCheck_1214_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_m_u2082_1194_);
lean_inc(v_k_u2082_1193_);
lean_inc(v_k_u2081_1192_);
lean_inc(v_p_1191_);
lean_dec(v_val_1184_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1214_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; uint8_t v___x_1202_; 
v___x_1198_ = lean_int_mul(v_k_1175_, v_k_u2081_1192_);
lean_dec(v_k_1175_);
v___x_1199_ = lean_nat_to_int(v_val_1187_);
v___x_1200_ = lean_int_emod(v___x_1198_, v___x_1199_);
lean_dec(v___x_1199_);
lean_dec(v___x_1198_);
v___x_1201_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spolM___closed__0, &l_Lean_Grind_CommRing_Poly_spolM___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spolM___closed__0);
v___x_1202_ = lean_int_dec_eq(v___x_1200_, v___x_1201_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1204_; 
lean_dec_ref_known(v___y_1182_, 1);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 2, v_p_1191_);
lean_ctor_set(v___x_1179_, 0, v___x_1200_);
v___x_1204_ = v___x_1179_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v_v_1176_);
lean_ctor_set(v_reuseFailAlloc_1212_, 2, v_p_1191_);
v___x_1204_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1206_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___x_1204_);
v___x_1206_ = v___x_1196_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1204_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_k_u2081_1192_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v_k_u2082_1193_);
lean_ctor_set(v_reuseFailAlloc_1211_, 3, v_m_u2082_1194_);
v___x_1206_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1208_; 
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 0, v___x_1206_);
v___x_1208_ = v___x_1189_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1206_);
v___x_1208_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
uint8_t v_tag_1209_; 
v_tag_1209_ = 0;
struct lean_results_1 _res = {v___x_1208_, v_tag_1209_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1213_; 
lean_dec(v___x_1200_);
lean_del_object(v___x_1196_);
lean_dec(v_m_u2082_1194_);
lean_dec(v_k_u2082_1193_);
lean_dec(v_k_u2081_1192_);
lean_dec_ref(v_p_1191_);
lean_del_object(v___x_1189_);
lean_del_object(v___x_1179_);
lean_dec(v_v_1176_);
v_tag_1213_ = 0;
struct lean_results_1 _res = {v___y_1182_, v_tag_1213_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1238_; 
lean_dec(v___y_1185_);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___y_1182_);
if (v_isSharedCheck_1238_ == 0)
{
lean_object* v_unused_1239_; 
v_unused_1239_ = lean_ctor_get(v___y_1182_, 0);
lean_dec(v_unused_1239_);
v___x_1217_ = v___y_1182_;
v_isShared_1218_ = v_isSharedCheck_1238_;
goto v_resetjp_1216_;
}
else
{
lean_dec(v___y_1182_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1238_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v_p_1219_; lean_object* v_k_u2081_1220_; lean_object* v_k_u2082_1221_; lean_object* v_m_u2082_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1237_; 
v_p_1219_ = lean_ctor_get(v_val_1184_, 0);
v_k_u2081_1220_ = lean_ctor_get(v_val_1184_, 1);
v_k_u2082_1221_ = lean_ctor_get(v_val_1184_, 2);
v_m_u2082_1222_ = lean_ctor_get(v_val_1184_, 3);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_val_1184_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1224_ = v_val_1184_;
v_isShared_1225_ = v_isSharedCheck_1237_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_m_u2082_1222_);
lean_inc(v_k_u2082_1221_);
lean_inc(v_k_u2081_1220_);
lean_inc(v_p_1219_);
lean_dec(v_val_1184_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1237_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; lean_object* v___x_1228_; 
v___x_1226_ = lean_int_mul(v_k_1175_, v_k_u2081_1220_);
lean_dec(v_k_1175_);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 2, v_p_1219_);
lean_ctor_set(v___x_1179_, 0, v___x_1226_);
v___x_1228_ = v___x_1179_;
goto v_reusejp_1227_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1226_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_v_1176_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_p_1219_);
v___x_1228_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1227_;
}
v_reusejp_1227_:
{
lean_object* v___x_1230_; 
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v___x_1228_);
v___x_1230_ = v___x_1224_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_k_u2081_1220_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_k_u2082_1221_);
lean_ctor_set(v_reuseFailAlloc_1235_, 3, v_m_u2082_1222_);
v___x_1230_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
lean_object* v___x_1232_; 
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 0, v___x_1230_);
v___x_1232_ = v___x_1217_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___x_1230_);
v___x_1232_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
uint8_t v_tag_1233_; 
v_tag_1233_ = 0;
struct lean_results_1 _res = {v___x_1232_, v_tag_1233_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1240_; 
lean_dec_ref_known(v___y_1182_, 1);
lean_dec(v_val_1184_);
lean_del_object(v___x_1179_);
lean_dec(v_v_1176_);
lean_dec(v_k_1175_);
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1240_};
return _res;
}
}
else
{
lean_object* v___x_1241_; uint8_t v_tag_1242_; 
lean_dec(v___y_1182_);
lean_del_object(v___x_1179_);
lean_dec(v_v_1176_);
lean_dec(v_k_1175_);
v___x_1241_ = lean_box(0);
v_tag_1242_ = 0;
struct lean_results_1 _res = {v___x_1241_, v_tag_1242_};
return _res;
}
}
else
{
lean_del_object(v___x_1179_);
lean_dec(v_v_1176_);
lean_dec(v_k_1175_);
struct lean_results_1 _res = {v___y_1182_, v___y_1183_};
return _res;
}
}
v___jp_1243_:
{
lean_object* v_m_u2082_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v_g_1247_; lean_object* v___x_1248_; lean_object* v_k_u2081_1249_; lean_object* v___x_1250_; lean_object* v_k_u2082_1251_; lean_object* v___y_1252_; uint8_t v___y_1253_; 
v_m_u2082_1244_ = l_Lean_Grind_CommRing_Mon_div(v_v_1176_, v_m_u2082_1157_);
v___x_1245_ = lean_nat_abs(v_k_1175_);
v___x_1246_ = lean_nat_abs(v_k_u2082_x27_1156_);
v_g_1247_ = lean_nat_gcd(v___x_1245_, v___x_1246_);
lean_dec(v___x_1246_);
lean_dec(v___x_1245_);
v___x_1248_ = lean_nat_to_int(v_g_1247_);
v_k_u2081_1249_ = lean_int_ediv(v_k_u2082_x27_1156_, v___x_1248_);
v___x_1250_ = lean_int_neg(v_k_1175_);
lean_dec(v_k_1175_);
v_k_u2082_1251_ = lean_int_ediv(v___x_1250_, v___x_1248_);
lean_dec(v___x_1248_);
lean_dec(v___x_1250_);
lean_inc(v_m_u2082_1244_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulMonM(v_p_u2082_1158_, v_k_u2082_1251_, v_m_u2082_1244_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1252_ = _res.v0;
v___y_1253_ = _res.v1;
}
if (v___y_1253_ == 0)
{
lean_object* v___y_1254_; uint8_t v___y_1255_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulConstM(v_p_1177_, v_k_u2081_1249_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
lean_object* v___y_1256_; uint8_t v___y_1257_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_combineM(v___y_1252_, v___y_1254_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1256_ = _res.v0;
v___y_1257_ = _res.v1;
}
if (v___y_1257_ == 0)
{
lean_object* v___x_1258_; lean_object* v___x_1259_; uint8_t v_tag_1260_; 
v___x_1258_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1258_, 0, v___y_1256_);
lean_ctor_set(v___x_1258_, 1, v_k_u2081_1249_);
lean_ctor_set(v___x_1258_, 2, v_k_u2082_1251_);
lean_ctor_set(v___x_1258_, 3, v_m_u2082_1244_);
v___x_1259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___x_1259_, v_tag_1260_};
return _res;
}
else
{
uint8_t v_tag_1261_; 
lean_dec(v_k_u2082_1251_);
lean_dec(v_k_u2081_1249_);
lean_dec(v_m_u2082_1244_);
v_tag_1261_ = 1;
struct lean_results_1 _res = {v___y_1256_, v_tag_1261_};
return _res;
}
}
else
{
uint8_t v_tag_1262_; 
lean_dec(v___y_1252_);
lean_dec(v_k_u2082_1251_);
lean_dec(v_k_u2081_1249_);
lean_dec(v_m_u2082_1244_);
v_tag_1262_ = 1;
struct lean_results_1 _res = {v___y_1254_, v_tag_1262_};
return _res;
}
}
else
{
uint8_t v_tag_1263_; 
lean_dec(v_k_u2082_1251_);
lean_dec(v_k_u2081_1249_);
lean_dec(v_m_u2082_1244_);
lean_dec_ref(v_p_1177_);
v_tag_1263_ = 1;
struct lean_results_1 _res = {v___y_1252_, v_tag_1263_};
return _res;
}
}
v___jp_1265_:
{
if (v___x_1264_ == 0)
{
goto v___jp_1181_;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1266_ = lean_nat_abs(v_k_u2082_x27_1156_);
v___x_1267_ = lean_nat_abs(v_k_1175_);
v___x_1268_ = lean_nat_dec_lt(v___x_1266_, v___x_1267_);
lean_dec(v___x_1267_);
lean_dec(v___x_1266_);
if (v___x_1268_ == 0)
{
goto v___jp_1181_;
}
else
{
lean_object* v_m_u2082_1269_; lean_object* v___x_1270_; lean_object* v_k_u2082_1271_; lean_object* v_r_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
lean_del_object(v___x_1179_);
lean_inc(v_v_1176_);
v_m_u2082_1269_ = l_Lean_Grind_CommRing_Mon_div(v_v_1176_, v_m_u2082_1157_);
v___x_1270_ = lean_int_div(v_k_1175_, v_k_u2082_x27_1156_);
v_k_u2082_1271_ = lean_int_neg(v___x_1270_);
lean_dec(v___x_1270_);
v_r_1272_ = lean_int_mod(v_k_1175_, v_k_u2082_x27_1156_);
lean_dec(v_k_1175_);
lean_inc(v_m_u2082_1269_);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_mulMonM(v_p_u2082_1158_, v_k_u2082_1271_, v_m_u2082_1269_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
lean_object* v___y_1275_; uint8_t v___y_1276_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_combineM(v___y_1273_, v_p_1177_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
if (v___y_1276_ == 0)
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v_tag_1281_; 
v___x_1277_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1277_, 0, v_r_1272_);
lean_ctor_set(v___x_1277_, 1, v_v_1176_);
lean_ctor_set(v___x_1277_, 2, v___y_1275_);
v___x_1278_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___closed__0);
v___x_1279_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1277_);
lean_ctor_set(v___x_1279_, 1, v___x_1278_);
lean_ctor_set(v___x_1279_, 2, v_k_u2082_1271_);
lean_ctor_set(v___x_1279_, 3, v_m_u2082_1269_);
v___x_1280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
v_tag_1281_ = 0;
struct lean_results_1 _res = {v___x_1280_, v_tag_1281_};
return _res;
}
else
{
uint8_t v_tag_1282_; 
lean_dec(v_r_1272_);
lean_dec(v_k_u2082_1271_);
lean_dec(v_m_u2082_1269_);
lean_dec(v_v_1176_);
v_tag_1282_ = 1;
struct lean_results_1 _res = {v___y_1275_, v_tag_1282_};
return _res;
}
}
else
{
uint8_t v_tag_1283_; 
lean_dec(v_r_1272_);
lean_dec(v_k_u2082_1271_);
lean_dec(v_m_u2082_1269_);
lean_dec_ref(v_p_1177_);
lean_dec(v_v_1176_);
v_tag_1283_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1283_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f___boxed(lean_object** _args){
lean_object* v_k_u2082_x27_1288_ = _args[0];
lean_object* v_m_u2082_1289_ = _args[1];
lean_object* v_p_u2082_1290_ = _args[2];
lean_object* v_checkCoeff_1291_ = _args[3];
lean_object* v_p_u2081_1292_ = _args[4];
lean_object* v_a_1293_ = _args[5];
lean_object* v_a_1294_ = _args[6];
lean_object* v_a_1295_ = _args[7];
lean_object* v_a_1296_ = _args[8];
lean_object* v_a_1297_ = _args[9];
lean_object* v_a_1298_ = _args[10];
lean_object* v_a_1299_ = _args[11];
lean_object* v_a_1300_ = _args[12];
lean_object* v_a_1301_ = _args[13];
lean_object* v_a_1302_ = _args[14];
lean_object* v_a_1303_ = _args[15];
lean_object* v_a_1304_ = _args[16];
_start:
{
uint8_t v_checkCoeff_boxed_1305_; lean_object* v_res_1306_; 
v_checkCoeff_boxed_1305_ = lean_unbox(v_checkCoeff_1291_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f(v_k_u2082_x27_1288_, v_m_u2082_1289_, v_p_u2082_1290_, v_checkCoeff_boxed_1305_, v_p_u2081_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_);
v_res_1306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1306_, 0, _res.v0);
}
lean_dec(v_a_1303_);
lean_dec_ref(v_a_1302_);
lean_dec(v_a_1301_);
lean_dec_ref(v_a_1300_);
lean_dec(v_a_1299_);
lean_dec_ref(v_a_1298_);
lean_dec(v_a_1297_);
lean_dec_ref(v_a_1296_);
lean_dec(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec(v_k_u2082_x27_1288_);
return v_res_1306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_CommRing_Poly_simpM_x3f(lean_object* v_p_u2081_1307_, lean_object* v_p_u2082_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_){
_start:
{
if (lean_ptr_tag(v_p_u2082_1308_) == 1)
{
lean_object* v_k_1321_; lean_object* v_v_1322_; lean_object* v_p_1323_; lean_object* v___y_1324_; uint8_t v___y_1325_; 
v_k_1321_ = lean_ctor_get(v_p_u2082_1308_, 0);
lean_inc(v_k_1321_);
v_v_1322_ = lean_ctor_get(v_p_u2082_1308_, 1);
lean_inc(v_v_1322_);
v_p_1323_ = lean_ctor_get(v_p_u2082_1308_, 2);
lean_inc_ref(v_p_1323_);
lean_dec_ref_known(v_p_u2082_1308_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_checkCoeffDvd___redArg(v_a_1309_);
v___y_1324_ = _res.v0;
v___y_1325_ = _res.v1;
}
if (v___y_1325_ == 0)
{
lean_object* v___y_1326_; uint8_t v___y_1327_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_noZeroDivisors(v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
if (v___y_1327_ == 0)
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_unbox(v___y_1324_);
if (v___x_1328_ == 0)
{
uint8_t v___x_1329_; lean_object* v___y_1330_; uint8_t v___y_1331_; 
lean_dec(v___y_1326_);
v___x_1329_ = lean_unbox(v___y_1324_);
lean_dec(v___y_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f(v_k_1321_, v_v_1322_, v_p_1323_, v___x_1329_, v_p_u2081_1307_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
lean_dec(v_k_1321_);
struct lean_results_1 _res = {v___y_1330_, v___y_1331_};
return _res;
}
else
{
uint8_t v___x_1332_; 
v___x_1332_ = lean_unbox(v___y_1326_);
lean_dec(v___y_1326_);
if (v___x_1332_ == 0)
{
uint8_t v___x_1333_; lean_object* v___y_1334_; uint8_t v___y_1335_; 
v___x_1333_ = lean_unbox(v___y_1324_);
lean_dec(v___y_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f(v_k_1321_, v_v_1322_, v_p_1323_, v___x_1333_, v_p_u2081_1307_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1334_ = _res.v0;
v___y_1335_ = _res.v1;
}
lean_dec(v_k_1321_);
struct lean_results_1 _res = {v___y_1334_, v___y_1335_};
return _res;
}
else
{
uint8_t v___x_1336_; lean_object* v___y_1337_; uint8_t v___y_1338_; 
lean_dec(v___y_1324_);
v___x_1336_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly_0__Lean_Grind_CommRing_Poly_simpM_x3f_go_x3f(v_k_1321_, v_v_1322_, v_p_1323_, v___x_1336_, v_p_u2081_1307_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
lean_dec(v_k_1321_);
struct lean_results_1 _res = {v___y_1337_, v___y_1338_};
return _res;
}
}
}
else
{
uint8_t v_tag_1339_; 
lean_dec(v___y_1324_);
lean_dec_ref(v_p_1323_);
lean_dec(v_v_1322_);
lean_dec(v_k_1321_);
lean_dec_ref(v_p_u2081_1307_);
v_tag_1339_ = 1;
struct lean_results_1 _res = {v___y_1326_, v_tag_1339_};
return _res;
}
}
else
{
uint8_t v_tag_1340_; 
lean_dec_ref(v_p_1323_);
lean_dec(v_v_1322_);
lean_dec(v_k_1321_);
lean_dec_ref(v_p_u2081_1307_);
v_tag_1340_ = 1;
struct lean_results_1 _res = {v___y_1324_, v_tag_1340_};
return _res;
}
}
else
{
lean_object* v___x_1341_; uint8_t v_tag_1342_; 
lean_dec_ref(v_p_u2082_1308_);
lean_dec_ref(v_p_u2081_1307_);
v___x_1341_ = lean_box(0);
v_tag_1342_ = 0;
struct lean_results_1 _res = {v___x_1341_, v_tag_1342_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_simpM_x3f___boxed(lean_object* v_p_u2081_1343_, lean_object* v_p_u2082_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Poly_simpM_x3f(v_p_u2081_1343_, v_p_u2082_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
lean_dec(v_a_1355_);
lean_dec_ref(v_a_1354_);
lean_dec(v_a_1353_);
lean_dec_ref(v_a_1352_);
lean_dec(v_a_1351_);
lean_dec_ref(v_a_1350_);
lean_dec(v_a_1349_);
lean_dec_ref(v_a_1348_);
lean_dec(v_a_1347_);
lean_dec(v_a_1346_);
lean_dec_ref(v_a_1345_);
return v_res_1357_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_SafePoly(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_SafePoly(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(builtin);
}
#ifdef __cplusplus
}
#endif
