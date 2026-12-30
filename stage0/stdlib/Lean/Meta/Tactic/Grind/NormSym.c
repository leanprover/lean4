// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.NormSym
// Imports: public import Lean.Meta.Tactic.Grind.Types public import Lean.Meta.Sym.Simp.SimpM public import Lean.Meta.Sym.Simp.Theorems import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Tactic.Grind.SimpUtil import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Sym.Simp.Main import Lean.Meta.Sym.Simp.Simproc import Lean.Meta.Sym.Simp.Rewrite import Lean.Meta.Sym.Simp.EvalGround import Lean.Meta.Sym.Simp.Forall import Lean.Meta.Sym.Simp.Arith import Lean.Meta.Sym.Simp.Discharger import Lean.Meta.Tactic.Grind.NormSymProcs import Lean.Meta.Sym.Simp.Reduce public import Lean.Meta.Sym.DSimp import Lean.Meta.Sym.Simp.ControlFlow import Lean.Meta.Sym.Util import Lean.Meta.DiscrTree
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_DSimp_evalGround___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_Decls_toDSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpProj___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_beta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_zeta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_pushNot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceControl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpExistsPropDomain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceProj___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_etaReduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default;
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_Meta_Grind_normSymExt;
lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_beta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_preMatchCond___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_eraseMData___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_zeta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpNatSub(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpExists___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_reduceCtorEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpDIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpOr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_NormSym_simpEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpNatRel___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpArith(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Meta_Grind_symNorm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_simpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getNormSymTheorems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNormSymTheorems___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getNormSymTheorems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNormSymTheorems___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(255) << 1) | 1)),((lean_object*)(((size_t)(65536) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__20(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__1___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__0_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__2___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__1_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__3___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__2_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__4___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__3_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__5___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__4_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__6___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__5_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__6_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__7___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__5_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__7_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__9___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__8_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__10___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__8_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__9_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__11___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__9_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__10_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__12___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__10_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__11_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__13___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__11_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__12_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__13_value;
static const lean_string_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__15_value;
static const lean_string_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Ring"};
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__16_value;
static const lean_string_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "OfSemiring"};
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__17_value;
static const lean_string_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Q"};
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__15_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__16_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__17_value),LEAN_SCALAR_PTR_LITERAL(214, 53, 64, 113, 205, 30, 141, 114)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__18_value),LEAN_SCALAR_PTR_LITERAL(184, 238, 182, 216, 107, 45, 243, 168)}};
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__20 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__20_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(255) << 1) | 1)),((lean_object*)(((size_t)(65536) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__4___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__0_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__5___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__0_value)} };
static const lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_normLegacy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normLegacy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_normSym___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_normSym___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_normSym___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_normSym___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_normSym___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_normSym___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_normSym___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_normSym___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_normSym___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normSym___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_normSym(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normSym___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getNormSymTheorems___redArg(lean_object* v_a_1_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v_env_5_; lean_object* v___x_6_; lean_object* v_ext_7_; lean_object* v_toEnvExtension_8_; lean_object* v_asyncMode_9_; uint8_t v___x_10_; lean_object* v___x_11_; uint8_t v_tag_12_; 
v___x_3_ = l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default;
v___x_4_ = lean_st_ref_get(v_a_1_);
v_env_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc_ref(v_env_5_);
lean_dec(v___x_4_);
v___x_6_ = l_Lean_Meta_Grind_normSymExt;
v_ext_7_ = lean_ctor_get(v___x_6_, 1);
v_toEnvExtension_8_ = lean_ctor_get(v_ext_7_, 0);
v_asyncMode_9_ = lean_ctor_get(v_toEnvExtension_8_, 2);
v___x_10_ = 0;
v___x_11_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3_, v___x_6_, v_env_5_, v_asyncMode_9_, v___x_10_);
lean_dec_ref(v_env_5_);
v_tag_12_ = 0;
struct lean_results_1 _res = {v___x_11_, v_tag_12_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNormSymTheorems___redArg___boxed(lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_res_15_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getNormSymTheorems___redArg(v_a_13_);
v_res_15_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_15_, 0, _res.v0);
}
lean_dec(v_a_13_);
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getNormSymTheorems(lean_object* v_a_16_, lean_object* v_a_17_){
_start:
{
return l_Lean_Meta_Grind_getNormSymTheorems___redArg(v_a_17_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNormSymTheorems___boxed(lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getNormSymTheorems(v_a_21_, v_a_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__0(lean_object* v_x_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v___y_37_; uint8_t v___y_38_; 
lean_inc_ref(v___y_26_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_reduceControl(v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
if (lean_obj_tag(v___y_37_) == 0)
{
uint8_t v_done_39_; 
v_done_39_ = lean_ctor_get_uint8(v___y_37_, 0);
if (v_done_39_ == 0)
{
uint8_t v_contextDependent_40_; lean_object* v___y_41_; uint8_t v___y_42_; 
v_contextDependent_40_ = lean_ctor_get_uint8(v___y_37_, 1);
lean_dec_ref_known(v___y_37_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpExistsPropDomain(v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v___y_41_ = _res.v0;
v___y_42_ = _res.v1;
}
lean_dec_ref(v___y_26_);
if (v___y_42_ == 0)
{
uint8_t v___y_44_; 
if (v_contextDependent_40_ == 0)
{
struct lean_results_1 _res = {v___y_41_, v___y_42_};
return _res;
}
else
{
if (lean_obj_tag(v___y_41_) == 0)
{
uint8_t v_contextDependent_47_; 
v_contextDependent_47_ = lean_ctor_get_uint8(v___y_41_, 1);
v___y_44_ = v_contextDependent_47_;
goto v___jp_43_;
}
else
{
uint8_t v_contextDependent_48_; 
v_contextDependent_48_ = lean_ctor_get_uint8(v___y_41_, sizeof(void*)*2 + 1);
v___y_44_ = v_contextDependent_48_;
goto v___jp_43_;
}
}
v___jp_43_:
{
if (v___y_44_ == 0)
{
lean_object* v___x_45_; uint8_t v_tag_46_; 
v___x_45_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_41_);
v_tag_46_ = 0;
struct lean_results_1 _res = {v___x_45_, v_tag_46_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_41_, v___y_42_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_41_, v___y_42_};
return _res;
}
}
else
{
lean_dec_ref(v___y_26_);
struct lean_results_1 _res = {v___y_37_, v___y_38_};
return _res;
}
}
else
{
uint8_t v_done_49_; 
v_done_49_ = lean_ctor_get_uint8(v___y_37_, sizeof(void*)*2);
if (v_done_49_ == 0)
{
lean_object* v_e_x27_50_; lean_object* v_proof_51_; uint8_t v_contextDependent_52_; lean_object* v___x_54_; uint8_t v_isShared_55_; uint8_t v_isSharedCheck_83_; 
v_e_x27_50_ = lean_ctor_get(v___y_37_, 0);
v_proof_51_ = lean_ctor_get(v___y_37_, 1);
v_contextDependent_52_ = lean_ctor_get_uint8(v___y_37_, sizeof(void*)*2 + 1);
v_isSharedCheck_83_ = !lean_is_exclusive(v___y_37_);
if (v_isSharedCheck_83_ == 0)
{
v___x_54_ = v___y_37_;
v_isShared_55_ = v_isSharedCheck_83_;
goto v_resetjp_53_;
}
else
{
lean_inc(v_proof_51_);
lean_inc(v_e_x27_50_);
lean_dec(v___y_37_);
v___x_54_ = lean_box(0);
v_isShared_55_ = v_isSharedCheck_83_;
goto v_resetjp_53_;
}
v_resetjp_53_:
{
lean_object* v___y_56_; uint8_t v___y_57_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpExistsPropDomain(v_e_x27_50_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v___y_56_ = _res.v0;
v___y_57_ = _res.v1;
}
if (v___y_57_ == 0)
{
if (lean_obj_tag(v___y_56_) == 0)
{
uint8_t v_done_58_; uint8_t v_contextDependent_59_; uint8_t v___y_61_; 
lean_dec_ref(v___y_26_);
v_done_58_ = lean_ctor_get_uint8(v___y_56_, 0);
v_contextDependent_59_ = lean_ctor_get_uint8(v___y_56_, 1);
lean_dec_ref_known(v___y_56_, 0);
if (v_contextDependent_52_ == 0)
{
v___y_61_ = v_contextDependent_59_;
goto v___jp_60_;
}
else
{
v___y_61_ = v_contextDependent_52_;
goto v___jp_60_;
}
v___jp_60_:
{
lean_object* v___x_63_; 
if (v_isShared_55_ == 0)
{
v___x_63_ = v___x_54_;
goto v_reusejp_62_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_e_x27_50_);
lean_ctor_set(v_reuseFailAlloc_65_, 1, v_proof_51_);
v___x_63_ = v_reuseFailAlloc_65_;
goto v_reusejp_62_;
}
v_reusejp_62_:
{
uint8_t v_tag_64_; 
lean_ctor_set_uint8(v___x_63_, sizeof(void*)*2, v_done_58_);
lean_ctor_set_uint8(v___x_63_, sizeof(void*)*2 + 1, v___y_61_);
v_tag_64_ = 0;
struct lean_results_1 _res = {v___x_63_, v_tag_64_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_66_; lean_object* v_proof_67_; uint8_t v_done_68_; uint8_t v_contextDependent_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_82_; 
lean_del_object(v___x_54_);
v_e_x27_66_ = lean_ctor_get(v___y_56_, 0);
v_proof_67_ = lean_ctor_get(v___y_56_, 1);
v_done_68_ = lean_ctor_get_uint8(v___y_56_, sizeof(void*)*2);
v_contextDependent_69_ = lean_ctor_get_uint8(v___y_56_, sizeof(void*)*2 + 1);
v_isSharedCheck_82_ = !lean_is_exclusive(v___y_56_);
if (v_isSharedCheck_82_ == 0)
{
v___x_71_ = v___y_56_;
v_isShared_72_ = v_isSharedCheck_82_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_proof_67_);
lean_inc(v_e_x27_66_);
lean_dec(v___y_56_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_82_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v___y_73_; uint8_t v___y_74_; 
lean_inc_ref(v_e_x27_66_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_26_, v_e_x27_50_, v_proof_51_, v_e_x27_66_, v_proof_67_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v___y_73_ = _res.v0;
v___y_74_ = _res.v1;
}
if (v___y_74_ == 0)
{
uint8_t v___y_76_; 
if (v_contextDependent_52_ == 0)
{
v___y_76_ = v_contextDependent_69_;
goto v___jp_75_;
}
else
{
v___y_76_ = v_contextDependent_52_;
goto v___jp_75_;
}
v___jp_75_:
{
lean_object* v___x_78_; 
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 1, v___y_73_);
v___x_78_ = v___x_71_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v_e_x27_66_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v___y_73_);
lean_ctor_set_uint8(v_reuseFailAlloc_80_, sizeof(void*)*2, v_done_68_);
v___x_78_ = v_reuseFailAlloc_80_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
uint8_t v_tag_79_; 
lean_ctor_set_uint8(v___x_78_, sizeof(void*)*2 + 1, v___y_76_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
}
else
{
uint8_t v_tag_81_; 
lean_del_object(v___x_71_);
lean_dec_ref(v_e_x27_66_);
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_73_, v_tag_81_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_54_);
lean_dec_ref(v_proof_51_);
lean_dec_ref(v_e_x27_50_);
lean_dec_ref(v___y_26_);
struct lean_results_1 _res = {v___y_56_, v___y_57_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_26_);
struct lean_results_1 _res = {v___y_37_, v___y_38_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_26_);
struct lean_results_1 _res = {v___y_37_, v___y_38_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__0___boxed(lean_object* v_x_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__0(v_x_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__1(lean_object* v___f_97_, lean_object* v_x_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v___x_110_; lean_object* v___y_111_; uint8_t v___y_112_; 
v___x_110_ = lean_box(0);
lean_inc_ref(v___y_99_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_reduceProj___redArg(v___y_99_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
if (lean_obj_tag(v___y_111_) == 0)
{
uint8_t v_done_113_; 
v_done_113_ = lean_ctor_get_uint8(v___y_111_, 0);
if (v_done_113_ == 0)
{
uint8_t v_contextDependent_114_; lean_object* v___x_115_; 
v_contextDependent_114_ = lean_ctor_get_uint8(v___y_111_, 1);
lean_dec_ref_known(v___y_111_, 0);
lean_inc(v___y_108_);
lean_inc_ref(v___y_107_);
lean_inc(v___y_106_);
lean_inc_ref(v___y_105_);
lean_inc(v___y_104_);
lean_inc_ref(v___y_103_);
lean_inc(v___y_102_);
lean_inc_ref(v___y_101_);
lean_inc(v___y_100_);
v___x_115_ = lean_apply_12(v___f_97_, v___x_110_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, lean_box(0));
if (lean_ptr_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; uint8_t v___y_118_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_a_116_);
if (v_contextDependent_114_ == 0)
{
lean_dec(v_a_116_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_115_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_115_);
lean_dec_ref(v___x_115_);
return _res;
}
else
{
if (lean_obj_tag(v_a_116_) == 0)
{
uint8_t v_contextDependent_121_; 
v_contextDependent_121_ = lean_ctor_get_uint8(v_a_116_, 1);
v___y_118_ = v_contextDependent_121_;
goto v___jp_117_;
}
else
{
uint8_t v_contextDependent_122_; 
v_contextDependent_122_ = lean_ctor_get_uint8(v_a_116_, sizeof(void*)*2 + 1);
v___y_118_ = v_contextDependent_122_;
goto v___jp_117_;
}
}
v___jp_117_:
{
if (v___y_118_ == 0)
{
lean_object* v___x_119_; uint8_t v_tag_120_; 
lean_dec_ref_known(v___x_115_, 1);
v___x_119_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_116_);
v_tag_120_ = 0;
struct lean_results_1 _res = {v___x_119_, v_tag_120_};
return _res;
}
else
{
lean_dec(v_a_116_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_115_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_115_);
lean_dec_ref(v___x_115_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_115_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_115_);
lean_dec_ref(v___x_115_);
return _res;
}
}
else
{
lean_dec_ref(v___y_99_);
lean_dec_ref(v___f_97_);
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
}
else
{
uint8_t v_done_123_; 
v_done_123_ = lean_ctor_get_uint8(v___y_111_, sizeof(void*)*2);
if (v_done_123_ == 0)
{
lean_object* v_e_x27_124_; lean_object* v_proof_125_; uint8_t v_contextDependent_126_; lean_object* v___x_128_; uint8_t v_isShared_129_; uint8_t v_isSharedCheck_157_; 
v_e_x27_124_ = lean_ctor_get(v___y_111_, 0);
v_proof_125_ = lean_ctor_get(v___y_111_, 1);
v_contextDependent_126_ = lean_ctor_get_uint8(v___y_111_, sizeof(void*)*2 + 1);
v_isSharedCheck_157_ = !lean_is_exclusive(v___y_111_);
if (v_isSharedCheck_157_ == 0)
{
v___x_128_ = v___y_111_;
v_isShared_129_ = v_isSharedCheck_157_;
goto v_resetjp_127_;
}
else
{
lean_inc(v_proof_125_);
lean_inc(v_e_x27_124_);
lean_dec(v___y_111_);
v___x_128_ = lean_box(0);
v_isShared_129_ = v_isSharedCheck_157_;
goto v_resetjp_127_;
}
v_resetjp_127_:
{
lean_object* v___x_130_; 
lean_inc(v___y_108_);
lean_inc_ref(v___y_107_);
lean_inc(v___y_106_);
lean_inc_ref(v___y_105_);
lean_inc(v___y_104_);
lean_inc_ref(v___y_103_);
lean_inc(v___y_102_);
lean_inc_ref(v___y_101_);
lean_inc(v___y_100_);
lean_inc_ref(v_e_x27_124_);
v___x_130_ = lean_apply_12(v___f_97_, v___x_110_, v_e_x27_124_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, lean_box(0));
if (lean_ptr_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc(v_a_131_);
lean_dec_ref_known(v___x_130_, 1);
if (lean_obj_tag(v_a_131_) == 0)
{
uint8_t v_done_132_; uint8_t v_contextDependent_133_; uint8_t v___y_135_; 
lean_dec_ref(v___y_99_);
v_done_132_ = lean_ctor_get_uint8(v_a_131_, 0);
v_contextDependent_133_ = lean_ctor_get_uint8(v_a_131_, 1);
lean_dec_ref_known(v_a_131_, 0);
if (v_contextDependent_126_ == 0)
{
v___y_135_ = v_contextDependent_133_;
goto v___jp_134_;
}
else
{
v___y_135_ = v_contextDependent_126_;
goto v___jp_134_;
}
v___jp_134_:
{
lean_object* v___x_137_; 
if (v_isShared_129_ == 0)
{
v___x_137_ = v___x_128_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_e_x27_124_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_proof_125_);
v___x_137_ = v_reuseFailAlloc_139_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
uint8_t v_tag_138_; 
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*2, v_done_132_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*2 + 1, v___y_135_);
v_tag_138_ = 0;
struct lean_results_1 _res = {v___x_137_, v_tag_138_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_140_; lean_object* v_proof_141_; uint8_t v_done_142_; uint8_t v_contextDependent_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_156_; 
lean_del_object(v___x_128_);
v_e_x27_140_ = lean_ctor_get(v_a_131_, 0);
v_proof_141_ = lean_ctor_get(v_a_131_, 1);
v_done_142_ = lean_ctor_get_uint8(v_a_131_, sizeof(void*)*2);
v_contextDependent_143_ = lean_ctor_get_uint8(v_a_131_, sizeof(void*)*2 + 1);
v_isSharedCheck_156_ = !lean_is_exclusive(v_a_131_);
if (v_isSharedCheck_156_ == 0)
{
v___x_145_ = v_a_131_;
v_isShared_146_ = v_isSharedCheck_156_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_proof_141_);
lean_inc(v_e_x27_140_);
lean_dec(v_a_131_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_156_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v___y_147_; uint8_t v___y_148_; 
lean_inc_ref(v_e_x27_140_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_99_, v_e_x27_124_, v_proof_125_, v_e_x27_140_, v_proof_141_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v___y_147_ = _res.v0;
v___y_148_ = _res.v1;
}
if (v___y_148_ == 0)
{
uint8_t v___y_150_; 
if (v_contextDependent_126_ == 0)
{
v___y_150_ = v_contextDependent_143_;
goto v___jp_149_;
}
else
{
v___y_150_ = v_contextDependent_126_;
goto v___jp_149_;
}
v___jp_149_:
{
lean_object* v___x_152_; 
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 1, v___y_147_);
v___x_152_ = v___x_145_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_e_x27_140_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v___y_147_);
lean_ctor_set_uint8(v_reuseFailAlloc_154_, sizeof(void*)*2, v_done_142_);
v___x_152_ = v_reuseFailAlloc_154_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
uint8_t v_tag_153_; 
lean_ctor_set_uint8(v___x_152_, sizeof(void*)*2 + 1, v___y_150_);
v_tag_153_ = 0;
struct lean_results_1 _res = {v___x_152_, v_tag_153_};
return _res;
}
}
}
else
{
uint8_t v_tag_155_; 
lean_del_object(v___x_145_);
lean_dec_ref(v_e_x27_140_);
v_tag_155_ = 1;
struct lean_results_1 _res = {v___y_147_, v_tag_155_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_128_);
lean_dec_ref(v_proof_125_);
lean_dec_ref(v_e_x27_124_);
lean_dec_ref(v___y_99_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_130_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_130_);
lean_dec_ref(v___x_130_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_99_);
lean_dec_ref(v___f_97_);
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_99_);
lean_dec_ref(v___f_97_);
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__1___boxed(lean_object* v___f_158_, lean_object* v_x_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_){
_start:
{
lean_object* v_res_171_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__1(v___f_158_, v_x_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
return v_res_171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__2(lean_object* v___f_172_, lean_object* v_x_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v___x_185_; lean_object* v___y_186_; uint8_t v___y_187_; 
v___x_185_ = lean_box(0);
lean_inc_ref(v___y_174_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_etaReduce(v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_);
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
if (v___y_187_ == 0)
{
if (lean_obj_tag(v___y_186_) == 0)
{
uint8_t v_done_188_; 
v_done_188_ = lean_ctor_get_uint8(v___y_186_, 0);
if (v_done_188_ == 0)
{
uint8_t v_contextDependent_189_; lean_object* v___x_190_; 
v_contextDependent_189_ = lean_ctor_get_uint8(v___y_186_, 1);
lean_dec_ref_known(v___y_186_, 0);
lean_inc(v___y_183_);
lean_inc_ref(v___y_182_);
lean_inc(v___y_181_);
lean_inc_ref(v___y_180_);
lean_inc(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
lean_inc_ref(v___y_176_);
lean_inc(v___y_175_);
v___x_190_ = lean_apply_12(v___f_172_, v___x_185_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, lean_box(0));
if (lean_ptr_tag(v___x_190_) == 0)
{
lean_object* v_a_191_; uint8_t v___y_193_; 
v_a_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_a_191_);
if (v_contextDependent_189_ == 0)
{
lean_dec(v_a_191_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_190_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_190_);
lean_dec_ref(v___x_190_);
return _res;
}
else
{
if (lean_obj_tag(v_a_191_) == 0)
{
uint8_t v_contextDependent_196_; 
v_contextDependent_196_ = lean_ctor_get_uint8(v_a_191_, 1);
v___y_193_ = v_contextDependent_196_;
goto v___jp_192_;
}
else
{
uint8_t v_contextDependent_197_; 
v_contextDependent_197_ = lean_ctor_get_uint8(v_a_191_, sizeof(void*)*2 + 1);
v___y_193_ = v_contextDependent_197_;
goto v___jp_192_;
}
}
v___jp_192_:
{
if (v___y_193_ == 0)
{
lean_object* v___x_194_; uint8_t v_tag_195_; 
lean_dec_ref_known(v___x_190_, 1);
v___x_194_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_191_);
v_tag_195_ = 0;
struct lean_results_1 _res = {v___x_194_, v_tag_195_};
return _res;
}
else
{
lean_dec(v_a_191_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_190_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_190_);
lean_dec_ref(v___x_190_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_190_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_190_);
lean_dec_ref(v___x_190_);
return _res;
}
}
else
{
lean_dec_ref(v___y_174_);
lean_dec_ref(v___f_172_);
struct lean_results_1 _res = {v___y_186_, v___y_187_};
return _res;
}
}
else
{
uint8_t v_done_198_; 
v_done_198_ = lean_ctor_get_uint8(v___y_186_, sizeof(void*)*2);
if (v_done_198_ == 0)
{
lean_object* v_e_x27_199_; lean_object* v_proof_200_; uint8_t v_contextDependent_201_; lean_object* v___x_203_; uint8_t v_isShared_204_; uint8_t v_isSharedCheck_232_; 
v_e_x27_199_ = lean_ctor_get(v___y_186_, 0);
v_proof_200_ = lean_ctor_get(v___y_186_, 1);
v_contextDependent_201_ = lean_ctor_get_uint8(v___y_186_, sizeof(void*)*2 + 1);
v_isSharedCheck_232_ = !lean_is_exclusive(v___y_186_);
if (v_isSharedCheck_232_ == 0)
{
v___x_203_ = v___y_186_;
v_isShared_204_ = v_isSharedCheck_232_;
goto v_resetjp_202_;
}
else
{
lean_inc(v_proof_200_);
lean_inc(v_e_x27_199_);
lean_dec(v___y_186_);
v___x_203_ = lean_box(0);
v_isShared_204_ = v_isSharedCheck_232_;
goto v_resetjp_202_;
}
v_resetjp_202_:
{
lean_object* v___x_205_; 
lean_inc(v___y_183_);
lean_inc_ref(v___y_182_);
lean_inc(v___y_181_);
lean_inc_ref(v___y_180_);
lean_inc(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
lean_inc_ref(v___y_176_);
lean_inc(v___y_175_);
lean_inc_ref(v_e_x27_199_);
v___x_205_ = lean_apply_12(v___f_172_, v___x_185_, v_e_x27_199_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, lean_box(0));
if (lean_ptr_tag(v___x_205_) == 0)
{
lean_object* v_a_206_; 
v_a_206_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_a_206_);
lean_dec_ref_known(v___x_205_, 1);
if (lean_obj_tag(v_a_206_) == 0)
{
uint8_t v_done_207_; uint8_t v_contextDependent_208_; uint8_t v___y_210_; 
lean_dec_ref(v___y_174_);
v_done_207_ = lean_ctor_get_uint8(v_a_206_, 0);
v_contextDependent_208_ = lean_ctor_get_uint8(v_a_206_, 1);
lean_dec_ref_known(v_a_206_, 0);
if (v_contextDependent_201_ == 0)
{
v___y_210_ = v_contextDependent_208_;
goto v___jp_209_;
}
else
{
v___y_210_ = v_contextDependent_201_;
goto v___jp_209_;
}
v___jp_209_:
{
lean_object* v___x_212_; 
if (v_isShared_204_ == 0)
{
v___x_212_ = v___x_203_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v_e_x27_199_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v_proof_200_);
v___x_212_ = v_reuseFailAlloc_214_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
uint8_t v_tag_213_; 
lean_ctor_set_uint8(v___x_212_, sizeof(void*)*2, v_done_207_);
lean_ctor_set_uint8(v___x_212_, sizeof(void*)*2 + 1, v___y_210_);
v_tag_213_ = 0;
struct lean_results_1 _res = {v___x_212_, v_tag_213_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_215_; lean_object* v_proof_216_; uint8_t v_done_217_; uint8_t v_contextDependent_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_231_; 
lean_del_object(v___x_203_);
v_e_x27_215_ = lean_ctor_get(v_a_206_, 0);
v_proof_216_ = lean_ctor_get(v_a_206_, 1);
v_done_217_ = lean_ctor_get_uint8(v_a_206_, sizeof(void*)*2);
v_contextDependent_218_ = lean_ctor_get_uint8(v_a_206_, sizeof(void*)*2 + 1);
v_isSharedCheck_231_ = !lean_is_exclusive(v_a_206_);
if (v_isSharedCheck_231_ == 0)
{
v___x_220_ = v_a_206_;
v_isShared_221_ = v_isSharedCheck_231_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_proof_216_);
lean_inc(v_e_x27_215_);
lean_dec(v_a_206_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_231_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___y_222_; uint8_t v___y_223_; 
lean_inc_ref(v_e_x27_215_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_174_, v_e_x27_199_, v_proof_200_, v_e_x27_215_, v_proof_216_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
if (v___y_223_ == 0)
{
uint8_t v___y_225_; 
if (v_contextDependent_201_ == 0)
{
v___y_225_ = v_contextDependent_218_;
goto v___jp_224_;
}
else
{
v___y_225_ = v_contextDependent_201_;
goto v___jp_224_;
}
v___jp_224_:
{
lean_object* v___x_227_; 
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 1, v___y_222_);
v___x_227_ = v___x_220_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_e_x27_215_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v___y_222_);
lean_ctor_set_uint8(v_reuseFailAlloc_229_, sizeof(void*)*2, v_done_217_);
v___x_227_ = v_reuseFailAlloc_229_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
uint8_t v_tag_228_; 
lean_ctor_set_uint8(v___x_227_, sizeof(void*)*2 + 1, v___y_225_);
v_tag_228_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
}
}
else
{
uint8_t v_tag_230_; 
lean_del_object(v___x_220_);
lean_dec_ref(v_e_x27_215_);
v_tag_230_ = 1;
struct lean_results_1 _res = {v___y_222_, v_tag_230_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_203_);
lean_dec_ref(v_proof_200_);
lean_dec_ref(v_e_x27_199_);
lean_dec_ref(v___y_174_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_205_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_205_);
lean_dec_ref(v___x_205_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_174_);
lean_dec_ref(v___f_172_);
struct lean_results_1 _res = {v___y_186_, v___y_187_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_174_);
lean_dec_ref(v___f_172_);
struct lean_results_1 _res = {v___y_186_, v___y_187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__2___boxed(lean_object* v___f_233_, lean_object* v_x_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__2(v___f_233_, v_x_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
lean_dec(v___y_236_);
return v_res_246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__3(lean_object* v___f_247_, lean_object* v_x_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_){
_start:
{
lean_object* v___x_260_; lean_object* v___y_261_; uint8_t v___y_262_; 
v___x_260_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_beta___redArg(v___y_249_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
if (lean_obj_tag(v___y_261_) == 0)
{
uint8_t v_done_263_; 
v_done_263_ = lean_ctor_get_uint8(v___y_261_, 0);
if (v_done_263_ == 0)
{
uint8_t v_contextDependent_264_; lean_object* v___x_265_; 
v_contextDependent_264_ = lean_ctor_get_uint8(v___y_261_, 1);
lean_dec_ref_known(v___y_261_, 0);
lean_inc(v___y_258_);
lean_inc_ref(v___y_257_);
lean_inc(v___y_256_);
lean_inc_ref(v___y_255_);
lean_inc(v___y_254_);
lean_inc_ref(v___y_253_);
lean_inc(v___y_252_);
lean_inc_ref(v___y_251_);
lean_inc(v___y_250_);
v___x_265_ = lean_apply_12(v___f_247_, v___x_260_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, lean_box(0));
if (lean_ptr_tag(v___x_265_) == 0)
{
lean_object* v_a_266_; uint8_t v___y_268_; 
v_a_266_ = lean_ctor_get(v___x_265_, 0);
lean_inc(v_a_266_);
if (v_contextDependent_264_ == 0)
{
lean_dec(v_a_266_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_265_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_265_);
lean_dec_ref(v___x_265_);
return _res;
}
else
{
if (lean_obj_tag(v_a_266_) == 0)
{
uint8_t v_contextDependent_271_; 
v_contextDependent_271_ = lean_ctor_get_uint8(v_a_266_, 1);
v___y_268_ = v_contextDependent_271_;
goto v___jp_267_;
}
else
{
uint8_t v_contextDependent_272_; 
v_contextDependent_272_ = lean_ctor_get_uint8(v_a_266_, sizeof(void*)*2 + 1);
v___y_268_ = v_contextDependent_272_;
goto v___jp_267_;
}
}
v___jp_267_:
{
if (v___y_268_ == 0)
{
lean_object* v___x_269_; uint8_t v_tag_270_; 
lean_dec_ref_known(v___x_265_, 1);
v___x_269_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_266_);
v_tag_270_ = 0;
struct lean_results_1 _res = {v___x_269_, v_tag_270_};
return _res;
}
else
{
lean_dec(v_a_266_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_265_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_265_);
lean_dec_ref(v___x_265_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_265_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_265_);
lean_dec_ref(v___x_265_);
return _res;
}
}
else
{
lean_dec_ref(v___y_249_);
lean_dec_ref(v___f_247_);
struct lean_results_1 _res = {v___y_261_, v___y_262_};
return _res;
}
}
else
{
uint8_t v_done_273_; 
v_done_273_ = lean_ctor_get_uint8(v___y_261_, sizeof(void*)*2);
if (v_done_273_ == 0)
{
lean_object* v_e_x27_274_; lean_object* v_proof_275_; uint8_t v_contextDependent_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_307_; 
v_e_x27_274_ = lean_ctor_get(v___y_261_, 0);
v_proof_275_ = lean_ctor_get(v___y_261_, 1);
v_contextDependent_276_ = lean_ctor_get_uint8(v___y_261_, sizeof(void*)*2 + 1);
v_isSharedCheck_307_ = !lean_is_exclusive(v___y_261_);
if (v_isSharedCheck_307_ == 0)
{
v___x_278_ = v___y_261_;
v_isShared_279_ = v_isSharedCheck_307_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_proof_275_);
lean_inc(v_e_x27_274_);
lean_dec(v___y_261_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_307_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_280_; 
lean_inc(v___y_258_);
lean_inc_ref(v___y_257_);
lean_inc(v___y_256_);
lean_inc_ref(v___y_255_);
lean_inc(v___y_254_);
lean_inc_ref(v___y_253_);
lean_inc(v___y_252_);
lean_inc_ref(v___y_251_);
lean_inc(v___y_250_);
lean_inc_ref(v_e_x27_274_);
v___x_280_ = lean_apply_12(v___f_247_, v___x_260_, v_e_x27_274_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, lean_box(0));
if (lean_ptr_tag(v___x_280_) == 0)
{
lean_object* v_a_281_; 
v_a_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc(v_a_281_);
lean_dec_ref_known(v___x_280_, 1);
if (lean_obj_tag(v_a_281_) == 0)
{
uint8_t v_done_282_; uint8_t v_contextDependent_283_; uint8_t v___y_285_; 
lean_dec_ref(v___y_249_);
v_done_282_ = lean_ctor_get_uint8(v_a_281_, 0);
v_contextDependent_283_ = lean_ctor_get_uint8(v_a_281_, 1);
lean_dec_ref_known(v_a_281_, 0);
if (v_contextDependent_276_ == 0)
{
v___y_285_ = v_contextDependent_283_;
goto v___jp_284_;
}
else
{
v___y_285_ = v_contextDependent_276_;
goto v___jp_284_;
}
v___jp_284_:
{
lean_object* v___x_287_; 
if (v_isShared_279_ == 0)
{
v___x_287_ = v___x_278_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_e_x27_274_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_proof_275_);
v___x_287_ = v_reuseFailAlloc_289_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
uint8_t v_tag_288_; 
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*2, v_done_282_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*2 + 1, v___y_285_);
v_tag_288_ = 0;
struct lean_results_1 _res = {v___x_287_, v_tag_288_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_290_; lean_object* v_proof_291_; uint8_t v_done_292_; uint8_t v_contextDependent_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_306_; 
lean_del_object(v___x_278_);
v_e_x27_290_ = lean_ctor_get(v_a_281_, 0);
v_proof_291_ = lean_ctor_get(v_a_281_, 1);
v_done_292_ = lean_ctor_get_uint8(v_a_281_, sizeof(void*)*2);
v_contextDependent_293_ = lean_ctor_get_uint8(v_a_281_, sizeof(void*)*2 + 1);
v_isSharedCheck_306_ = !lean_is_exclusive(v_a_281_);
if (v_isSharedCheck_306_ == 0)
{
v___x_295_ = v_a_281_;
v_isShared_296_ = v_isSharedCheck_306_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_proof_291_);
lean_inc(v_e_x27_290_);
lean_dec(v_a_281_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_306_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___y_297_; uint8_t v___y_298_; 
lean_inc_ref(v_e_x27_290_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_249_, v_e_x27_274_, v_proof_275_, v_e_x27_290_, v_proof_291_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
if (v___y_298_ == 0)
{
uint8_t v___y_300_; 
if (v_contextDependent_276_ == 0)
{
v___y_300_ = v_contextDependent_293_;
goto v___jp_299_;
}
else
{
v___y_300_ = v_contextDependent_276_;
goto v___jp_299_;
}
v___jp_299_:
{
lean_object* v___x_302_; 
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 1, v___y_297_);
v___x_302_ = v___x_295_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_e_x27_290_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v___y_297_);
lean_ctor_set_uint8(v_reuseFailAlloc_304_, sizeof(void*)*2, v_done_292_);
v___x_302_ = v_reuseFailAlloc_304_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
uint8_t v_tag_303_; 
lean_ctor_set_uint8(v___x_302_, sizeof(void*)*2 + 1, v___y_300_);
v_tag_303_ = 0;
struct lean_results_1 _res = {v___x_302_, v_tag_303_};
return _res;
}
}
}
else
{
uint8_t v_tag_305_; 
lean_del_object(v___x_295_);
lean_dec_ref(v_e_x27_290_);
v_tag_305_ = 1;
struct lean_results_1 _res = {v___y_297_, v_tag_305_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_278_);
lean_dec_ref(v_proof_275_);
lean_dec_ref(v_e_x27_274_);
lean_dec_ref(v___y_249_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_280_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_280_);
lean_dec_ref(v___x_280_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_249_);
lean_dec_ref(v___f_247_);
struct lean_results_1 _res = {v___y_261_, v___y_262_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_249_);
lean_dec_ref(v___f_247_);
struct lean_results_1 _res = {v___y_261_, v___y_262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__3___boxed(lean_object* v___f_308_, lean_object* v_x_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__3(v___f_308_, v_x_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
return v_res_321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__4(lean_object* v___f_322_, lean_object* v_x_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
lean_object* v___x_335_; lean_object* v___y_336_; uint8_t v___y_337_; 
v___x_335_ = lean_box(0);
lean_inc_ref(v___y_324_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpMatchDiscrsOnly(v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v___y_336_ = _res.v0;
v___y_337_ = _res.v1;
}
if (v___y_337_ == 0)
{
if (lean_obj_tag(v___y_336_) == 0)
{
uint8_t v_done_338_; 
v_done_338_ = lean_ctor_get_uint8(v___y_336_, 0);
if (v_done_338_ == 0)
{
uint8_t v_contextDependent_339_; lean_object* v___x_340_; 
v_contextDependent_339_ = lean_ctor_get_uint8(v___y_336_, 1);
lean_dec_ref_known(v___y_336_, 0);
lean_inc(v___y_333_);
lean_inc_ref(v___y_332_);
lean_inc(v___y_331_);
lean_inc_ref(v___y_330_);
lean_inc(v___y_329_);
lean_inc_ref(v___y_328_);
lean_inc(v___y_327_);
lean_inc_ref(v___y_326_);
lean_inc(v___y_325_);
v___x_340_ = lean_apply_12(v___f_322_, v___x_335_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, lean_box(0));
if (lean_ptr_tag(v___x_340_) == 0)
{
lean_object* v_a_341_; uint8_t v___y_343_; 
v_a_341_ = lean_ctor_get(v___x_340_, 0);
lean_inc(v_a_341_);
if (v_contextDependent_339_ == 0)
{
lean_dec(v_a_341_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_340_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_340_);
lean_dec_ref(v___x_340_);
return _res;
}
else
{
if (lean_obj_tag(v_a_341_) == 0)
{
uint8_t v_contextDependent_346_; 
v_contextDependent_346_ = lean_ctor_get_uint8(v_a_341_, 1);
v___y_343_ = v_contextDependent_346_;
goto v___jp_342_;
}
else
{
uint8_t v_contextDependent_347_; 
v_contextDependent_347_ = lean_ctor_get_uint8(v_a_341_, sizeof(void*)*2 + 1);
v___y_343_ = v_contextDependent_347_;
goto v___jp_342_;
}
}
v___jp_342_:
{
if (v___y_343_ == 0)
{
lean_object* v___x_344_; uint8_t v_tag_345_; 
lean_dec_ref_known(v___x_340_, 1);
v___x_344_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_341_);
v_tag_345_ = 0;
struct lean_results_1 _res = {v___x_344_, v_tag_345_};
return _res;
}
else
{
lean_dec(v_a_341_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_340_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_340_);
lean_dec_ref(v___x_340_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_340_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_340_);
lean_dec_ref(v___x_340_);
return _res;
}
}
else
{
lean_dec_ref(v___y_324_);
lean_dec_ref(v___f_322_);
struct lean_results_1 _res = {v___y_336_, v___y_337_};
return _res;
}
}
else
{
uint8_t v_done_348_; 
v_done_348_ = lean_ctor_get_uint8(v___y_336_, sizeof(void*)*2);
if (v_done_348_ == 0)
{
lean_object* v_e_x27_349_; lean_object* v_proof_350_; uint8_t v_contextDependent_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_382_; 
v_e_x27_349_ = lean_ctor_get(v___y_336_, 0);
v_proof_350_ = lean_ctor_get(v___y_336_, 1);
v_contextDependent_351_ = lean_ctor_get_uint8(v___y_336_, sizeof(void*)*2 + 1);
v_isSharedCheck_382_ = !lean_is_exclusive(v___y_336_);
if (v_isSharedCheck_382_ == 0)
{
v___x_353_ = v___y_336_;
v_isShared_354_ = v_isSharedCheck_382_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_proof_350_);
lean_inc(v_e_x27_349_);
lean_dec(v___y_336_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_382_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; 
lean_inc(v___y_333_);
lean_inc_ref(v___y_332_);
lean_inc(v___y_331_);
lean_inc_ref(v___y_330_);
lean_inc(v___y_329_);
lean_inc_ref(v___y_328_);
lean_inc(v___y_327_);
lean_inc_ref(v___y_326_);
lean_inc(v___y_325_);
lean_inc_ref(v_e_x27_349_);
v___x_355_ = lean_apply_12(v___f_322_, v___x_335_, v_e_x27_349_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, lean_box(0));
if (lean_ptr_tag(v___x_355_) == 0)
{
lean_object* v_a_356_; 
v_a_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc(v_a_356_);
lean_dec_ref_known(v___x_355_, 1);
if (lean_obj_tag(v_a_356_) == 0)
{
uint8_t v_done_357_; uint8_t v_contextDependent_358_; uint8_t v___y_360_; 
lean_dec_ref(v___y_324_);
v_done_357_ = lean_ctor_get_uint8(v_a_356_, 0);
v_contextDependent_358_ = lean_ctor_get_uint8(v_a_356_, 1);
lean_dec_ref_known(v_a_356_, 0);
if (v_contextDependent_351_ == 0)
{
v___y_360_ = v_contextDependent_358_;
goto v___jp_359_;
}
else
{
v___y_360_ = v_contextDependent_351_;
goto v___jp_359_;
}
v___jp_359_:
{
lean_object* v___x_362_; 
if (v_isShared_354_ == 0)
{
v___x_362_ = v___x_353_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_e_x27_349_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_proof_350_);
v___x_362_ = v_reuseFailAlloc_364_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
uint8_t v_tag_363_; 
lean_ctor_set_uint8(v___x_362_, sizeof(void*)*2, v_done_357_);
lean_ctor_set_uint8(v___x_362_, sizeof(void*)*2 + 1, v___y_360_);
v_tag_363_ = 0;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_365_; lean_object* v_proof_366_; uint8_t v_done_367_; uint8_t v_contextDependent_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_381_; 
lean_del_object(v___x_353_);
v_e_x27_365_ = lean_ctor_get(v_a_356_, 0);
v_proof_366_ = lean_ctor_get(v_a_356_, 1);
v_done_367_ = lean_ctor_get_uint8(v_a_356_, sizeof(void*)*2);
v_contextDependent_368_ = lean_ctor_get_uint8(v_a_356_, sizeof(void*)*2 + 1);
v_isSharedCheck_381_ = !lean_is_exclusive(v_a_356_);
if (v_isSharedCheck_381_ == 0)
{
v___x_370_ = v_a_356_;
v_isShared_371_ = v_isSharedCheck_381_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_proof_366_);
lean_inc(v_e_x27_365_);
lean_dec(v_a_356_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_381_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___y_372_; uint8_t v___y_373_; 
lean_inc_ref(v_e_x27_365_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_324_, v_e_x27_349_, v_proof_350_, v_e_x27_365_, v_proof_366_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v___y_372_ = _res.v0;
v___y_373_ = _res.v1;
}
if (v___y_373_ == 0)
{
uint8_t v___y_375_; 
if (v_contextDependent_351_ == 0)
{
v___y_375_ = v_contextDependent_368_;
goto v___jp_374_;
}
else
{
v___y_375_ = v_contextDependent_351_;
goto v___jp_374_;
}
v___jp_374_:
{
lean_object* v___x_377_; 
if (v_isShared_371_ == 0)
{
lean_ctor_set(v___x_370_, 1, v___y_372_);
v___x_377_ = v___x_370_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_e_x27_365_);
lean_ctor_set(v_reuseFailAlloc_379_, 1, v___y_372_);
lean_ctor_set_uint8(v_reuseFailAlloc_379_, sizeof(void*)*2, v_done_367_);
v___x_377_ = v_reuseFailAlloc_379_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
uint8_t v_tag_378_; 
lean_ctor_set_uint8(v___x_377_, sizeof(void*)*2 + 1, v___y_375_);
v_tag_378_ = 0;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
}
else
{
uint8_t v_tag_380_; 
lean_del_object(v___x_370_);
lean_dec_ref(v_e_x27_365_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_372_, v_tag_380_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_353_);
lean_dec_ref(v_proof_350_);
lean_dec_ref(v_e_x27_349_);
lean_dec_ref(v___y_324_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_355_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_355_);
lean_dec_ref(v___x_355_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_324_);
lean_dec_ref(v___f_322_);
struct lean_results_1 _res = {v___y_336_, v___y_337_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_324_);
lean_dec_ref(v___f_322_);
struct lean_results_1 _res = {v___y_336_, v___y_337_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__4___boxed(lean_object* v___f_383_, lean_object* v_x_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__4(v___f_383_, v_x_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec(v___y_386_);
return v_res_396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__5(lean_object* v___f_397_, lean_object* v_x_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v___x_410_; lean_object* v___y_411_; uint8_t v___y_412_; 
v___x_410_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_preMatchCond___redArg(v___y_399_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
if (lean_obj_tag(v___y_411_) == 0)
{
uint8_t v_done_413_; 
v_done_413_ = lean_ctor_get_uint8(v___y_411_, 0);
if (v_done_413_ == 0)
{
uint8_t v_contextDependent_414_; lean_object* v___x_415_; 
v_contextDependent_414_ = lean_ctor_get_uint8(v___y_411_, 1);
lean_dec_ref_known(v___y_411_, 0);
lean_inc(v___y_408_);
lean_inc_ref(v___y_407_);
lean_inc(v___y_406_);
lean_inc_ref(v___y_405_);
lean_inc(v___y_404_);
lean_inc_ref(v___y_403_);
lean_inc(v___y_402_);
lean_inc_ref(v___y_401_);
lean_inc(v___y_400_);
v___x_415_ = lean_apply_12(v___f_397_, v___x_410_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, lean_box(0));
if (lean_ptr_tag(v___x_415_) == 0)
{
lean_object* v_a_416_; uint8_t v___y_418_; 
v_a_416_ = lean_ctor_get(v___x_415_, 0);
lean_inc(v_a_416_);
if (v_contextDependent_414_ == 0)
{
lean_dec(v_a_416_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_415_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_415_);
lean_dec_ref(v___x_415_);
return _res;
}
else
{
if (lean_obj_tag(v_a_416_) == 0)
{
uint8_t v_contextDependent_421_; 
v_contextDependent_421_ = lean_ctor_get_uint8(v_a_416_, 1);
v___y_418_ = v_contextDependent_421_;
goto v___jp_417_;
}
else
{
uint8_t v_contextDependent_422_; 
v_contextDependent_422_ = lean_ctor_get_uint8(v_a_416_, sizeof(void*)*2 + 1);
v___y_418_ = v_contextDependent_422_;
goto v___jp_417_;
}
}
v___jp_417_:
{
if (v___y_418_ == 0)
{
lean_object* v___x_419_; uint8_t v_tag_420_; 
lean_dec_ref_known(v___x_415_, 1);
v___x_419_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_416_);
v_tag_420_ = 0;
struct lean_results_1 _res = {v___x_419_, v_tag_420_};
return _res;
}
else
{
lean_dec(v_a_416_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_415_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_415_);
lean_dec_ref(v___x_415_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_415_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_415_);
lean_dec_ref(v___x_415_);
return _res;
}
}
else
{
lean_dec_ref(v___y_399_);
lean_dec_ref(v___f_397_);
struct lean_results_1 _res = {v___y_411_, v___y_412_};
return _res;
}
}
else
{
uint8_t v_done_423_; 
v_done_423_ = lean_ctor_get_uint8(v___y_411_, sizeof(void*)*2);
if (v_done_423_ == 0)
{
lean_object* v_e_x27_424_; lean_object* v_proof_425_; uint8_t v_contextDependent_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_457_; 
v_e_x27_424_ = lean_ctor_get(v___y_411_, 0);
v_proof_425_ = lean_ctor_get(v___y_411_, 1);
v_contextDependent_426_ = lean_ctor_get_uint8(v___y_411_, sizeof(void*)*2 + 1);
v_isSharedCheck_457_ = !lean_is_exclusive(v___y_411_);
if (v_isSharedCheck_457_ == 0)
{
v___x_428_ = v___y_411_;
v_isShared_429_ = v_isSharedCheck_457_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_proof_425_);
lean_inc(v_e_x27_424_);
lean_dec(v___y_411_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_457_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; 
lean_inc(v___y_408_);
lean_inc_ref(v___y_407_);
lean_inc(v___y_406_);
lean_inc_ref(v___y_405_);
lean_inc(v___y_404_);
lean_inc_ref(v___y_403_);
lean_inc(v___y_402_);
lean_inc_ref(v___y_401_);
lean_inc(v___y_400_);
lean_inc_ref(v_e_x27_424_);
v___x_430_ = lean_apply_12(v___f_397_, v___x_410_, v_e_x27_424_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, lean_box(0));
if (lean_ptr_tag(v___x_430_) == 0)
{
lean_object* v_a_431_; 
v_a_431_ = lean_ctor_get(v___x_430_, 0);
lean_inc(v_a_431_);
lean_dec_ref_known(v___x_430_, 1);
if (lean_obj_tag(v_a_431_) == 0)
{
uint8_t v_done_432_; uint8_t v_contextDependent_433_; uint8_t v___y_435_; 
lean_dec_ref(v___y_399_);
v_done_432_ = lean_ctor_get_uint8(v_a_431_, 0);
v_contextDependent_433_ = lean_ctor_get_uint8(v_a_431_, 1);
lean_dec_ref_known(v_a_431_, 0);
if (v_contextDependent_426_ == 0)
{
v___y_435_ = v_contextDependent_433_;
goto v___jp_434_;
}
else
{
v___y_435_ = v_contextDependent_426_;
goto v___jp_434_;
}
v___jp_434_:
{
lean_object* v___x_437_; 
if (v_isShared_429_ == 0)
{
v___x_437_ = v___x_428_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_e_x27_424_);
lean_ctor_set(v_reuseFailAlloc_439_, 1, v_proof_425_);
v___x_437_ = v_reuseFailAlloc_439_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
uint8_t v_tag_438_; 
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*2, v_done_432_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*2 + 1, v___y_435_);
v_tag_438_ = 0;
struct lean_results_1 _res = {v___x_437_, v_tag_438_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_440_; lean_object* v_proof_441_; uint8_t v_done_442_; uint8_t v_contextDependent_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_456_; 
lean_del_object(v___x_428_);
v_e_x27_440_ = lean_ctor_get(v_a_431_, 0);
v_proof_441_ = lean_ctor_get(v_a_431_, 1);
v_done_442_ = lean_ctor_get_uint8(v_a_431_, sizeof(void*)*2);
v_contextDependent_443_ = lean_ctor_get_uint8(v_a_431_, sizeof(void*)*2 + 1);
v_isSharedCheck_456_ = !lean_is_exclusive(v_a_431_);
if (v_isSharedCheck_456_ == 0)
{
v___x_445_ = v_a_431_;
v_isShared_446_ = v_isSharedCheck_456_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_proof_441_);
lean_inc(v_e_x27_440_);
lean_dec(v_a_431_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_456_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___y_447_; uint8_t v___y_448_; 
lean_inc_ref(v_e_x27_440_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_399_, v_e_x27_424_, v_proof_425_, v_e_x27_440_, v_proof_441_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
if (v___y_448_ == 0)
{
uint8_t v___y_450_; 
if (v_contextDependent_426_ == 0)
{
v___y_450_ = v_contextDependent_443_;
goto v___jp_449_;
}
else
{
v___y_450_ = v_contextDependent_426_;
goto v___jp_449_;
}
v___jp_449_:
{
lean_object* v___x_452_; 
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 1, v___y_447_);
v___x_452_ = v___x_445_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_e_x27_440_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v___y_447_);
lean_ctor_set_uint8(v_reuseFailAlloc_454_, sizeof(void*)*2, v_done_442_);
v___x_452_ = v_reuseFailAlloc_454_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
uint8_t v_tag_453_; 
lean_ctor_set_uint8(v___x_452_, sizeof(void*)*2 + 1, v___y_450_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_452_, v_tag_453_};
return _res;
}
}
}
else
{
uint8_t v_tag_455_; 
lean_del_object(v___x_445_);
lean_dec_ref(v_e_x27_440_);
v_tag_455_ = 1;
struct lean_results_1 _res = {v___y_447_, v_tag_455_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_428_);
lean_dec_ref(v_proof_425_);
lean_dec_ref(v_e_x27_424_);
lean_dec_ref(v___y_399_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_430_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_430_);
lean_dec_ref(v___x_430_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_399_);
lean_dec_ref(v___f_397_);
struct lean_results_1 _res = {v___y_411_, v___y_412_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_399_);
lean_dec_ref(v___f_397_);
struct lean_results_1 _res = {v___y_411_, v___y_412_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__5___boxed(lean_object* v___f_458_, lean_object* v_x_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v_res_471_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__5(v___f_458_, v_x_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
v_res_471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_471_, 0, _res.v0);
}
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
return v_res_471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__6(lean_object* v___f_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v___x_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
v___x_484_ = lean_box(0);
lean_inc_ref(v___y_473_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_eraseMData___redArg(v___y_473_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
if (lean_obj_tag(v___y_485_) == 0)
{
uint8_t v_done_487_; 
v_done_487_ = lean_ctor_get_uint8(v___y_485_, 0);
if (v_done_487_ == 0)
{
uint8_t v_contextDependent_488_; lean_object* v___x_489_; 
v_contextDependent_488_ = lean_ctor_get_uint8(v___y_485_, 1);
lean_dec_ref_known(v___y_485_, 0);
v___x_489_ = lean_apply_12(v___f_472_, v___x_484_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, lean_box(0));
if (lean_ptr_tag(v___x_489_) == 0)
{
lean_object* v_a_490_; uint8_t v___y_492_; 
v_a_490_ = lean_ctor_get(v___x_489_, 0);
lean_inc(v_a_490_);
if (v_contextDependent_488_ == 0)
{
lean_dec(v_a_490_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_489_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_489_);
lean_dec_ref(v___x_489_);
return _res;
}
else
{
if (lean_obj_tag(v_a_490_) == 0)
{
uint8_t v_contextDependent_495_; 
v_contextDependent_495_ = lean_ctor_get_uint8(v_a_490_, 1);
v___y_492_ = v_contextDependent_495_;
goto v___jp_491_;
}
else
{
uint8_t v_contextDependent_496_; 
v_contextDependent_496_ = lean_ctor_get_uint8(v_a_490_, sizeof(void*)*2 + 1);
v___y_492_ = v_contextDependent_496_;
goto v___jp_491_;
}
}
v___jp_491_:
{
if (v___y_492_ == 0)
{
lean_object* v___x_493_; uint8_t v_tag_494_; 
lean_dec_ref_known(v___x_489_, 1);
v___x_493_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_490_);
v_tag_494_ = 0;
struct lean_results_1 _res = {v___x_493_, v_tag_494_};
return _res;
}
else
{
lean_dec(v_a_490_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_489_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_489_);
lean_dec_ref(v___x_489_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_489_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_489_);
lean_dec_ref(v___x_489_);
return _res;
}
}
else
{
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec_ref(v___f_472_);
struct lean_results_1 _res = {v___y_485_, v___y_486_};
return _res;
}
}
else
{
uint8_t v_done_497_; 
v_done_497_ = lean_ctor_get_uint8(v___y_485_, sizeof(void*)*2);
if (v_done_497_ == 0)
{
lean_object* v_e_x27_498_; lean_object* v_proof_499_; uint8_t v_contextDependent_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_531_; 
v_e_x27_498_ = lean_ctor_get(v___y_485_, 0);
v_proof_499_ = lean_ctor_get(v___y_485_, 1);
v_contextDependent_500_ = lean_ctor_get_uint8(v___y_485_, sizeof(void*)*2 + 1);
v_isSharedCheck_531_ = !lean_is_exclusive(v___y_485_);
if (v_isSharedCheck_531_ == 0)
{
v___x_502_ = v___y_485_;
v_isShared_503_ = v_isSharedCheck_531_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_proof_499_);
lean_inc(v_e_x27_498_);
lean_dec(v___y_485_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_531_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_504_; 
lean_inc(v___y_482_);
lean_inc_ref(v___y_481_);
lean_inc(v___y_480_);
lean_inc_ref(v___y_479_);
lean_inc(v___y_478_);
lean_inc_ref(v___y_477_);
lean_inc_ref(v_e_x27_498_);
v___x_504_ = lean_apply_12(v___f_472_, v___x_484_, v_e_x27_498_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, lean_box(0));
if (lean_ptr_tag(v___x_504_) == 0)
{
lean_object* v_a_505_; 
v_a_505_ = lean_ctor_get(v___x_504_, 0);
lean_inc(v_a_505_);
lean_dec_ref_known(v___x_504_, 1);
if (lean_obj_tag(v_a_505_) == 0)
{
uint8_t v_done_506_; uint8_t v_contextDependent_507_; uint8_t v___y_509_; 
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec_ref(v___y_473_);
v_done_506_ = lean_ctor_get_uint8(v_a_505_, 0);
v_contextDependent_507_ = lean_ctor_get_uint8(v_a_505_, 1);
lean_dec_ref_known(v_a_505_, 0);
if (v_contextDependent_500_ == 0)
{
v___y_509_ = v_contextDependent_507_;
goto v___jp_508_;
}
else
{
v___y_509_ = v_contextDependent_500_;
goto v___jp_508_;
}
v___jp_508_:
{
lean_object* v___x_511_; 
if (v_isShared_503_ == 0)
{
v___x_511_ = v___x_502_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_e_x27_498_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_proof_499_);
v___x_511_ = v_reuseFailAlloc_513_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
uint8_t v_tag_512_; 
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*2, v_done_506_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*2 + 1, v___y_509_);
v_tag_512_ = 0;
struct lean_results_1 _res = {v___x_511_, v_tag_512_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_514_; lean_object* v_proof_515_; uint8_t v_done_516_; uint8_t v_contextDependent_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_530_; 
lean_del_object(v___x_502_);
v_e_x27_514_ = lean_ctor_get(v_a_505_, 0);
v_proof_515_ = lean_ctor_get(v_a_505_, 1);
v_done_516_ = lean_ctor_get_uint8(v_a_505_, sizeof(void*)*2);
v_contextDependent_517_ = lean_ctor_get_uint8(v_a_505_, sizeof(void*)*2 + 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v_a_505_);
if (v_isSharedCheck_530_ == 0)
{
v___x_519_ = v_a_505_;
v_isShared_520_ = v_isSharedCheck_530_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_proof_515_);
lean_inc(v_e_x27_514_);
lean_dec(v_a_505_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_530_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___y_521_; uint8_t v___y_522_; 
lean_inc_ref(v_e_x27_514_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_473_, v_e_x27_498_, v_proof_499_, v_e_x27_514_, v_proof_515_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
if (v___y_522_ == 0)
{
uint8_t v___y_524_; 
if (v_contextDependent_500_ == 0)
{
v___y_524_ = v_contextDependent_517_;
goto v___jp_523_;
}
else
{
v___y_524_ = v_contextDependent_500_;
goto v___jp_523_;
}
v___jp_523_:
{
lean_object* v___x_526_; 
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 1, v___y_521_);
v___x_526_ = v___x_519_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_e_x27_514_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v___y_521_);
lean_ctor_set_uint8(v_reuseFailAlloc_528_, sizeof(void*)*2, v_done_516_);
v___x_526_ = v_reuseFailAlloc_528_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
uint8_t v_tag_527_; 
lean_ctor_set_uint8(v___x_526_, sizeof(void*)*2 + 1, v___y_524_);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
}
}
else
{
uint8_t v_tag_529_; 
lean_del_object(v___x_519_);
lean_dec_ref(v_e_x27_514_);
v_tag_529_ = 1;
struct lean_results_1 _res = {v___y_521_, v_tag_529_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_502_);
lean_dec_ref(v_proof_499_);
lean_dec_ref(v_e_x27_498_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec_ref(v___y_473_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_504_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_504_);
lean_dec_ref(v___x_504_);
return _res;
}
}
}
else
{
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec_ref(v___f_472_);
struct lean_results_1 _res = {v___y_485_, v___y_486_};
return _res;
}
}
}
else
{
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec_ref(v___f_472_);
struct lean_results_1 _res = {v___y_485_, v___y_486_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__6___boxed(lean_object* v___f_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_){
_start:
{
lean_object* v_res_544_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__6(v___f_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_);
v_res_544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_544_, 0, _res.v0);
}
return v_res_544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__7(lean_object* v___f_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
lean_object* v___y_558_; lean_object* v___y_559_; uint8_t v___y_560_; lean_object* v___y_564_; lean_object* v___y_565_; uint8_t v___y_566_; uint8_t v___y_567_; lean_object* v___y_571_; uint8_t v___y_572_; lean_object* v___y_573_; uint8_t v___y_574_; lean_object* v___y_578_; lean_object* v_e_x27_579_; lean_object* v_proof_580_; uint8_t v_done_581_; uint8_t v_contextDependent_582_; lean_object* v___y_596_; lean_object* v_a_597_; lean_object* v___x_608_; lean_object* v___y_609_; uint8_t v___y_610_; 
v___x_608_ = lean_box(0);
lean_inc_ref(v___y_546_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_eraseMData___redArg(v___y_546_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
if (v___y_610_ == 0)
{
if (lean_obj_tag(v___y_609_) == 0)
{
uint8_t v_done_611_; 
v_done_611_ = lean_ctor_get_uint8(v___y_609_, 0);
if (v_done_611_ == 0)
{
uint8_t v_contextDependent_612_; lean_object* v___x_613_; 
v_contextDependent_612_ = lean_ctor_get_uint8(v___y_609_, 1);
lean_dec_ref_known(v___y_609_, 0);
lean_inc(v___y_555_);
lean_inc_ref(v___y_554_);
lean_inc(v___y_553_);
lean_inc_ref(v___y_552_);
lean_inc(v___y_551_);
lean_inc_ref(v___y_550_);
lean_inc_ref(v___y_546_);
v___x_613_ = lean_apply_12(v___f_545_, v___x_608_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, lean_box(0));
if (lean_ptr_tag(v___x_613_) == 0)
{
lean_object* v_a_614_; uint8_t v___y_616_; 
v_a_614_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_a_614_);
if (v_contextDependent_612_ == 0)
{
v___y_596_ = v___x_613_;
v_a_597_ = v_a_614_;
goto v___jp_595_;
}
else
{
if (lean_obj_tag(v_a_614_) == 0)
{
uint8_t v_contextDependent_626_; 
v_contextDependent_626_ = lean_ctor_get_uint8(v_a_614_, 1);
v___y_616_ = v_contextDependent_626_;
goto v___jp_615_;
}
else
{
uint8_t v_contextDependent_627_; 
v_contextDependent_627_ = lean_ctor_get_uint8(v_a_614_, sizeof(void*)*2 + 1);
v___y_616_ = v_contextDependent_627_;
goto v___jp_615_;
}
}
v___jp_615_:
{
if (v___y_616_ == 0)
{
lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_624_; 
v_isSharedCheck_624_ = !lean_is_exclusive(v___x_613_);
if (v_isSharedCheck_624_ == 0)
{
lean_object* v_unused_625_; 
v_unused_625_ = lean_ctor_get(v___x_613_, 0);
lean_dec(v_unused_625_);
v___x_618_ = v___x_613_;
v_isShared_619_ = v_isSharedCheck_624_;
goto v_resetjp_617_;
}
else
{
lean_dec(v___x_613_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_624_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_620_; lean_object* v___x_622_; 
v___x_620_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_614_);
lean_inc_ref(v___x_620_);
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
v___y_596_ = v___x_622_;
v_a_597_ = v___x_620_;
goto v___jp_595_;
}
}
}
else
{
v___y_596_ = v___x_613_;
v_a_597_ = v_a_614_;
goto v___jp_595_;
}
}
}
else
{
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_613_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_613_);
lean_dec_ref(v___x_613_);
return _res;
}
}
else
{
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
lean_dec_ref(v___f_545_);
struct lean_results_1 _res = {v___y_609_, v___y_610_};
return _res;
}
}
else
{
uint8_t v_done_628_; 
v_done_628_ = lean_ctor_get_uint8(v___y_609_, sizeof(void*)*2);
if (v_done_628_ == 0)
{
lean_object* v_e_x27_629_; lean_object* v_proof_630_; uint8_t v_contextDependent_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_670_; 
v_e_x27_629_ = lean_ctor_get(v___y_609_, 0);
v_proof_630_ = lean_ctor_get(v___y_609_, 1);
v_contextDependent_631_ = lean_ctor_get_uint8(v___y_609_, sizeof(void*)*2 + 1);
v_isSharedCheck_670_ = !lean_is_exclusive(v___y_609_);
if (v_isSharedCheck_670_ == 0)
{
v___x_633_ = v___y_609_;
v_isShared_634_ = v_isSharedCheck_670_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_proof_630_);
lean_inc(v_e_x27_629_);
lean_dec(v___y_609_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_670_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_635_; 
lean_inc(v___y_555_);
lean_inc_ref(v___y_554_);
lean_inc(v___y_553_);
lean_inc_ref(v___y_552_);
lean_inc(v___y_551_);
lean_inc_ref(v___y_550_);
lean_inc_ref(v_e_x27_629_);
v___x_635_ = lean_apply_12(v___f_545_, v___x_608_, v_e_x27_629_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, lean_box(0));
if (lean_ptr_tag(v___x_635_) == 0)
{
lean_object* v_a_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_669_; 
v_a_636_ = lean_ctor_get(v___x_635_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_635_);
if (v_isSharedCheck_669_ == 0)
{
v___x_638_ = v___x_635_;
v_isShared_639_ = v_isSharedCheck_669_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_a_636_);
lean_dec(v___x_635_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_669_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
if (lean_obj_tag(v_a_636_) == 0)
{
uint8_t v_done_640_; uint8_t v_contextDependent_641_; uint8_t v___y_643_; 
v_done_640_ = lean_ctor_get_uint8(v_a_636_, 0);
v_contextDependent_641_ = lean_ctor_get_uint8(v_a_636_, 1);
lean_dec_ref_known(v_a_636_, 0);
if (v_contextDependent_631_ == 0)
{
v___y_643_ = v_contextDependent_641_;
goto v___jp_642_;
}
else
{
v___y_643_ = v_contextDependent_631_;
goto v___jp_642_;
}
v___jp_642_:
{
lean_object* v___x_645_; 
lean_inc_ref(v_proof_630_);
lean_inc_ref(v_e_x27_629_);
if (v_isShared_634_ == 0)
{
v___x_645_ = v___x_633_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_e_x27_629_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_proof_630_);
v___x_645_ = v_reuseFailAlloc_649_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_647_; 
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*2, v_done_640_);
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*2 + 1, v___y_643_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 0, v___x_645_);
v___x_647_ = v___x_638_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_645_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
v___y_578_ = v___x_647_;
v_e_x27_579_ = v_e_x27_629_;
v_proof_580_ = v_proof_630_;
v_done_581_ = v_done_640_;
v_contextDependent_582_ = v___y_643_;
goto v___jp_577_;
}
}
}
}
else
{
lean_object* v_e_x27_650_; lean_object* v_proof_651_; uint8_t v_done_652_; uint8_t v_contextDependent_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_668_; 
lean_del_object(v___x_633_);
v_e_x27_650_ = lean_ctor_get(v_a_636_, 0);
v_proof_651_ = lean_ctor_get(v_a_636_, 1);
v_done_652_ = lean_ctor_get_uint8(v_a_636_, sizeof(void*)*2);
v_contextDependent_653_ = lean_ctor_get_uint8(v_a_636_, sizeof(void*)*2 + 1);
v_isSharedCheck_668_ = !lean_is_exclusive(v_a_636_);
if (v_isSharedCheck_668_ == 0)
{
v___x_655_ = v_a_636_;
v_isShared_656_ = v_isSharedCheck_668_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_proof_651_);
lean_inc(v_e_x27_650_);
lean_dec(v_a_636_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_668_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___y_657_; uint8_t v___y_658_; 
lean_inc_ref(v_e_x27_650_);
lean_inc_ref(v___y_546_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_546_, v_e_x27_629_, v_proof_630_, v_e_x27_650_, v_proof_651_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v___y_657_ = _res.v0;
v___y_658_ = _res.v1;
}
if (v___y_658_ == 0)
{
uint8_t v___y_660_; 
if (v_contextDependent_631_ == 0)
{
v___y_660_ = v_contextDependent_653_;
goto v___jp_659_;
}
else
{
v___y_660_ = v_contextDependent_631_;
goto v___jp_659_;
}
v___jp_659_:
{
lean_object* v___x_662_; 
lean_inc(v___y_657_);
lean_inc_ref(v_e_x27_650_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 1, v___y_657_);
v___x_662_ = v___x_655_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_e_x27_650_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v___y_657_);
lean_ctor_set_uint8(v_reuseFailAlloc_666_, sizeof(void*)*2, v_done_652_);
v___x_662_ = v_reuseFailAlloc_666_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_664_; 
lean_ctor_set_uint8(v___x_662_, sizeof(void*)*2 + 1, v___y_660_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 0, v___x_662_);
v___x_664_ = v___x_638_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_662_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
v___y_578_ = v___x_664_;
v_e_x27_579_ = v_e_x27_650_;
v_proof_580_ = v___y_657_;
v_done_581_ = v_done_652_;
v_contextDependent_582_ = v___y_660_;
goto v___jp_577_;
}
}
}
}
else
{
uint8_t v_tag_667_; 
lean_del_object(v___x_655_);
lean_dec_ref(v_e_x27_650_);
lean_del_object(v___x_638_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
v_tag_667_ = 1;
struct lean_results_1 _res = {v___y_657_, v_tag_667_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_633_);
lean_dec_ref(v_proof_630_);
lean_dec_ref(v_e_x27_629_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_635_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_635_);
lean_dec_ref(v___x_635_);
return _res;
}
}
}
else
{
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
lean_dec_ref(v___f_545_);
struct lean_results_1 _res = {v___y_609_, v___y_610_};
return _res;
}
}
}
else
{
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
lean_dec_ref(v___f_545_);
struct lean_results_1 _res = {v___y_609_, v___y_610_};
return _res;
}
v___jp_557_:
{
if (v___y_560_ == 0)
{
lean_object* v___x_561_; uint8_t v_tag_562_; 
lean_dec_ref(v___y_558_);
v___x_561_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_559_);
v_tag_562_ = 0;
struct lean_results_1 _res = {v___x_561_, v_tag_562_};
return _res;
}
else
{
lean_dec_ref(v___y_559_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_558_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_558_);
lean_dec_ref(v___y_558_);
return _res;
}
}
v___jp_563_:
{
lean_object* v___x_568_; uint8_t v_tag_569_; 
v___x_568_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_568_, 0, v___y_564_);
lean_ctor_set(v___x_568_, 1, v___y_565_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*2, v___y_566_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*2 + 1, v___y_567_);
v_tag_569_ = 0;
struct lean_results_1 _res = {v___x_568_, v_tag_569_};
return _res;
}
v___jp_570_:
{
lean_object* v___x_575_; uint8_t v_tag_576_; 
v___x_575_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_575_, 0, v___y_573_);
lean_ctor_set(v___x_575_, 1, v___y_571_);
lean_ctor_set_uint8(v___x_575_, sizeof(void*)*2, v___y_572_);
lean_ctor_set_uint8(v___x_575_, sizeof(void*)*2 + 1, v___y_574_);
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_575_, v_tag_576_};
return _res;
}
v___jp_577_:
{
if (v_done_581_ == 0)
{
lean_object* v___y_583_; uint8_t v___y_584_; 
lean_dec_ref(v___y_578_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zeta___redArg(v_e_x27_579_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
if (lean_obj_tag(v___y_583_) == 0)
{
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
if (v_contextDependent_582_ == 0)
{
uint8_t v_done_585_; uint8_t v_contextDependent_586_; 
v_done_585_ = lean_ctor_get_uint8(v___y_583_, 0);
v_contextDependent_586_ = lean_ctor_get_uint8(v___y_583_, 1);
lean_dec_ref_known(v___y_583_, 0);
v___y_571_ = v_proof_580_;
v___y_572_ = v_done_585_;
v___y_573_ = v_e_x27_579_;
v___y_574_ = v_contextDependent_586_;
goto v___jp_570_;
}
else
{
uint8_t v_done_587_; 
v_done_587_ = lean_ctor_get_uint8(v___y_583_, 0);
lean_dec_ref_known(v___y_583_, 0);
v___y_571_ = v_proof_580_;
v___y_572_ = v_done_587_;
v___y_573_ = v_e_x27_579_;
v___y_574_ = v_contextDependent_582_;
goto v___jp_570_;
}
}
else
{
lean_object* v_e_x27_588_; lean_object* v_proof_589_; uint8_t v_done_590_; uint8_t v_contextDependent_591_; lean_object* v___y_592_; uint8_t v___y_593_; 
v_e_x27_588_ = lean_ctor_get(v___y_583_, 0);
lean_inc_ref_n(v_e_x27_588_, 2);
v_proof_589_ = lean_ctor_get(v___y_583_, 1);
lean_inc_ref(v_proof_589_);
v_done_590_ = lean_ctor_get_uint8(v___y_583_, sizeof(void*)*2);
v_contextDependent_591_ = lean_ctor_get_uint8(v___y_583_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v___y_583_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_546_, v_e_x27_579_, v_proof_580_, v_e_x27_588_, v_proof_589_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v___y_592_ = _res.v0;
v___y_593_ = _res.v1;
}
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
if (v___y_593_ == 0)
{
if (v_contextDependent_582_ == 0)
{
v___y_564_ = v_e_x27_588_;
v___y_565_ = v___y_592_;
v___y_566_ = v_done_590_;
v___y_567_ = v_contextDependent_591_;
goto v___jp_563_;
}
else
{
v___y_564_ = v_e_x27_588_;
v___y_565_ = v___y_592_;
v___y_566_ = v_done_590_;
v___y_567_ = v_contextDependent_582_;
goto v___jp_563_;
}
}
else
{
uint8_t v_tag_594_; 
lean_dec_ref(v_e_x27_588_);
v_tag_594_ = 1;
struct lean_results_1 _res = {v___y_592_, v_tag_594_};
return _res;
}
}
}
else
{
lean_dec_ref(v_proof_580_);
lean_dec_ref(v_e_x27_579_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
struct lean_results_1 _res = {v___y_583_, v___y_584_};
return _res;
}
}
else
{
lean_dec_ref(v_proof_580_);
lean_dec_ref(v_e_x27_579_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_578_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_578_);
lean_dec_ref(v___y_578_);
return _res;
}
}
v___jp_595_:
{
if (lean_ptr_tag(v_a_597_) == 0)
{
uint8_t v_done_598_; 
v_done_598_ = lean_ctor_get_uint8(v_a_597_, 0);
if (v_done_598_ == 0)
{
uint8_t v_contextDependent_599_; lean_object* v___x_600_; 
lean_dec_ref(v___y_596_);
v_contextDependent_599_ = lean_ctor_get_uint8(v_a_597_, 1);
lean_dec_ref_known(v_a_597_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zeta___redArg(v___y_546_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v___x_600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_600_, 0, _res.v0);
}
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
if (lean_ptr_tag(v___x_600_) == 0)
{
if (v_contextDependent_599_ == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_600_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_600_);
lean_dec_ref(v___x_600_);
return _res;
}
else
{
lean_object* v_a_601_; 
v_a_601_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_a_601_);
if (lean_obj_tag(v_a_601_) == 0)
{
uint8_t v_contextDependent_602_; 
v_contextDependent_602_ = lean_ctor_get_uint8(v_a_601_, 1);
v___y_558_ = v___x_600_;
v___y_559_ = v_a_601_;
v___y_560_ = v_contextDependent_602_;
goto v___jp_557_;
}
else
{
uint8_t v_contextDependent_603_; 
v_contextDependent_603_ = lean_ctor_get_uint8(v_a_601_, sizeof(void*)*2 + 1);
v___y_558_ = v___x_600_;
v___y_559_ = v_a_601_;
v___y_560_ = v_contextDependent_603_;
goto v___jp_557_;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_600_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_600_);
lean_dec_ref(v___x_600_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_597_, 0);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v___y_546_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_596_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_596_);
lean_dec_ref(v___y_596_);
return _res;
}
}
else
{
lean_object* v_e_x27_604_; lean_object* v_proof_605_; uint8_t v_done_606_; uint8_t v_contextDependent_607_; 
v_e_x27_604_ = lean_ctor_get(v_a_597_, 0);
lean_inc_ref(v_e_x27_604_);
v_proof_605_ = lean_ctor_get(v_a_597_, 1);
lean_inc_ref(v_proof_605_);
v_done_606_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*2);
v_contextDependent_607_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_597_, 2);
v___y_578_ = v___y_596_;
v_e_x27_579_ = v_e_x27_604_;
v_proof_580_ = v_proof_605_;
v_done_581_ = v_done_606_;
v_contextDependent_582_ = v_contextDependent_607_;
goto v___jp_577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__7___boxed(lean_object* v___f_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
lean_object* v_res_683_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__7(v___f_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
v_res_683_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_683_, 0, _res.v0);
}
return v_res_683_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__8(lean_object* v_config_684_, lean_object* v_x_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
uint8_t v_distrib_697_; 
v_distrib_697_ = lean_ctor_get_uint8(v_config_684_, sizeof(void*)*19 + 22);
return l_Lean_Meta_Sym_Simp_simpNatSub(v_distrib_697_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__8___boxed(lean_object* v_config_700_, lean_object* v_x_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_res_713_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__8(v_config_700_, v_x_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_);
v_res_713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_713_, 0, _res.v0);
}
lean_dec(v___y_711_);
lean_dec_ref(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v___y_703_);
lean_dec_ref(v_config_700_);
return v_res_713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__9(lean_object* v_x_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_){
_start:
{
lean_object* v___y_726_; uint8_t v___y_727_; 
lean_inc_ref(v___y_715_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpForall(v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
v___y_726_ = _res.v0;
v___y_727_ = _res.v1;
}
if (v___y_727_ == 0)
{
if (lean_obj_tag(v___y_726_) == 0)
{
uint8_t v_done_728_; 
v_done_728_ = lean_ctor_get_uint8(v___y_726_, 0);
if (v_done_728_ == 0)
{
uint8_t v_contextDependent_729_; lean_object* v___y_730_; uint8_t v___y_731_; 
v_contextDependent_729_ = lean_ctor_get_uint8(v___y_726_, 1);
lean_dec_ref_known(v___y_726_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpExists___redArg(v___y_715_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
lean_dec_ref(v___y_715_);
if (v___y_731_ == 0)
{
uint8_t v___y_733_; 
if (v_contextDependent_729_ == 0)
{
struct lean_results_1 _res = {v___y_730_, v___y_731_};
return _res;
}
else
{
if (lean_obj_tag(v___y_730_) == 0)
{
uint8_t v_contextDependent_736_; 
v_contextDependent_736_ = lean_ctor_get_uint8(v___y_730_, 1);
v___y_733_ = v_contextDependent_736_;
goto v___jp_732_;
}
else
{
uint8_t v_contextDependent_737_; 
v_contextDependent_737_ = lean_ctor_get_uint8(v___y_730_, sizeof(void*)*2 + 1);
v___y_733_ = v_contextDependent_737_;
goto v___jp_732_;
}
}
v___jp_732_:
{
if (v___y_733_ == 0)
{
lean_object* v___x_734_; uint8_t v_tag_735_; 
v___x_734_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_730_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_730_, v___y_731_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_730_, v___y_731_};
return _res;
}
}
else
{
lean_dec_ref(v___y_715_);
struct lean_results_1 _res = {v___y_726_, v___y_727_};
return _res;
}
}
else
{
uint8_t v_done_738_; 
v_done_738_ = lean_ctor_get_uint8(v___y_726_, sizeof(void*)*2);
if (v_done_738_ == 0)
{
lean_object* v_e_x27_739_; lean_object* v_proof_740_; uint8_t v_contextDependent_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_772_; 
v_e_x27_739_ = lean_ctor_get(v___y_726_, 0);
v_proof_740_ = lean_ctor_get(v___y_726_, 1);
v_contextDependent_741_ = lean_ctor_get_uint8(v___y_726_, sizeof(void*)*2 + 1);
v_isSharedCheck_772_ = !lean_is_exclusive(v___y_726_);
if (v_isSharedCheck_772_ == 0)
{
v___x_743_ = v___y_726_;
v_isShared_744_ = v_isSharedCheck_772_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_proof_740_);
lean_inc(v_e_x27_739_);
lean_dec(v___y_726_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_772_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___y_745_; uint8_t v___y_746_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpExists___redArg(v_e_x27_739_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
if (lean_obj_tag(v___y_745_) == 0)
{
uint8_t v_done_747_; uint8_t v_contextDependent_748_; uint8_t v___y_750_; 
lean_dec_ref(v___y_715_);
v_done_747_ = lean_ctor_get_uint8(v___y_745_, 0);
v_contextDependent_748_ = lean_ctor_get_uint8(v___y_745_, 1);
lean_dec_ref_known(v___y_745_, 0);
if (v_contextDependent_741_ == 0)
{
v___y_750_ = v_contextDependent_748_;
goto v___jp_749_;
}
else
{
v___y_750_ = v_contextDependent_741_;
goto v___jp_749_;
}
v___jp_749_:
{
lean_object* v___x_752_; 
if (v_isShared_744_ == 0)
{
v___x_752_ = v___x_743_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_e_x27_739_);
lean_ctor_set(v_reuseFailAlloc_754_, 1, v_proof_740_);
v___x_752_ = v_reuseFailAlloc_754_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
uint8_t v_tag_753_; 
lean_ctor_set_uint8(v___x_752_, sizeof(void*)*2, v_done_747_);
lean_ctor_set_uint8(v___x_752_, sizeof(void*)*2 + 1, v___y_750_);
v_tag_753_ = 0;
struct lean_results_1 _res = {v___x_752_, v_tag_753_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_755_; lean_object* v_proof_756_; uint8_t v_done_757_; uint8_t v_contextDependent_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_771_; 
lean_del_object(v___x_743_);
v_e_x27_755_ = lean_ctor_get(v___y_745_, 0);
v_proof_756_ = lean_ctor_get(v___y_745_, 1);
v_done_757_ = lean_ctor_get_uint8(v___y_745_, sizeof(void*)*2);
v_contextDependent_758_ = lean_ctor_get_uint8(v___y_745_, sizeof(void*)*2 + 1);
v_isSharedCheck_771_ = !lean_is_exclusive(v___y_745_);
if (v_isSharedCheck_771_ == 0)
{
v___x_760_ = v___y_745_;
v_isShared_761_ = v_isSharedCheck_771_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_proof_756_);
lean_inc(v_e_x27_755_);
lean_dec(v___y_745_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_771_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v___y_762_; uint8_t v___y_763_; 
lean_inc_ref(v_e_x27_755_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_715_, v_e_x27_739_, v_proof_740_, v_e_x27_755_, v_proof_756_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
v___y_762_ = _res.v0;
v___y_763_ = _res.v1;
}
if (v___y_763_ == 0)
{
uint8_t v___y_765_; 
if (v_contextDependent_741_ == 0)
{
v___y_765_ = v_contextDependent_758_;
goto v___jp_764_;
}
else
{
v___y_765_ = v_contextDependent_741_;
goto v___jp_764_;
}
v___jp_764_:
{
lean_object* v___x_767_; 
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 1, v___y_762_);
v___x_767_ = v___x_760_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_e_x27_755_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v___y_762_);
lean_ctor_set_uint8(v_reuseFailAlloc_769_, sizeof(void*)*2, v_done_757_);
v___x_767_ = v_reuseFailAlloc_769_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
uint8_t v_tag_768_; 
lean_ctor_set_uint8(v___x_767_, sizeof(void*)*2 + 1, v___y_765_);
v_tag_768_ = 0;
struct lean_results_1 _res = {v___x_767_, v_tag_768_};
return _res;
}
}
}
else
{
uint8_t v_tag_770_; 
lean_del_object(v___x_760_);
lean_dec_ref(v_e_x27_755_);
v_tag_770_ = 1;
struct lean_results_1 _res = {v___y_762_, v_tag_770_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_743_);
lean_dec_ref(v_proof_740_);
lean_dec_ref(v_e_x27_739_);
lean_dec_ref(v___y_715_);
struct lean_results_1 _res = {v___y_745_, v___y_746_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_715_);
struct lean_results_1 _res = {v___y_726_, v___y_727_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_715_);
struct lean_results_1 _res = {v___y_726_, v___y_727_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__9___boxed(lean_object* v_x_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
lean_object* v_res_785_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__9(v_x_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_);
v_res_785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_785_, 0, _res.v0);
}
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
lean_dec_ref(v___y_778_);
lean_dec(v___y_777_);
lean_dec_ref(v___y_776_);
lean_dec(v___y_775_);
return v_res_785_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__10(lean_object* v___f_786_, lean_object* v_x_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_){
_start:
{
lean_object* v___x_799_; lean_object* v___y_800_; uint8_t v___y_801_; 
v___x_799_ = lean_box(0);
lean_inc_ref(v___y_788_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_reduceCtorEq(v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_);
v___y_800_ = _res.v0;
v___y_801_ = _res.v1;
}
if (v___y_801_ == 0)
{
if (lean_obj_tag(v___y_800_) == 0)
{
uint8_t v_done_802_; 
v_done_802_ = lean_ctor_get_uint8(v___y_800_, 0);
if (v_done_802_ == 0)
{
uint8_t v_contextDependent_803_; lean_object* v___x_804_; 
v_contextDependent_803_ = lean_ctor_get_uint8(v___y_800_, 1);
lean_dec_ref_known(v___y_800_, 0);
lean_inc(v___y_797_);
lean_inc_ref(v___y_796_);
lean_inc(v___y_795_);
lean_inc_ref(v___y_794_);
lean_inc(v___y_793_);
lean_inc_ref(v___y_792_);
lean_inc(v___y_791_);
lean_inc_ref(v___y_790_);
lean_inc(v___y_789_);
v___x_804_ = lean_apply_12(v___f_786_, v___x_799_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, lean_box(0));
if (lean_ptr_tag(v___x_804_) == 0)
{
lean_object* v_a_805_; uint8_t v___y_807_; 
v_a_805_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_a_805_);
if (v_contextDependent_803_ == 0)
{
lean_dec(v_a_805_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_804_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_804_);
lean_dec_ref(v___x_804_);
return _res;
}
else
{
if (lean_obj_tag(v_a_805_) == 0)
{
uint8_t v_contextDependent_810_; 
v_contextDependent_810_ = lean_ctor_get_uint8(v_a_805_, 1);
v___y_807_ = v_contextDependent_810_;
goto v___jp_806_;
}
else
{
uint8_t v_contextDependent_811_; 
v_contextDependent_811_ = lean_ctor_get_uint8(v_a_805_, sizeof(void*)*2 + 1);
v___y_807_ = v_contextDependent_811_;
goto v___jp_806_;
}
}
v___jp_806_:
{
if (v___y_807_ == 0)
{
lean_object* v___x_808_; uint8_t v_tag_809_; 
lean_dec_ref_known(v___x_804_, 1);
v___x_808_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_805_);
v_tag_809_ = 0;
struct lean_results_1 _res = {v___x_808_, v_tag_809_};
return _res;
}
else
{
lean_dec(v_a_805_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_804_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_804_);
lean_dec_ref(v___x_804_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_804_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_804_);
lean_dec_ref(v___x_804_);
return _res;
}
}
else
{
lean_dec_ref(v___y_788_);
lean_dec_ref(v___f_786_);
struct lean_results_1 _res = {v___y_800_, v___y_801_};
return _res;
}
}
else
{
uint8_t v_done_812_; 
v_done_812_ = lean_ctor_get_uint8(v___y_800_, sizeof(void*)*2);
if (v_done_812_ == 0)
{
lean_object* v_e_x27_813_; lean_object* v_proof_814_; uint8_t v_contextDependent_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_846_; 
v_e_x27_813_ = lean_ctor_get(v___y_800_, 0);
v_proof_814_ = lean_ctor_get(v___y_800_, 1);
v_contextDependent_815_ = lean_ctor_get_uint8(v___y_800_, sizeof(void*)*2 + 1);
v_isSharedCheck_846_ = !lean_is_exclusive(v___y_800_);
if (v_isSharedCheck_846_ == 0)
{
v___x_817_ = v___y_800_;
v_isShared_818_ = v_isSharedCheck_846_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_proof_814_);
lean_inc(v_e_x27_813_);
lean_dec(v___y_800_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_846_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; 
lean_inc(v___y_797_);
lean_inc_ref(v___y_796_);
lean_inc(v___y_795_);
lean_inc_ref(v___y_794_);
lean_inc(v___y_793_);
lean_inc_ref(v___y_792_);
lean_inc(v___y_791_);
lean_inc_ref(v___y_790_);
lean_inc(v___y_789_);
lean_inc_ref(v_e_x27_813_);
v___x_819_ = lean_apply_12(v___f_786_, v___x_799_, v_e_x27_813_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, lean_box(0));
if (lean_ptr_tag(v___x_819_) == 0)
{
lean_object* v_a_820_; 
v_a_820_ = lean_ctor_get(v___x_819_, 0);
lean_inc(v_a_820_);
lean_dec_ref_known(v___x_819_, 1);
if (lean_obj_tag(v_a_820_) == 0)
{
uint8_t v_done_821_; uint8_t v_contextDependent_822_; uint8_t v___y_824_; 
lean_dec_ref(v___y_788_);
v_done_821_ = lean_ctor_get_uint8(v_a_820_, 0);
v_contextDependent_822_ = lean_ctor_get_uint8(v_a_820_, 1);
lean_dec_ref_known(v_a_820_, 0);
if (v_contextDependent_815_ == 0)
{
v___y_824_ = v_contextDependent_822_;
goto v___jp_823_;
}
else
{
v___y_824_ = v_contextDependent_815_;
goto v___jp_823_;
}
v___jp_823_:
{
lean_object* v___x_826_; 
if (v_isShared_818_ == 0)
{
v___x_826_ = v___x_817_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_e_x27_813_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_proof_814_);
v___x_826_ = v_reuseFailAlloc_828_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
uint8_t v_tag_827_; 
lean_ctor_set_uint8(v___x_826_, sizeof(void*)*2, v_done_821_);
lean_ctor_set_uint8(v___x_826_, sizeof(void*)*2 + 1, v___y_824_);
v_tag_827_ = 0;
struct lean_results_1 _res = {v___x_826_, v_tag_827_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_829_; lean_object* v_proof_830_; uint8_t v_done_831_; uint8_t v_contextDependent_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_845_; 
lean_del_object(v___x_817_);
v_e_x27_829_ = lean_ctor_get(v_a_820_, 0);
v_proof_830_ = lean_ctor_get(v_a_820_, 1);
v_done_831_ = lean_ctor_get_uint8(v_a_820_, sizeof(void*)*2);
v_contextDependent_832_ = lean_ctor_get_uint8(v_a_820_, sizeof(void*)*2 + 1);
v_isSharedCheck_845_ = !lean_is_exclusive(v_a_820_);
if (v_isSharedCheck_845_ == 0)
{
v___x_834_ = v_a_820_;
v_isShared_835_ = v_isSharedCheck_845_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_proof_830_);
lean_inc(v_e_x27_829_);
lean_dec(v_a_820_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_845_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v___y_836_; uint8_t v___y_837_; 
lean_inc_ref(v_e_x27_829_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_788_, v_e_x27_813_, v_proof_814_, v_e_x27_829_, v_proof_830_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
if (v___y_837_ == 0)
{
uint8_t v___y_839_; 
if (v_contextDependent_815_ == 0)
{
v___y_839_ = v_contextDependent_832_;
goto v___jp_838_;
}
else
{
v___y_839_ = v_contextDependent_815_;
goto v___jp_838_;
}
v___jp_838_:
{
lean_object* v___x_841_; 
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 1, v___y_836_);
v___x_841_ = v___x_834_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v_e_x27_829_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v___y_836_);
lean_ctor_set_uint8(v_reuseFailAlloc_843_, sizeof(void*)*2, v_done_831_);
v___x_841_ = v_reuseFailAlloc_843_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
uint8_t v_tag_842_; 
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*2 + 1, v___y_839_);
v_tag_842_ = 0;
struct lean_results_1 _res = {v___x_841_, v_tag_842_};
return _res;
}
}
}
else
{
uint8_t v_tag_844_; 
lean_del_object(v___x_834_);
lean_dec_ref(v_e_x27_829_);
v_tag_844_ = 1;
struct lean_results_1 _res = {v___y_836_, v_tag_844_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_817_);
lean_dec_ref(v_proof_814_);
lean_dec_ref(v_e_x27_813_);
lean_dec_ref(v___y_788_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_819_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_819_);
lean_dec_ref(v___x_819_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_788_);
lean_dec_ref(v___f_786_);
struct lean_results_1 _res = {v___y_800_, v___y_801_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_788_);
lean_dec_ref(v___f_786_);
struct lean_results_1 _res = {v___y_800_, v___y_801_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__10___boxed(lean_object* v___f_847_, lean_object* v_x_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
lean_object* v_res_860_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__10(v___f_847_, v_x_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
lean_dec(v___y_854_);
lean_dec_ref(v___y_853_);
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec(v___y_850_);
return v_res_860_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__11(lean_object* v___f_861_, lean_object* v_x_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v___x_874_; lean_object* v___y_875_; uint8_t v___y_876_; 
v___x_874_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpDIte(v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
v___y_875_ = _res.v0;
v___y_876_ = _res.v1;
}
if (v___y_876_ == 0)
{
if (lean_obj_tag(v___y_875_) == 0)
{
uint8_t v_done_877_; 
v_done_877_ = lean_ctor_get_uint8(v___y_875_, 0);
if (v_done_877_ == 0)
{
uint8_t v_contextDependent_878_; lean_object* v___x_879_; 
v_contextDependent_878_ = lean_ctor_get_uint8(v___y_875_, 1);
lean_dec_ref_known(v___y_875_, 0);
lean_inc(v___y_872_);
lean_inc_ref(v___y_871_);
lean_inc(v___y_870_);
lean_inc_ref(v___y_869_);
lean_inc(v___y_868_);
lean_inc_ref(v___y_867_);
lean_inc(v___y_866_);
lean_inc_ref(v___y_865_);
lean_inc(v___y_864_);
v___x_879_ = lean_apply_12(v___f_861_, v___x_874_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, lean_box(0));
if (lean_ptr_tag(v___x_879_) == 0)
{
lean_object* v_a_880_; uint8_t v___y_882_; 
v_a_880_ = lean_ctor_get(v___x_879_, 0);
lean_inc(v_a_880_);
if (v_contextDependent_878_ == 0)
{
lean_dec(v_a_880_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_879_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_879_);
lean_dec_ref(v___x_879_);
return _res;
}
else
{
if (lean_obj_tag(v_a_880_) == 0)
{
uint8_t v_contextDependent_885_; 
v_contextDependent_885_ = lean_ctor_get_uint8(v_a_880_, 1);
v___y_882_ = v_contextDependent_885_;
goto v___jp_881_;
}
else
{
uint8_t v_contextDependent_886_; 
v_contextDependent_886_ = lean_ctor_get_uint8(v_a_880_, sizeof(void*)*2 + 1);
v___y_882_ = v_contextDependent_886_;
goto v___jp_881_;
}
}
v___jp_881_:
{
if (v___y_882_ == 0)
{
lean_object* v___x_883_; uint8_t v_tag_884_; 
lean_dec_ref_known(v___x_879_, 1);
v___x_883_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_880_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_883_, v_tag_884_};
return _res;
}
else
{
lean_dec(v_a_880_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_879_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_879_);
lean_dec_ref(v___x_879_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_879_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_879_);
lean_dec_ref(v___x_879_);
return _res;
}
}
else
{
lean_dec_ref(v___y_863_);
lean_dec_ref(v___f_861_);
struct lean_results_1 _res = {v___y_875_, v___y_876_};
return _res;
}
}
else
{
uint8_t v_done_887_; 
v_done_887_ = lean_ctor_get_uint8(v___y_875_, sizeof(void*)*2);
if (v_done_887_ == 0)
{
lean_object* v_e_x27_888_; lean_object* v_proof_889_; uint8_t v_contextDependent_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_921_; 
v_e_x27_888_ = lean_ctor_get(v___y_875_, 0);
v_proof_889_ = lean_ctor_get(v___y_875_, 1);
v_contextDependent_890_ = lean_ctor_get_uint8(v___y_875_, sizeof(void*)*2 + 1);
v_isSharedCheck_921_ = !lean_is_exclusive(v___y_875_);
if (v_isSharedCheck_921_ == 0)
{
v___x_892_ = v___y_875_;
v_isShared_893_ = v_isSharedCheck_921_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_proof_889_);
lean_inc(v_e_x27_888_);
lean_dec(v___y_875_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_921_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_894_; 
lean_inc(v___y_872_);
lean_inc_ref(v___y_871_);
lean_inc(v___y_870_);
lean_inc_ref(v___y_869_);
lean_inc(v___y_868_);
lean_inc_ref(v___y_867_);
lean_inc(v___y_866_);
lean_inc_ref(v___y_865_);
lean_inc(v___y_864_);
lean_inc_ref(v_e_x27_888_);
v___x_894_ = lean_apply_12(v___f_861_, v___x_874_, v_e_x27_888_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, lean_box(0));
if (lean_ptr_tag(v___x_894_) == 0)
{
lean_object* v_a_895_; 
v_a_895_ = lean_ctor_get(v___x_894_, 0);
lean_inc(v_a_895_);
lean_dec_ref_known(v___x_894_, 1);
if (lean_obj_tag(v_a_895_) == 0)
{
uint8_t v_done_896_; uint8_t v_contextDependent_897_; uint8_t v___y_899_; 
lean_dec_ref(v___y_863_);
v_done_896_ = lean_ctor_get_uint8(v_a_895_, 0);
v_contextDependent_897_ = lean_ctor_get_uint8(v_a_895_, 1);
lean_dec_ref_known(v_a_895_, 0);
if (v_contextDependent_890_ == 0)
{
v___y_899_ = v_contextDependent_897_;
goto v___jp_898_;
}
else
{
v___y_899_ = v_contextDependent_890_;
goto v___jp_898_;
}
v___jp_898_:
{
lean_object* v___x_901_; 
if (v_isShared_893_ == 0)
{
v___x_901_ = v___x_892_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v_e_x27_888_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v_proof_889_);
v___x_901_ = v_reuseFailAlloc_903_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
uint8_t v_tag_902_; 
lean_ctor_set_uint8(v___x_901_, sizeof(void*)*2, v_done_896_);
lean_ctor_set_uint8(v___x_901_, sizeof(void*)*2 + 1, v___y_899_);
v_tag_902_ = 0;
struct lean_results_1 _res = {v___x_901_, v_tag_902_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_904_; lean_object* v_proof_905_; uint8_t v_done_906_; uint8_t v_contextDependent_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_920_; 
lean_del_object(v___x_892_);
v_e_x27_904_ = lean_ctor_get(v_a_895_, 0);
v_proof_905_ = lean_ctor_get(v_a_895_, 1);
v_done_906_ = lean_ctor_get_uint8(v_a_895_, sizeof(void*)*2);
v_contextDependent_907_ = lean_ctor_get_uint8(v_a_895_, sizeof(void*)*2 + 1);
v_isSharedCheck_920_ = !lean_is_exclusive(v_a_895_);
if (v_isSharedCheck_920_ == 0)
{
v___x_909_ = v_a_895_;
v_isShared_910_ = v_isSharedCheck_920_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_proof_905_);
lean_inc(v_e_x27_904_);
lean_dec(v_a_895_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_920_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___y_911_; uint8_t v___y_912_; 
lean_inc_ref(v_e_x27_904_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_863_, v_e_x27_888_, v_proof_889_, v_e_x27_904_, v_proof_905_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
uint8_t v___y_914_; 
if (v_contextDependent_890_ == 0)
{
v___y_914_ = v_contextDependent_907_;
goto v___jp_913_;
}
else
{
v___y_914_ = v_contextDependent_890_;
goto v___jp_913_;
}
v___jp_913_:
{
lean_object* v___x_916_; 
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 1, v___y_911_);
v___x_916_ = v___x_909_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_e_x27_904_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v___y_911_);
lean_ctor_set_uint8(v_reuseFailAlloc_918_, sizeof(void*)*2, v_done_906_);
v___x_916_ = v_reuseFailAlloc_918_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
uint8_t v_tag_917_; 
lean_ctor_set_uint8(v___x_916_, sizeof(void*)*2 + 1, v___y_914_);
v_tag_917_ = 0;
struct lean_results_1 _res = {v___x_916_, v_tag_917_};
return _res;
}
}
}
else
{
uint8_t v_tag_919_; 
lean_del_object(v___x_909_);
lean_dec_ref(v_e_x27_904_);
v_tag_919_ = 1;
struct lean_results_1 _res = {v___y_911_, v_tag_919_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_892_);
lean_dec_ref(v_proof_889_);
lean_dec_ref(v_e_x27_888_);
lean_dec_ref(v___y_863_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_894_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_894_);
lean_dec_ref(v___x_894_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_863_);
lean_dec_ref(v___f_861_);
struct lean_results_1 _res = {v___y_875_, v___y_876_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_863_);
lean_dec_ref(v___f_861_);
struct lean_results_1 _res = {v___y_875_, v___y_876_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__11___boxed(lean_object* v___f_922_, lean_object* v_x_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
lean_object* v_res_935_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__11(v___f_922_, v_x_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_);
v_res_935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_935_, 0, _res.v0);
}
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec(v___y_931_);
lean_dec_ref(v___y_930_);
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
return v_res_935_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__12(lean_object* v___f_936_, lean_object* v_x_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v___x_949_; lean_object* v___y_950_; uint8_t v___y_951_; 
v___x_949_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpOr___redArg(v___y_938_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
if (v___y_951_ == 0)
{
if (lean_obj_tag(v___y_950_) == 0)
{
uint8_t v_done_952_; 
v_done_952_ = lean_ctor_get_uint8(v___y_950_, 0);
if (v_done_952_ == 0)
{
uint8_t v_contextDependent_953_; lean_object* v___x_954_; 
v_contextDependent_953_ = lean_ctor_get_uint8(v___y_950_, 1);
lean_dec_ref_known(v___y_950_, 0);
lean_inc(v___y_947_);
lean_inc_ref(v___y_946_);
lean_inc(v___y_945_);
lean_inc_ref(v___y_944_);
lean_inc(v___y_943_);
lean_inc_ref(v___y_942_);
lean_inc(v___y_941_);
lean_inc_ref(v___y_940_);
lean_inc(v___y_939_);
v___x_954_ = lean_apply_12(v___f_936_, v___x_949_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, lean_box(0));
if (lean_ptr_tag(v___x_954_) == 0)
{
lean_object* v_a_955_; uint8_t v___y_957_; 
v_a_955_ = lean_ctor_get(v___x_954_, 0);
lean_inc(v_a_955_);
if (v_contextDependent_953_ == 0)
{
lean_dec(v_a_955_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_954_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_954_);
lean_dec_ref(v___x_954_);
return _res;
}
else
{
if (lean_obj_tag(v_a_955_) == 0)
{
uint8_t v_contextDependent_960_; 
v_contextDependent_960_ = lean_ctor_get_uint8(v_a_955_, 1);
v___y_957_ = v_contextDependent_960_;
goto v___jp_956_;
}
else
{
uint8_t v_contextDependent_961_; 
v_contextDependent_961_ = lean_ctor_get_uint8(v_a_955_, sizeof(void*)*2 + 1);
v___y_957_ = v_contextDependent_961_;
goto v___jp_956_;
}
}
v___jp_956_:
{
if (v___y_957_ == 0)
{
lean_object* v___x_958_; uint8_t v_tag_959_; 
lean_dec_ref_known(v___x_954_, 1);
v___x_958_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_955_);
v_tag_959_ = 0;
struct lean_results_1 _res = {v___x_958_, v_tag_959_};
return _res;
}
else
{
lean_dec(v_a_955_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_954_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_954_);
lean_dec_ref(v___x_954_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_954_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_954_);
lean_dec_ref(v___x_954_);
return _res;
}
}
else
{
lean_dec_ref(v___y_938_);
lean_dec_ref(v___f_936_);
struct lean_results_1 _res = {v___y_950_, v___y_951_};
return _res;
}
}
else
{
uint8_t v_done_962_; 
v_done_962_ = lean_ctor_get_uint8(v___y_950_, sizeof(void*)*2);
if (v_done_962_ == 0)
{
lean_object* v_e_x27_963_; lean_object* v_proof_964_; uint8_t v_contextDependent_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_996_; 
v_e_x27_963_ = lean_ctor_get(v___y_950_, 0);
v_proof_964_ = lean_ctor_get(v___y_950_, 1);
v_contextDependent_965_ = lean_ctor_get_uint8(v___y_950_, sizeof(void*)*2 + 1);
v_isSharedCheck_996_ = !lean_is_exclusive(v___y_950_);
if (v_isSharedCheck_996_ == 0)
{
v___x_967_ = v___y_950_;
v_isShared_968_ = v_isSharedCheck_996_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_proof_964_);
lean_inc(v_e_x27_963_);
lean_dec(v___y_950_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_996_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; 
lean_inc(v___y_947_);
lean_inc_ref(v___y_946_);
lean_inc(v___y_945_);
lean_inc_ref(v___y_944_);
lean_inc(v___y_943_);
lean_inc_ref(v___y_942_);
lean_inc(v___y_941_);
lean_inc_ref(v___y_940_);
lean_inc(v___y_939_);
lean_inc_ref(v_e_x27_963_);
v___x_969_ = lean_apply_12(v___f_936_, v___x_949_, v_e_x27_963_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, lean_box(0));
if (lean_ptr_tag(v___x_969_) == 0)
{
lean_object* v_a_970_; 
v_a_970_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_a_970_);
lean_dec_ref_known(v___x_969_, 1);
if (lean_obj_tag(v_a_970_) == 0)
{
uint8_t v_done_971_; uint8_t v_contextDependent_972_; uint8_t v___y_974_; 
lean_dec_ref(v___y_938_);
v_done_971_ = lean_ctor_get_uint8(v_a_970_, 0);
v_contextDependent_972_ = lean_ctor_get_uint8(v_a_970_, 1);
lean_dec_ref_known(v_a_970_, 0);
if (v_contextDependent_965_ == 0)
{
v___y_974_ = v_contextDependent_972_;
goto v___jp_973_;
}
else
{
v___y_974_ = v_contextDependent_965_;
goto v___jp_973_;
}
v___jp_973_:
{
lean_object* v___x_976_; 
if (v_isShared_968_ == 0)
{
v___x_976_ = v___x_967_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_e_x27_963_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v_proof_964_);
v___x_976_ = v_reuseFailAlloc_978_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
uint8_t v_tag_977_; 
lean_ctor_set_uint8(v___x_976_, sizeof(void*)*2, v_done_971_);
lean_ctor_set_uint8(v___x_976_, sizeof(void*)*2 + 1, v___y_974_);
v_tag_977_ = 0;
struct lean_results_1 _res = {v___x_976_, v_tag_977_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_979_; lean_object* v_proof_980_; uint8_t v_done_981_; uint8_t v_contextDependent_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_995_; 
lean_del_object(v___x_967_);
v_e_x27_979_ = lean_ctor_get(v_a_970_, 0);
v_proof_980_ = lean_ctor_get(v_a_970_, 1);
v_done_981_ = lean_ctor_get_uint8(v_a_970_, sizeof(void*)*2);
v_contextDependent_982_ = lean_ctor_get_uint8(v_a_970_, sizeof(void*)*2 + 1);
v_isSharedCheck_995_ = !lean_is_exclusive(v_a_970_);
if (v_isSharedCheck_995_ == 0)
{
v___x_984_ = v_a_970_;
v_isShared_985_ = v_isSharedCheck_995_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_proof_980_);
lean_inc(v_e_x27_979_);
lean_dec(v_a_970_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_995_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___y_986_; uint8_t v___y_987_; 
lean_inc_ref(v_e_x27_979_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_938_, v_e_x27_963_, v_proof_964_, v_e_x27_979_, v_proof_980_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
v___y_986_ = _res.v0;
v___y_987_ = _res.v1;
}
if (v___y_987_ == 0)
{
uint8_t v___y_989_; 
if (v_contextDependent_965_ == 0)
{
v___y_989_ = v_contextDependent_982_;
goto v___jp_988_;
}
else
{
v___y_989_ = v_contextDependent_965_;
goto v___jp_988_;
}
v___jp_988_:
{
lean_object* v___x_991_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 1, v___y_986_);
v___x_991_ = v___x_984_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_e_x27_979_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v___y_986_);
lean_ctor_set_uint8(v_reuseFailAlloc_993_, sizeof(void*)*2, v_done_981_);
v___x_991_ = v_reuseFailAlloc_993_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
uint8_t v_tag_992_; 
lean_ctor_set_uint8(v___x_991_, sizeof(void*)*2 + 1, v___y_989_);
v_tag_992_ = 0;
struct lean_results_1 _res = {v___x_991_, v_tag_992_};
return _res;
}
}
}
else
{
uint8_t v_tag_994_; 
lean_del_object(v___x_984_);
lean_dec_ref(v_e_x27_979_);
v_tag_994_ = 1;
struct lean_results_1 _res = {v___y_986_, v_tag_994_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_967_);
lean_dec_ref(v_proof_964_);
lean_dec_ref(v_e_x27_963_);
lean_dec_ref(v___y_938_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_969_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_969_);
lean_dec_ref(v___x_969_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_938_);
lean_dec_ref(v___f_936_);
struct lean_results_1 _res = {v___y_950_, v___y_951_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_938_);
lean_dec_ref(v___f_936_);
struct lean_results_1 _res = {v___y_950_, v___y_951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__12___boxed(lean_object* v___f_997_, lean_object* v_x_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__12(v___f_997_, v_x_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__13(lean_object* v___f_1011_, lean_object* v_x_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v___x_1024_; lean_object* v___y_1025_; uint8_t v___y_1026_; 
v___x_1024_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_simpEq(v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_);
v___y_1025_ = _res.v0;
v___y_1026_ = _res.v1;
}
if (v___y_1026_ == 0)
{
if (lean_obj_tag(v___y_1025_) == 0)
{
uint8_t v_done_1027_; 
v_done_1027_ = lean_ctor_get_uint8(v___y_1025_, 0);
if (v_done_1027_ == 0)
{
uint8_t v_contextDependent_1028_; lean_object* v___x_1029_; 
v_contextDependent_1028_ = lean_ctor_get_uint8(v___y_1025_, 1);
lean_dec_ref_known(v___y_1025_, 0);
lean_inc(v___y_1022_);
lean_inc_ref(v___y_1021_);
lean_inc(v___y_1020_);
lean_inc_ref(v___y_1019_);
lean_inc(v___y_1018_);
lean_inc_ref(v___y_1017_);
lean_inc(v___y_1016_);
lean_inc_ref(v___y_1015_);
lean_inc(v___y_1014_);
v___x_1029_ = lean_apply_12(v___f_1011_, v___x_1024_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, lean_box(0));
if (lean_ptr_tag(v___x_1029_) == 0)
{
lean_object* v_a_1030_; uint8_t v___y_1032_; 
v_a_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_a_1030_);
if (v_contextDependent_1028_ == 0)
{
lean_dec(v_a_1030_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1029_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1029_);
lean_dec_ref(v___x_1029_);
return _res;
}
else
{
if (lean_obj_tag(v_a_1030_) == 0)
{
uint8_t v_contextDependent_1035_; 
v_contextDependent_1035_ = lean_ctor_get_uint8(v_a_1030_, 1);
v___y_1032_ = v_contextDependent_1035_;
goto v___jp_1031_;
}
else
{
uint8_t v_contextDependent_1036_; 
v_contextDependent_1036_ = lean_ctor_get_uint8(v_a_1030_, sizeof(void*)*2 + 1);
v___y_1032_ = v_contextDependent_1036_;
goto v___jp_1031_;
}
}
v___jp_1031_:
{
if (v___y_1032_ == 0)
{
lean_object* v___x_1033_; uint8_t v_tag_1034_; 
lean_dec_ref_known(v___x_1029_, 1);
v___x_1033_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1030_);
v_tag_1034_ = 0;
struct lean_results_1 _res = {v___x_1033_, v_tag_1034_};
return _res;
}
else
{
lean_dec(v_a_1030_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1029_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1029_);
lean_dec_ref(v___x_1029_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1029_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1029_);
lean_dec_ref(v___x_1029_);
return _res;
}
}
else
{
lean_dec_ref(v___y_1013_);
lean_dec_ref(v___f_1011_);
struct lean_results_1 _res = {v___y_1025_, v___y_1026_};
return _res;
}
}
else
{
uint8_t v_done_1037_; 
v_done_1037_ = lean_ctor_get_uint8(v___y_1025_, sizeof(void*)*2);
if (v_done_1037_ == 0)
{
lean_object* v_e_x27_1038_; lean_object* v_proof_1039_; uint8_t v_contextDependent_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1071_; 
v_e_x27_1038_ = lean_ctor_get(v___y_1025_, 0);
v_proof_1039_ = lean_ctor_get(v___y_1025_, 1);
v_contextDependent_1040_ = lean_ctor_get_uint8(v___y_1025_, sizeof(void*)*2 + 1);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___y_1025_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1042_ = v___y_1025_;
v_isShared_1043_ = v_isSharedCheck_1071_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_proof_1039_);
lean_inc(v_e_x27_1038_);
lean_dec(v___y_1025_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1071_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; 
lean_inc(v___y_1022_);
lean_inc_ref(v___y_1021_);
lean_inc(v___y_1020_);
lean_inc_ref(v___y_1019_);
lean_inc(v___y_1018_);
lean_inc_ref(v___y_1017_);
lean_inc(v___y_1016_);
lean_inc_ref(v___y_1015_);
lean_inc(v___y_1014_);
lean_inc_ref(v_e_x27_1038_);
v___x_1044_ = lean_apply_12(v___f_1011_, v___x_1024_, v_e_x27_1038_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, lean_box(0));
if (lean_ptr_tag(v___x_1044_) == 0)
{
lean_object* v_a_1045_; 
v_a_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_a_1045_);
lean_dec_ref_known(v___x_1044_, 1);
if (lean_obj_tag(v_a_1045_) == 0)
{
uint8_t v_done_1046_; uint8_t v_contextDependent_1047_; uint8_t v___y_1049_; 
lean_dec_ref(v___y_1013_);
v_done_1046_ = lean_ctor_get_uint8(v_a_1045_, 0);
v_contextDependent_1047_ = lean_ctor_get_uint8(v_a_1045_, 1);
lean_dec_ref_known(v_a_1045_, 0);
if (v_contextDependent_1040_ == 0)
{
v___y_1049_ = v_contextDependent_1047_;
goto v___jp_1048_;
}
else
{
v___y_1049_ = v_contextDependent_1040_;
goto v___jp_1048_;
}
v___jp_1048_:
{
lean_object* v___x_1051_; 
if (v_isShared_1043_ == 0)
{
v___x_1051_ = v___x_1042_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v_e_x27_1038_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_proof_1039_);
v___x_1051_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
uint8_t v_tag_1052_; 
lean_ctor_set_uint8(v___x_1051_, sizeof(void*)*2, v_done_1046_);
lean_ctor_set_uint8(v___x_1051_, sizeof(void*)*2 + 1, v___y_1049_);
v_tag_1052_ = 0;
struct lean_results_1 _res = {v___x_1051_, v_tag_1052_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1054_; lean_object* v_proof_1055_; uint8_t v_done_1056_; uint8_t v_contextDependent_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1070_; 
lean_del_object(v___x_1042_);
v_e_x27_1054_ = lean_ctor_get(v_a_1045_, 0);
v_proof_1055_ = lean_ctor_get(v_a_1045_, 1);
v_done_1056_ = lean_ctor_get_uint8(v_a_1045_, sizeof(void*)*2);
v_contextDependent_1057_ = lean_ctor_get_uint8(v_a_1045_, sizeof(void*)*2 + 1);
v_isSharedCheck_1070_ = !lean_is_exclusive(v_a_1045_);
if (v_isSharedCheck_1070_ == 0)
{
v___x_1059_ = v_a_1045_;
v_isShared_1060_ = v_isSharedCheck_1070_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_proof_1055_);
lean_inc(v_e_x27_1054_);
lean_dec(v_a_1045_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1070_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___y_1061_; uint8_t v___y_1062_; 
lean_inc_ref(v_e_x27_1054_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1013_, v_e_x27_1038_, v_proof_1039_, v_e_x27_1054_, v_proof_1055_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
uint8_t v___y_1064_; 
if (v_contextDependent_1040_ == 0)
{
v___y_1064_ = v_contextDependent_1057_;
goto v___jp_1063_;
}
else
{
v___y_1064_ = v_contextDependent_1040_;
goto v___jp_1063_;
}
v___jp_1063_:
{
lean_object* v___x_1066_; 
if (v_isShared_1060_ == 0)
{
lean_ctor_set(v___x_1059_, 1, v___y_1061_);
v___x_1066_ = v___x_1059_;
goto v_reusejp_1065_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_e_x27_1054_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v___y_1061_);
lean_ctor_set_uint8(v_reuseFailAlloc_1068_, sizeof(void*)*2, v_done_1056_);
v___x_1066_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1065_;
}
v_reusejp_1065_:
{
uint8_t v_tag_1067_; 
lean_ctor_set_uint8(v___x_1066_, sizeof(void*)*2 + 1, v___y_1064_);
v_tag_1067_ = 0;
struct lean_results_1 _res = {v___x_1066_, v_tag_1067_};
return _res;
}
}
}
else
{
uint8_t v_tag_1069_; 
lean_del_object(v___x_1059_);
lean_dec_ref(v_e_x27_1054_);
v_tag_1069_ = 1;
struct lean_results_1 _res = {v___y_1061_, v_tag_1069_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1042_);
lean_dec_ref(v_proof_1039_);
lean_dec_ref(v_e_x27_1038_);
lean_dec_ref(v___y_1013_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1044_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1044_);
lean_dec_ref(v___x_1044_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_1013_);
lean_dec_ref(v___f_1011_);
struct lean_results_1 _res = {v___y_1025_, v___y_1026_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_1013_);
lean_dec_ref(v___f_1011_);
struct lean_results_1 _res = {v___y_1025_, v___y_1026_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__13___boxed(lean_object* v___f_1072_, lean_object* v_x_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
lean_object* v_res_1085_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__13(v___f_1072_, v_x_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_);
v_res_1085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1085_, 0, _res.v0);
}
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1080_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
return v_res_1085_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__14(lean_object* v_post_1086_, lean_object* v___f_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1099_ = lean_box(0);
lean_inc(v___y_1097_);
lean_inc_ref(v___y_1096_);
lean_inc(v___y_1095_);
lean_inc_ref(v___y_1094_);
lean_inc(v___y_1093_);
lean_inc_ref(v___y_1092_);
lean_inc(v___y_1091_);
lean_inc_ref(v___y_1090_);
lean_inc(v___y_1089_);
lean_inc_ref(v___y_1088_);
v___x_1100_ = lean_apply_11(v_post_1086_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, lean_box(0));
if (lean_ptr_tag(v___x_1100_) == 0)
{
lean_object* v_a_1101_; 
v_a_1101_ = lean_ctor_get(v___x_1100_, 0);
lean_inc(v_a_1101_);
if (lean_obj_tag(v_a_1101_) == 0)
{
uint8_t v_done_1102_; 
v_done_1102_ = lean_ctor_get_uint8(v_a_1101_, 0);
if (v_done_1102_ == 0)
{
uint8_t v_contextDependent_1103_; lean_object* v___x_1104_; 
lean_dec_ref_known(v___x_1100_, 1);
v_contextDependent_1103_ = lean_ctor_get_uint8(v_a_1101_, 1);
lean_dec_ref_known(v_a_1101_, 0);
v___x_1104_ = lean_apply_12(v___f_1087_, v___x_1099_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, lean_box(0));
if (lean_ptr_tag(v___x_1104_) == 0)
{
lean_object* v_a_1105_; uint8_t v___y_1107_; 
v_a_1105_ = lean_ctor_get(v___x_1104_, 0);
lean_inc(v_a_1105_);
if (v_contextDependent_1103_ == 0)
{
lean_dec(v_a_1105_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1104_);
lean_dec_ref(v___x_1104_);
return _res;
}
else
{
if (lean_obj_tag(v_a_1105_) == 0)
{
uint8_t v_contextDependent_1110_; 
v_contextDependent_1110_ = lean_ctor_get_uint8(v_a_1105_, 1);
v___y_1107_ = v_contextDependent_1110_;
goto v___jp_1106_;
}
else
{
uint8_t v_contextDependent_1111_; 
v_contextDependent_1111_ = lean_ctor_get_uint8(v_a_1105_, sizeof(void*)*2 + 1);
v___y_1107_ = v_contextDependent_1111_;
goto v___jp_1106_;
}
}
v___jp_1106_:
{
if (v___y_1107_ == 0)
{
lean_object* v___x_1108_; uint8_t v_tag_1109_; 
lean_dec_ref_known(v___x_1104_, 1);
v___x_1108_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1105_);
v_tag_1109_ = 0;
struct lean_results_1 _res = {v___x_1108_, v_tag_1109_};
return _res;
}
else
{
lean_dec(v_a_1105_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1104_);
lean_dec_ref(v___x_1104_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1104_);
lean_dec_ref(v___x_1104_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1101_, 0);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec_ref(v___f_1087_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1100_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1100_);
lean_dec_ref(v___x_1100_);
return _res;
}
}
else
{
uint8_t v_done_1112_; 
v_done_1112_ = lean_ctor_get_uint8(v_a_1101_, sizeof(void*)*2);
if (v_done_1112_ == 0)
{
lean_object* v_e_x27_1113_; lean_object* v_proof_1114_; uint8_t v_contextDependent_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1146_; 
lean_dec_ref_known(v___x_1100_, 1);
v_e_x27_1113_ = lean_ctor_get(v_a_1101_, 0);
v_proof_1114_ = lean_ctor_get(v_a_1101_, 1);
v_contextDependent_1115_ = lean_ctor_get_uint8(v_a_1101_, sizeof(void*)*2 + 1);
v_isSharedCheck_1146_ = !lean_is_exclusive(v_a_1101_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1117_ = v_a_1101_;
v_isShared_1118_ = v_isSharedCheck_1146_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_proof_1114_);
lean_inc(v_e_x27_1113_);
lean_dec(v_a_1101_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1146_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v___x_1119_; 
lean_inc(v___y_1097_);
lean_inc_ref(v___y_1096_);
lean_inc(v___y_1095_);
lean_inc_ref(v___y_1094_);
lean_inc(v___y_1093_);
lean_inc_ref(v___y_1092_);
lean_inc_ref(v_e_x27_1113_);
v___x_1119_ = lean_apply_12(v___f_1087_, v___x_1099_, v_e_x27_1113_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, lean_box(0));
if (lean_ptr_tag(v___x_1119_) == 0)
{
lean_object* v_a_1120_; 
v_a_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1119_, 1);
if (lean_obj_tag(v_a_1120_) == 0)
{
uint8_t v_done_1121_; uint8_t v_contextDependent_1122_; uint8_t v___y_1124_; 
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec_ref(v___y_1088_);
v_done_1121_ = lean_ctor_get_uint8(v_a_1120_, 0);
v_contextDependent_1122_ = lean_ctor_get_uint8(v_a_1120_, 1);
lean_dec_ref_known(v_a_1120_, 0);
if (v_contextDependent_1115_ == 0)
{
v___y_1124_ = v_contextDependent_1122_;
goto v___jp_1123_;
}
else
{
v___y_1124_ = v_contextDependent_1115_;
goto v___jp_1123_;
}
v___jp_1123_:
{
lean_object* v___x_1126_; 
if (v_isShared_1118_ == 0)
{
v___x_1126_ = v___x_1117_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v_e_x27_1113_);
lean_ctor_set(v_reuseFailAlloc_1128_, 1, v_proof_1114_);
v___x_1126_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
uint8_t v_tag_1127_; 
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*2, v_done_1121_);
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*2 + 1, v___y_1124_);
v_tag_1127_ = 0;
struct lean_results_1 _res = {v___x_1126_, v_tag_1127_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1129_; lean_object* v_proof_1130_; uint8_t v_done_1131_; uint8_t v_contextDependent_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1145_; 
lean_del_object(v___x_1117_);
v_e_x27_1129_ = lean_ctor_get(v_a_1120_, 0);
v_proof_1130_ = lean_ctor_get(v_a_1120_, 1);
v_done_1131_ = lean_ctor_get_uint8(v_a_1120_, sizeof(void*)*2);
v_contextDependent_1132_ = lean_ctor_get_uint8(v_a_1120_, sizeof(void*)*2 + 1);
v_isSharedCheck_1145_ = !lean_is_exclusive(v_a_1120_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1134_ = v_a_1120_;
v_isShared_1135_ = v_isSharedCheck_1145_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_proof_1130_);
lean_inc(v_e_x27_1129_);
lean_dec(v_a_1120_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1145_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___y_1136_; uint8_t v___y_1137_; 
lean_inc_ref(v_e_x27_1129_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1088_, v_e_x27_1113_, v_proof_1114_, v_e_x27_1129_, v_proof_1130_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
v___y_1136_ = _res.v0;
v___y_1137_ = _res.v1;
}
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
if (v___y_1137_ == 0)
{
uint8_t v___y_1139_; 
if (v_contextDependent_1115_ == 0)
{
v___y_1139_ = v_contextDependent_1132_;
goto v___jp_1138_;
}
else
{
v___y_1139_ = v_contextDependent_1115_;
goto v___jp_1138_;
}
v___jp_1138_:
{
lean_object* v___x_1141_; 
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 1, v___y_1136_);
v___x_1141_ = v___x_1134_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v_e_x27_1129_);
lean_ctor_set(v_reuseFailAlloc_1143_, 1, v___y_1136_);
lean_ctor_set_uint8(v_reuseFailAlloc_1143_, sizeof(void*)*2, v_done_1131_);
v___x_1141_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
uint8_t v_tag_1142_; 
lean_ctor_set_uint8(v___x_1141_, sizeof(void*)*2 + 1, v___y_1139_);
v_tag_1142_ = 0;
struct lean_results_1 _res = {v___x_1141_, v_tag_1142_};
return _res;
}
}
}
else
{
uint8_t v_tag_1144_; 
lean_del_object(v___x_1134_);
lean_dec_ref(v_e_x27_1129_);
v_tag_1144_ = 1;
struct lean_results_1 _res = {v___y_1136_, v_tag_1144_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1117_);
lean_dec_ref(v_proof_1114_);
lean_dec_ref(v_e_x27_1113_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec_ref(v___y_1088_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1119_);
lean_dec_ref(v___x_1119_);
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_1101_, 2);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec_ref(v___f_1087_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1100_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1100_);
lean_dec_ref(v___x_1100_);
return _res;
}
}
}
else
{
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec_ref(v___f_1087_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1100_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1100_);
lean_dec_ref(v___x_1100_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__14___boxed(lean_object* v_post_1147_, lean_object* v___f_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v_res_1160_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__14(v_post_1147_, v___f_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v_res_1160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1160_, 0, _res.v0);
}
return v_res_1160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15(lean_object* v_x_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v___x_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
v___x_1177_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(v___y_1166_, v___x_1177_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
if (v___y_1179_ == 0)
{
if (lean_obj_tag(v___y_1178_) == 0)
{
uint8_t v_done_1180_; 
v_done_1180_ = lean_ctor_get_uint8(v___y_1178_, 0);
if (v_done_1180_ == 0)
{
uint8_t v_contextDependent_1181_; lean_object* v___y_1182_; uint8_t v___y_1183_; 
v_contextDependent_1181_ = lean_ctor_get_uint8(v___y_1178_, 1);
lean_dec_ref_known(v___y_1178_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpNatRel___redArg(v___y_1166_, v___y_1170_, v___y_1173_);
v___y_1182_ = _res.v0;
v___y_1183_ = _res.v1;
}
if (v___y_1183_ == 0)
{
uint8_t v___y_1185_; 
if (v_contextDependent_1181_ == 0)
{
struct lean_results_1 _res = {v___y_1182_, v___y_1183_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1182_) == 0)
{
uint8_t v_contextDependent_1188_; 
v_contextDependent_1188_ = lean_ctor_get_uint8(v___y_1182_, 1);
v___y_1185_ = v_contextDependent_1188_;
goto v___jp_1184_;
}
else
{
uint8_t v_contextDependent_1189_; 
v_contextDependent_1189_ = lean_ctor_get_uint8(v___y_1182_, sizeof(void*)*2 + 1);
v___y_1185_ = v_contextDependent_1189_;
goto v___jp_1184_;
}
}
v___jp_1184_:
{
if (v___y_1185_ == 0)
{
lean_object* v___x_1186_; uint8_t v_tag_1187_; 
v___x_1186_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1182_);
v_tag_1187_ = 0;
struct lean_results_1 _res = {v___x_1186_, v_tag_1187_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1182_, v___y_1183_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1182_, v___y_1183_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1166_);
struct lean_results_1 _res = {v___y_1178_, v___y_1179_};
return _res;
}
}
else
{
uint8_t v_done_1190_; 
v_done_1190_ = lean_ctor_get_uint8(v___y_1178_, sizeof(void*)*2);
if (v_done_1190_ == 0)
{
lean_object* v_e_x27_1191_; lean_object* v_proof_1192_; uint8_t v_contextDependent_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1224_; 
v_e_x27_1191_ = lean_ctor_get(v___y_1178_, 0);
v_proof_1192_ = lean_ctor_get(v___y_1178_, 1);
v_contextDependent_1193_ = lean_ctor_get_uint8(v___y_1178_, sizeof(void*)*2 + 1);
v_isSharedCheck_1224_ = !lean_is_exclusive(v___y_1178_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1195_ = v___y_1178_;
v_isShared_1196_ = v_isSharedCheck_1224_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_proof_1192_);
lean_inc(v_e_x27_1191_);
lean_dec(v___y_1178_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1224_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___y_1197_; uint8_t v___y_1198_; 
lean_inc_ref(v_e_x27_1191_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpNatRel___redArg(v_e_x27_1191_, v___y_1170_, v___y_1173_);
v___y_1197_ = _res.v0;
v___y_1198_ = _res.v1;
}
if (v___y_1198_ == 0)
{
if (lean_obj_tag(v___y_1197_) == 0)
{
uint8_t v_done_1199_; uint8_t v_contextDependent_1200_; uint8_t v___y_1202_; 
lean_dec_ref(v___y_1166_);
v_done_1199_ = lean_ctor_get_uint8(v___y_1197_, 0);
v_contextDependent_1200_ = lean_ctor_get_uint8(v___y_1197_, 1);
lean_dec_ref_known(v___y_1197_, 0);
if (v_contextDependent_1193_ == 0)
{
v___y_1202_ = v_contextDependent_1200_;
goto v___jp_1201_;
}
else
{
v___y_1202_ = v_contextDependent_1193_;
goto v___jp_1201_;
}
v___jp_1201_:
{
lean_object* v___x_1204_; 
if (v_isShared_1196_ == 0)
{
v___x_1204_ = v___x_1195_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_e_x27_1191_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_proof_1192_);
v___x_1204_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
uint8_t v_tag_1205_; 
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*2, v_done_1199_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*2 + 1, v___y_1202_);
v_tag_1205_ = 0;
struct lean_results_1 _res = {v___x_1204_, v_tag_1205_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1207_; lean_object* v_proof_1208_; uint8_t v_done_1209_; uint8_t v_contextDependent_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1223_; 
lean_del_object(v___x_1195_);
v_e_x27_1207_ = lean_ctor_get(v___y_1197_, 0);
v_proof_1208_ = lean_ctor_get(v___y_1197_, 1);
v_done_1209_ = lean_ctor_get_uint8(v___y_1197_, sizeof(void*)*2);
v_contextDependent_1210_ = lean_ctor_get_uint8(v___y_1197_, sizeof(void*)*2 + 1);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___y_1197_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1212_ = v___y_1197_;
v_isShared_1213_ = v_isSharedCheck_1223_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_proof_1208_);
lean_inc(v_e_x27_1207_);
lean_dec(v___y_1197_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1223_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___y_1214_; uint8_t v___y_1215_; 
lean_inc_ref(v_e_x27_1207_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1166_, v_e_x27_1191_, v_proof_1192_, v_e_x27_1207_, v_proof_1208_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v___y_1214_ = _res.v0;
v___y_1215_ = _res.v1;
}
if (v___y_1215_ == 0)
{
uint8_t v___y_1217_; 
if (v_contextDependent_1193_ == 0)
{
v___y_1217_ = v_contextDependent_1210_;
goto v___jp_1216_;
}
else
{
v___y_1217_ = v_contextDependent_1193_;
goto v___jp_1216_;
}
v___jp_1216_:
{
lean_object* v___x_1219_; 
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 1, v___y_1214_);
v___x_1219_ = v___x_1212_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v_e_x27_1207_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v___y_1214_);
lean_ctor_set_uint8(v_reuseFailAlloc_1221_, sizeof(void*)*2, v_done_1209_);
v___x_1219_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
uint8_t v_tag_1220_; 
lean_ctor_set_uint8(v___x_1219_, sizeof(void*)*2 + 1, v___y_1217_);
v_tag_1220_ = 0;
struct lean_results_1 _res = {v___x_1219_, v_tag_1220_};
return _res;
}
}
}
else
{
uint8_t v_tag_1222_; 
lean_del_object(v___x_1212_);
lean_dec_ref(v_e_x27_1207_);
v_tag_1222_ = 1;
struct lean_results_1 _res = {v___y_1214_, v_tag_1222_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1195_);
lean_dec_ref(v_proof_1192_);
lean_dec_ref(v_e_x27_1191_);
lean_dec_ref(v___y_1166_);
struct lean_results_1 _res = {v___y_1197_, v___y_1198_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_1166_);
struct lean_results_1 _res = {v___y_1178_, v___y_1179_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_1166_);
struct lean_results_1 _res = {v___y_1178_, v___y_1179_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15___boxed(lean_object* v_x_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
lean_object* v_res_1237_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__15(v_x_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
v_res_1237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1237_, 0, _res.v0);
}
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
return v_res_1237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__16(lean_object* v_thms_1238_, lean_object* v___x_1239_, lean_object* v_x_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v_pre_1252_; 
v_pre_1252_ = lean_ctor_get(v_thms_1238_, 0);
return l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_pre_1252_, v___x_1239_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__16___boxed(lean_object* v_thms_1255_, lean_object* v___x_1256_, lean_object* v_x_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v_res_1269_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__16(v_thms_1255_, v___x_1256_, v_x_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
lean_dec(v___y_1263_);
lean_dec_ref(v___y_1262_);
lean_dec(v___y_1261_);
lean_dec_ref(v___y_1260_);
lean_dec(v___y_1259_);
lean_dec_ref(v_thms_1255_);
return v_res_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__17(lean_object* v_pre_1270_, lean_object* v___f_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = lean_box(0);
lean_inc(v___y_1281_);
lean_inc_ref(v___y_1280_);
lean_inc(v___y_1279_);
lean_inc_ref(v___y_1278_);
lean_inc(v___y_1277_);
lean_inc_ref(v___y_1276_);
lean_inc(v___y_1275_);
lean_inc_ref(v___y_1274_);
lean_inc(v___y_1273_);
lean_inc_ref(v___y_1272_);
v___x_1284_ = lean_apply_11(v_pre_1270_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, lean_box(0));
if (lean_ptr_tag(v___x_1284_) == 0)
{
lean_object* v_a_1285_; 
v_a_1285_ = lean_ctor_get(v___x_1284_, 0);
lean_inc(v_a_1285_);
if (lean_obj_tag(v_a_1285_) == 0)
{
uint8_t v_done_1286_; 
v_done_1286_ = lean_ctor_get_uint8(v_a_1285_, 0);
if (v_done_1286_ == 0)
{
uint8_t v_contextDependent_1287_; lean_object* v___x_1288_; 
lean_dec_ref_known(v___x_1284_, 1);
v_contextDependent_1287_ = lean_ctor_get_uint8(v_a_1285_, 1);
lean_dec_ref_known(v_a_1285_, 0);
v___x_1288_ = lean_apply_12(v___f_1271_, v___x_1283_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, lean_box(0));
if (lean_ptr_tag(v___x_1288_) == 0)
{
lean_object* v_a_1289_; uint8_t v___y_1291_; 
v_a_1289_ = lean_ctor_get(v___x_1288_, 0);
lean_inc(v_a_1289_);
if (v_contextDependent_1287_ == 0)
{
lean_dec(v_a_1289_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1288_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1288_);
lean_dec_ref(v___x_1288_);
return _res;
}
else
{
if (lean_obj_tag(v_a_1289_) == 0)
{
uint8_t v_contextDependent_1294_; 
v_contextDependent_1294_ = lean_ctor_get_uint8(v_a_1289_, 1);
v___y_1291_ = v_contextDependent_1294_;
goto v___jp_1290_;
}
else
{
uint8_t v_contextDependent_1295_; 
v_contextDependent_1295_ = lean_ctor_get_uint8(v_a_1289_, sizeof(void*)*2 + 1);
v___y_1291_ = v_contextDependent_1295_;
goto v___jp_1290_;
}
}
v___jp_1290_:
{
if (v___y_1291_ == 0)
{
lean_object* v___x_1292_; uint8_t v_tag_1293_; 
lean_dec_ref_known(v___x_1288_, 1);
v___x_1292_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1289_);
v_tag_1293_ = 0;
struct lean_results_1 _res = {v___x_1292_, v_tag_1293_};
return _res;
}
else
{
lean_dec(v_a_1289_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1288_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1288_);
lean_dec_ref(v___x_1288_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1288_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1288_);
lean_dec_ref(v___x_1288_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1285_, 0);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec_ref(v___f_1271_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1284_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1284_);
lean_dec_ref(v___x_1284_);
return _res;
}
}
else
{
uint8_t v_done_1296_; 
v_done_1296_ = lean_ctor_get_uint8(v_a_1285_, sizeof(void*)*2);
if (v_done_1296_ == 0)
{
lean_object* v_e_x27_1297_; lean_object* v_proof_1298_; uint8_t v_contextDependent_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1330_; 
lean_dec_ref_known(v___x_1284_, 1);
v_e_x27_1297_ = lean_ctor_get(v_a_1285_, 0);
v_proof_1298_ = lean_ctor_get(v_a_1285_, 1);
v_contextDependent_1299_ = lean_ctor_get_uint8(v_a_1285_, sizeof(void*)*2 + 1);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_a_1285_);
if (v_isSharedCheck_1330_ == 0)
{
v___x_1301_ = v_a_1285_;
v_isShared_1302_ = v_isSharedCheck_1330_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_proof_1298_);
lean_inc(v_e_x27_1297_);
lean_dec(v_a_1285_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1330_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1303_; 
lean_inc(v___y_1281_);
lean_inc_ref(v___y_1280_);
lean_inc(v___y_1279_);
lean_inc_ref(v___y_1278_);
lean_inc(v___y_1277_);
lean_inc_ref(v___y_1276_);
lean_inc_ref(v_e_x27_1297_);
v___x_1303_ = lean_apply_12(v___f_1271_, v___x_1283_, v_e_x27_1297_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, lean_box(0));
if (lean_ptr_tag(v___x_1303_) == 0)
{
lean_object* v_a_1304_; 
v_a_1304_ = lean_ctor_get(v___x_1303_, 0);
lean_inc(v_a_1304_);
lean_dec_ref_known(v___x_1303_, 1);
if (lean_obj_tag(v_a_1304_) == 0)
{
uint8_t v_done_1305_; uint8_t v_contextDependent_1306_; uint8_t v___y_1308_; 
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec_ref(v___y_1272_);
v_done_1305_ = lean_ctor_get_uint8(v_a_1304_, 0);
v_contextDependent_1306_ = lean_ctor_get_uint8(v_a_1304_, 1);
lean_dec_ref_known(v_a_1304_, 0);
if (v_contextDependent_1299_ == 0)
{
v___y_1308_ = v_contextDependent_1306_;
goto v___jp_1307_;
}
else
{
v___y_1308_ = v_contextDependent_1299_;
goto v___jp_1307_;
}
v___jp_1307_:
{
lean_object* v___x_1310_; 
if (v_isShared_1302_ == 0)
{
v___x_1310_ = v___x_1301_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v_e_x27_1297_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v_proof_1298_);
v___x_1310_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
uint8_t v_tag_1311_; 
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*2, v_done_1305_);
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*2 + 1, v___y_1308_);
v_tag_1311_ = 0;
struct lean_results_1 _res = {v___x_1310_, v_tag_1311_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1313_; lean_object* v_proof_1314_; uint8_t v_done_1315_; uint8_t v_contextDependent_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1329_; 
lean_del_object(v___x_1301_);
v_e_x27_1313_ = lean_ctor_get(v_a_1304_, 0);
v_proof_1314_ = lean_ctor_get(v_a_1304_, 1);
v_done_1315_ = lean_ctor_get_uint8(v_a_1304_, sizeof(void*)*2);
v_contextDependent_1316_ = lean_ctor_get_uint8(v_a_1304_, sizeof(void*)*2 + 1);
v_isSharedCheck_1329_ = !lean_is_exclusive(v_a_1304_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1318_ = v_a_1304_;
v_isShared_1319_ = v_isSharedCheck_1329_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_proof_1314_);
lean_inc(v_e_x27_1313_);
lean_dec(v_a_1304_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1329_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___y_1320_; uint8_t v___y_1321_; 
lean_inc_ref(v_e_x27_1313_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1272_, v_e_x27_1297_, v_proof_1298_, v_e_x27_1313_, v_proof_1314_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v___y_1320_ = _res.v0;
v___y_1321_ = _res.v1;
}
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
if (v___y_1321_ == 0)
{
uint8_t v___y_1323_; 
if (v_contextDependent_1299_ == 0)
{
v___y_1323_ = v_contextDependent_1316_;
goto v___jp_1322_;
}
else
{
v___y_1323_ = v_contextDependent_1299_;
goto v___jp_1322_;
}
v___jp_1322_:
{
lean_object* v___x_1325_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 1, v___y_1320_);
v___x_1325_ = v___x_1318_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_e_x27_1313_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v___y_1320_);
lean_ctor_set_uint8(v_reuseFailAlloc_1327_, sizeof(void*)*2, v_done_1315_);
v___x_1325_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
uint8_t v_tag_1326_; 
lean_ctor_set_uint8(v___x_1325_, sizeof(void*)*2 + 1, v___y_1323_);
v_tag_1326_ = 0;
struct lean_results_1 _res = {v___x_1325_, v_tag_1326_};
return _res;
}
}
}
else
{
uint8_t v_tag_1328_; 
lean_del_object(v___x_1318_);
lean_dec_ref(v_e_x27_1313_);
v_tag_1328_ = 1;
struct lean_results_1 _res = {v___y_1320_, v_tag_1328_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1301_);
lean_dec_ref(v_proof_1298_);
lean_dec_ref(v_e_x27_1297_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec_ref(v___y_1272_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1303_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1303_);
lean_dec_ref(v___x_1303_);
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_1285_, 2);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec_ref(v___f_1271_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1284_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1284_);
lean_dec_ref(v___x_1284_);
return _res;
}
}
}
else
{
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec_ref(v___f_1271_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1284_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1284_);
lean_dec_ref(v___x_1284_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__17___boxed(lean_object* v_pre_1331_, lean_object* v___f_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
lean_object* v_res_1344_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__17(v_pre_1331_, v___f_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
v_res_1344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1344_, 0, _res.v0);
}
return v_res_1344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__18(lean_object* v_post_1345_, lean_object* v___x_1346_, lean_object* v___f_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v___x_1359_; lean_object* v___y_1360_; uint8_t v___y_1361_; 
v___x_1359_ = lean_box(0);
lean_inc_ref(v___y_1348_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_post_1345_, v___x_1346_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
v___y_1360_ = _res.v0;
v___y_1361_ = _res.v1;
}
if (v___y_1361_ == 0)
{
if (lean_obj_tag(v___y_1360_) == 0)
{
uint8_t v_done_1362_; 
v_done_1362_ = lean_ctor_get_uint8(v___y_1360_, 0);
if (v_done_1362_ == 0)
{
uint8_t v_contextDependent_1363_; lean_object* v___x_1364_; 
v_contextDependent_1363_ = lean_ctor_get_uint8(v___y_1360_, 1);
lean_dec_ref_known(v___y_1360_, 0);
v___x_1364_ = lean_apply_12(v___f_1347_, v___x_1359_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, lean_box(0));
if (lean_ptr_tag(v___x_1364_) == 0)
{
lean_object* v_a_1365_; uint8_t v___y_1367_; 
v_a_1365_ = lean_ctor_get(v___x_1364_, 0);
lean_inc(v_a_1365_);
if (v_contextDependent_1363_ == 0)
{
lean_dec(v_a_1365_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1364_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1364_);
lean_dec_ref(v___x_1364_);
return _res;
}
else
{
if (lean_obj_tag(v_a_1365_) == 0)
{
uint8_t v_contextDependent_1370_; 
v_contextDependent_1370_ = lean_ctor_get_uint8(v_a_1365_, 1);
v___y_1367_ = v_contextDependent_1370_;
goto v___jp_1366_;
}
else
{
uint8_t v_contextDependent_1371_; 
v_contextDependent_1371_ = lean_ctor_get_uint8(v_a_1365_, sizeof(void*)*2 + 1);
v___y_1367_ = v_contextDependent_1371_;
goto v___jp_1366_;
}
}
v___jp_1366_:
{
if (v___y_1367_ == 0)
{
lean_object* v___x_1368_; uint8_t v_tag_1369_; 
lean_dec_ref_known(v___x_1364_, 1);
v___x_1368_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1365_);
v_tag_1369_ = 0;
struct lean_results_1 _res = {v___x_1368_, v_tag_1369_};
return _res;
}
else
{
lean_dec(v_a_1365_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1364_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1364_);
lean_dec_ref(v___x_1364_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1364_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1364_);
lean_dec_ref(v___x_1364_);
return _res;
}
}
else
{
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec_ref(v___f_1347_);
struct lean_results_1 _res = {v___y_1360_, v___y_1361_};
return _res;
}
}
else
{
uint8_t v_done_1372_; 
v_done_1372_ = lean_ctor_get_uint8(v___y_1360_, sizeof(void*)*2);
if (v_done_1372_ == 0)
{
lean_object* v_e_x27_1373_; lean_object* v_proof_1374_; uint8_t v_contextDependent_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1406_; 
v_e_x27_1373_ = lean_ctor_get(v___y_1360_, 0);
v_proof_1374_ = lean_ctor_get(v___y_1360_, 1);
v_contextDependent_1375_ = lean_ctor_get_uint8(v___y_1360_, sizeof(void*)*2 + 1);
v_isSharedCheck_1406_ = !lean_is_exclusive(v___y_1360_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1377_ = v___y_1360_;
v_isShared_1378_ = v_isSharedCheck_1406_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_proof_1374_);
lean_inc(v_e_x27_1373_);
lean_dec(v___y_1360_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1406_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1379_; 
lean_inc(v___y_1357_);
lean_inc_ref(v___y_1356_);
lean_inc(v___y_1355_);
lean_inc_ref(v___y_1354_);
lean_inc(v___y_1353_);
lean_inc_ref(v___y_1352_);
lean_inc_ref(v_e_x27_1373_);
v___x_1379_ = lean_apply_12(v___f_1347_, v___x_1359_, v_e_x27_1373_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, lean_box(0));
if (lean_ptr_tag(v___x_1379_) == 0)
{
lean_object* v_a_1380_; 
v_a_1380_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_a_1380_);
lean_dec_ref_known(v___x_1379_, 1);
if (lean_obj_tag(v_a_1380_) == 0)
{
uint8_t v_done_1381_; uint8_t v_contextDependent_1382_; uint8_t v___y_1384_; 
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec_ref(v___y_1348_);
v_done_1381_ = lean_ctor_get_uint8(v_a_1380_, 0);
v_contextDependent_1382_ = lean_ctor_get_uint8(v_a_1380_, 1);
lean_dec_ref_known(v_a_1380_, 0);
if (v_contextDependent_1375_ == 0)
{
v___y_1384_ = v_contextDependent_1382_;
goto v___jp_1383_;
}
else
{
v___y_1384_ = v_contextDependent_1375_;
goto v___jp_1383_;
}
v___jp_1383_:
{
lean_object* v___x_1386_; 
if (v_isShared_1378_ == 0)
{
v___x_1386_ = v___x_1377_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v_e_x27_1373_);
lean_ctor_set(v_reuseFailAlloc_1388_, 1, v_proof_1374_);
v___x_1386_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
uint8_t v_tag_1387_; 
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*2, v_done_1381_);
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*2 + 1, v___y_1384_);
v_tag_1387_ = 0;
struct lean_results_1 _res = {v___x_1386_, v_tag_1387_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1389_; lean_object* v_proof_1390_; uint8_t v_done_1391_; uint8_t v_contextDependent_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1405_; 
lean_del_object(v___x_1377_);
v_e_x27_1389_ = lean_ctor_get(v_a_1380_, 0);
v_proof_1390_ = lean_ctor_get(v_a_1380_, 1);
v_done_1391_ = lean_ctor_get_uint8(v_a_1380_, sizeof(void*)*2);
v_contextDependent_1392_ = lean_ctor_get_uint8(v_a_1380_, sizeof(void*)*2 + 1);
v_isSharedCheck_1405_ = !lean_is_exclusive(v_a_1380_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1394_ = v_a_1380_;
v_isShared_1395_ = v_isSharedCheck_1405_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_proof_1390_);
lean_inc(v_e_x27_1389_);
lean_dec(v_a_1380_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1405_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v___y_1396_; uint8_t v___y_1397_; 
lean_inc_ref(v_e_x27_1389_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1348_, v_e_x27_1373_, v_proof_1374_, v_e_x27_1389_, v_proof_1390_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
v___y_1396_ = _res.v0;
v___y_1397_ = _res.v1;
}
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
if (v___y_1397_ == 0)
{
uint8_t v___y_1399_; 
if (v_contextDependent_1375_ == 0)
{
v___y_1399_ = v_contextDependent_1392_;
goto v___jp_1398_;
}
else
{
v___y_1399_ = v_contextDependent_1375_;
goto v___jp_1398_;
}
v___jp_1398_:
{
lean_object* v___x_1401_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 1, v___y_1396_);
v___x_1401_ = v___x_1394_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v_e_x27_1389_);
lean_ctor_set(v_reuseFailAlloc_1403_, 1, v___y_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1403_, sizeof(void*)*2, v_done_1391_);
v___x_1401_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
uint8_t v_tag_1402_; 
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*2 + 1, v___y_1399_);
v_tag_1402_ = 0;
struct lean_results_1 _res = {v___x_1401_, v_tag_1402_};
return _res;
}
}
}
else
{
uint8_t v_tag_1404_; 
lean_del_object(v___x_1394_);
lean_dec_ref(v_e_x27_1389_);
v_tag_1404_ = 1;
struct lean_results_1 _res = {v___y_1396_, v_tag_1404_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1377_);
lean_dec_ref(v_proof_1374_);
lean_dec_ref(v_e_x27_1373_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec_ref(v___y_1348_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1379_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1379_);
lean_dec_ref(v___x_1379_);
return _res;
}
}
}
else
{
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec_ref(v___f_1347_);
struct lean_results_1 _res = {v___y_1360_, v___y_1361_};
return _res;
}
}
}
else
{
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec_ref(v___f_1347_);
struct lean_results_1 _res = {v___y_1360_, v___y_1361_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__18___boxed(lean_object* v_post_1407_, lean_object* v___x_1408_, lean_object* v___f_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__18(v_post_1407_, v___x_1408_, v___f_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec_ref(v_post_1407_);
return v_res_1421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__19(lean_object* v___f_1422_, lean_object* v_post_1423_, lean_object* v___x_1424_, lean_object* v___f_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
lean_object* v___y_1438_; uint8_t v___y_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; uint8_t v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1447_; uint8_t v___y_1448_; lean_object* v___y_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; lean_object* v___x_1457_; lean_object* v___y_1459_; lean_object* v_e_x27_1460_; lean_object* v_proof_1461_; uint8_t v_done_1462_; uint8_t v_contextDependent_1463_; lean_object* v___y_1477_; lean_object* v_a_1478_; lean_object* v___y_1489_; uint8_t v___y_1490_; 
v___x_1457_ = lean_box(0);
lean_inc_ref(v___y_1426_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_post_1423_, v___x_1424_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
v___y_1489_ = _res.v0;
v___y_1490_ = _res.v1;
}
if (v___y_1490_ == 0)
{
if (lean_obj_tag(v___y_1489_) == 0)
{
uint8_t v_done_1491_; 
v_done_1491_ = lean_ctor_get_uint8(v___y_1489_, 0);
if (v_done_1491_ == 0)
{
uint8_t v_contextDependent_1492_; lean_object* v___x_1493_; 
v_contextDependent_1492_ = lean_ctor_get_uint8(v___y_1489_, 1);
lean_dec_ref_known(v___y_1489_, 0);
lean_inc(v___y_1435_);
lean_inc_ref(v___y_1434_);
lean_inc(v___y_1433_);
lean_inc_ref(v___y_1432_);
lean_inc(v___y_1431_);
lean_inc_ref(v___y_1430_);
lean_inc(v___y_1429_);
lean_inc_ref(v___y_1428_);
lean_inc(v___y_1427_);
lean_inc_ref(v___y_1426_);
v___x_1493_ = lean_apply_12(v___f_1425_, v___x_1457_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, lean_box(0));
if (lean_ptr_tag(v___x_1493_) == 0)
{
lean_object* v_a_1494_; uint8_t v___y_1496_; 
v_a_1494_ = lean_ctor_get(v___x_1493_, 0);
lean_inc(v_a_1494_);
if (v_contextDependent_1492_ == 0)
{
v___y_1477_ = v___x_1493_;
v_a_1478_ = v_a_1494_;
goto v___jp_1476_;
}
else
{
if (lean_obj_tag(v_a_1494_) == 0)
{
uint8_t v_contextDependent_1506_; 
v_contextDependent_1506_ = lean_ctor_get_uint8(v_a_1494_, 1);
v___y_1496_ = v_contextDependent_1506_;
goto v___jp_1495_;
}
else
{
uint8_t v_contextDependent_1507_; 
v_contextDependent_1507_ = lean_ctor_get_uint8(v_a_1494_, sizeof(void*)*2 + 1);
v___y_1496_ = v_contextDependent_1507_;
goto v___jp_1495_;
}
}
v___jp_1495_:
{
if (v___y_1496_ == 0)
{
lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1504_; 
v_isSharedCheck_1504_ = !lean_is_exclusive(v___x_1493_);
if (v_isSharedCheck_1504_ == 0)
{
lean_object* v_unused_1505_; 
v_unused_1505_ = lean_ctor_get(v___x_1493_, 0);
lean_dec(v_unused_1505_);
v___x_1498_ = v___x_1493_;
v_isShared_1499_ = v_isSharedCheck_1504_;
goto v_resetjp_1497_;
}
else
{
lean_dec(v___x_1493_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1504_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1500_; lean_object* v___x_1502_; 
v___x_1500_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1494_);
lean_inc_ref(v___x_1500_);
if (v_isShared_1499_ == 0)
{
lean_ctor_set(v___x_1498_, 0, v___x_1500_);
v___x_1502_ = v___x_1498_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___x_1500_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
v___y_1477_ = v___x_1502_;
v_a_1478_ = v___x_1500_;
goto v___jp_1476_;
}
}
}
else
{
v___y_1477_ = v___x_1493_;
v_a_1478_ = v_a_1494_;
goto v___jp_1476_;
}
}
}
else
{
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1493_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1493_);
lean_dec_ref(v___x_1493_);
return _res;
}
}
else
{
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1425_);
lean_dec_ref(v___f_1422_);
struct lean_results_1 _res = {v___y_1489_, v___y_1490_};
return _res;
}
}
else
{
uint8_t v_done_1508_; 
v_done_1508_ = lean_ctor_get_uint8(v___y_1489_, sizeof(void*)*2);
if (v_done_1508_ == 0)
{
lean_object* v_e_x27_1509_; lean_object* v_proof_1510_; uint8_t v_contextDependent_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1550_; 
v_e_x27_1509_ = lean_ctor_get(v___y_1489_, 0);
v_proof_1510_ = lean_ctor_get(v___y_1489_, 1);
v_contextDependent_1511_ = lean_ctor_get_uint8(v___y_1489_, sizeof(void*)*2 + 1);
v_isSharedCheck_1550_ = !lean_is_exclusive(v___y_1489_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1513_ = v___y_1489_;
v_isShared_1514_ = v_isSharedCheck_1550_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_proof_1510_);
lean_inc(v_e_x27_1509_);
lean_dec(v___y_1489_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1550_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1515_; 
lean_inc(v___y_1435_);
lean_inc_ref(v___y_1434_);
lean_inc(v___y_1433_);
lean_inc_ref(v___y_1432_);
lean_inc(v___y_1431_);
lean_inc_ref(v___y_1430_);
lean_inc(v___y_1429_);
lean_inc_ref(v___y_1428_);
lean_inc(v___y_1427_);
lean_inc_ref(v_e_x27_1509_);
v___x_1515_ = lean_apply_12(v___f_1425_, v___x_1457_, v_e_x27_1509_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, lean_box(0));
if (lean_ptr_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1549_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
v_isSharedCheck_1549_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1549_ == 0)
{
v___x_1518_ = v___x_1515_;
v_isShared_1519_ = v_isSharedCheck_1549_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_a_1516_);
lean_dec(v___x_1515_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1549_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
if (lean_obj_tag(v_a_1516_) == 0)
{
uint8_t v_done_1520_; uint8_t v_contextDependent_1521_; uint8_t v___y_1523_; 
v_done_1520_ = lean_ctor_get_uint8(v_a_1516_, 0);
v_contextDependent_1521_ = lean_ctor_get_uint8(v_a_1516_, 1);
lean_dec_ref_known(v_a_1516_, 0);
if (v_contextDependent_1511_ == 0)
{
v___y_1523_ = v_contextDependent_1521_;
goto v___jp_1522_;
}
else
{
v___y_1523_ = v_contextDependent_1511_;
goto v___jp_1522_;
}
v___jp_1522_:
{
lean_object* v___x_1525_; 
lean_inc_ref(v_proof_1510_);
lean_inc_ref(v_e_x27_1509_);
if (v_isShared_1514_ == 0)
{
v___x_1525_ = v___x_1513_;
goto v_reusejp_1524_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v_e_x27_1509_);
lean_ctor_set(v_reuseFailAlloc_1529_, 1, v_proof_1510_);
v___x_1525_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1524_;
}
v_reusejp_1524_:
{
lean_object* v___x_1527_; 
lean_ctor_set_uint8(v___x_1525_, sizeof(void*)*2, v_done_1520_);
lean_ctor_set_uint8(v___x_1525_, sizeof(void*)*2 + 1, v___y_1523_);
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 0, v___x_1525_);
v___x_1527_ = v___x_1518_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v___x_1525_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
v___y_1459_ = v___x_1527_;
v_e_x27_1460_ = v_e_x27_1509_;
v_proof_1461_ = v_proof_1510_;
v_done_1462_ = v_done_1520_;
v_contextDependent_1463_ = v___y_1523_;
goto v___jp_1458_;
}
}
}
}
else
{
lean_object* v_e_x27_1530_; lean_object* v_proof_1531_; uint8_t v_done_1532_; uint8_t v_contextDependent_1533_; lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1548_; 
lean_del_object(v___x_1513_);
v_e_x27_1530_ = lean_ctor_get(v_a_1516_, 0);
v_proof_1531_ = lean_ctor_get(v_a_1516_, 1);
v_done_1532_ = lean_ctor_get_uint8(v_a_1516_, sizeof(void*)*2);
v_contextDependent_1533_ = lean_ctor_get_uint8(v_a_1516_, sizeof(void*)*2 + 1);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_a_1516_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1535_ = v_a_1516_;
v_isShared_1536_ = v_isSharedCheck_1548_;
goto v_resetjp_1534_;
}
else
{
lean_inc(v_proof_1531_);
lean_inc(v_e_x27_1530_);
lean_dec(v_a_1516_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1548_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
lean_object* v___y_1537_; uint8_t v___y_1538_; 
lean_inc_ref(v_e_x27_1530_);
lean_inc_ref(v___y_1426_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1426_, v_e_x27_1509_, v_proof_1510_, v_e_x27_1530_, v_proof_1531_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
v___y_1537_ = _res.v0;
v___y_1538_ = _res.v1;
}
if (v___y_1538_ == 0)
{
uint8_t v___y_1540_; 
if (v_contextDependent_1511_ == 0)
{
v___y_1540_ = v_contextDependent_1533_;
goto v___jp_1539_;
}
else
{
v___y_1540_ = v_contextDependent_1511_;
goto v___jp_1539_;
}
v___jp_1539_:
{
lean_object* v___x_1542_; 
lean_inc(v___y_1537_);
lean_inc_ref(v_e_x27_1530_);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 1, v___y_1537_);
v___x_1542_ = v___x_1535_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v_e_x27_1530_);
lean_ctor_set(v_reuseFailAlloc_1546_, 1, v___y_1537_);
lean_ctor_set_uint8(v_reuseFailAlloc_1546_, sizeof(void*)*2, v_done_1532_);
v___x_1542_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
lean_object* v___x_1544_; 
lean_ctor_set_uint8(v___x_1542_, sizeof(void*)*2 + 1, v___y_1540_);
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 0, v___x_1542_);
v___x_1544_ = v___x_1518_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1542_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
v___y_1459_ = v___x_1544_;
v_e_x27_1460_ = v_e_x27_1530_;
v_proof_1461_ = v___y_1537_;
v_done_1462_ = v_done_1532_;
v_contextDependent_1463_ = v___y_1540_;
goto v___jp_1458_;
}
}
}
}
else
{
uint8_t v_tag_1547_; 
lean_del_object(v___x_1535_);
lean_dec_ref(v_e_x27_1530_);
lean_del_object(v___x_1518_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1422_);
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1537_, v_tag_1547_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_1513_);
lean_dec_ref(v_proof_1510_);
lean_dec_ref(v_e_x27_1509_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1515_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1515_);
lean_dec_ref(v___x_1515_);
return _res;
}
}
}
else
{
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1425_);
lean_dec_ref(v___f_1422_);
struct lean_results_1 _res = {v___y_1489_, v___y_1490_};
return _res;
}
}
}
else
{
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1425_);
lean_dec_ref(v___f_1422_);
struct lean_results_1 _res = {v___y_1489_, v___y_1490_};
return _res;
}
v___jp_1437_:
{
lean_object* v___x_1442_; uint8_t v_tag_1443_; 
v___x_1442_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1442_, 0, v___y_1440_);
lean_ctor_set(v___x_1442_, 1, v___y_1438_);
lean_ctor_set_uint8(v___x_1442_, sizeof(void*)*2, v___y_1439_);
lean_ctor_set_uint8(v___x_1442_, sizeof(void*)*2 + 1, v___y_1441_);
v_tag_1443_ = 0;
struct lean_results_1 _res = {v___x_1442_, v_tag_1443_};
return _res;
}
v___jp_1444_:
{
lean_object* v___x_1449_; uint8_t v_tag_1450_; 
v___x_1449_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1449_, 0, v___y_1446_);
lean_ctor_set(v___x_1449_, 1, v___y_1447_);
lean_ctor_set_uint8(v___x_1449_, sizeof(void*)*2, v___y_1445_);
lean_ctor_set_uint8(v___x_1449_, sizeof(void*)*2 + 1, v___y_1448_);
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
v___jp_1451_:
{
if (v___y_1454_ == 0)
{
lean_object* v___x_1455_; uint8_t v_tag_1456_; 
lean_dec_ref(v___y_1452_);
v___x_1455_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1453_);
v_tag_1456_ = 0;
struct lean_results_1 _res = {v___x_1455_, v_tag_1456_};
return _res;
}
else
{
lean_dec_ref(v___y_1453_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1452_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1452_);
lean_dec_ref(v___y_1452_);
return _res;
}
}
v___jp_1458_:
{
if (v_done_1462_ == 0)
{
lean_object* v___x_1464_; 
lean_dec_ref(v___y_1459_);
lean_inc(v___y_1435_);
lean_inc_ref(v___y_1434_);
lean_inc(v___y_1433_);
lean_inc_ref(v___y_1432_);
lean_inc(v___y_1431_);
lean_inc_ref(v___y_1430_);
lean_inc_ref(v_e_x27_1460_);
v___x_1464_ = lean_apply_12(v___f_1422_, v___x_1457_, v_e_x27_1460_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, lean_box(0));
if (lean_ptr_tag(v___x_1464_) == 0)
{
lean_object* v_a_1465_; 
v_a_1465_ = lean_ctor_get(v___x_1464_, 0);
lean_inc(v_a_1465_);
lean_dec_ref_known(v___x_1464_, 1);
if (lean_obj_tag(v_a_1465_) == 0)
{
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec_ref(v___y_1426_);
if (v_contextDependent_1463_ == 0)
{
uint8_t v_done_1466_; uint8_t v_contextDependent_1467_; 
v_done_1466_ = lean_ctor_get_uint8(v_a_1465_, 0);
v_contextDependent_1467_ = lean_ctor_get_uint8(v_a_1465_, 1);
lean_dec_ref_known(v_a_1465_, 0);
v___y_1438_ = v_proof_1461_;
v___y_1439_ = v_done_1466_;
v___y_1440_ = v_e_x27_1460_;
v___y_1441_ = v_contextDependent_1467_;
goto v___jp_1437_;
}
else
{
uint8_t v_done_1468_; 
v_done_1468_ = lean_ctor_get_uint8(v_a_1465_, 0);
lean_dec_ref_known(v_a_1465_, 0);
v___y_1438_ = v_proof_1461_;
v___y_1439_ = v_done_1468_;
v___y_1440_ = v_e_x27_1460_;
v___y_1441_ = v_contextDependent_1463_;
goto v___jp_1437_;
}
}
else
{
lean_object* v_e_x27_1469_; lean_object* v_proof_1470_; uint8_t v_done_1471_; uint8_t v_contextDependent_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; 
v_e_x27_1469_ = lean_ctor_get(v_a_1465_, 0);
lean_inc_ref_n(v_e_x27_1469_, 2);
v_proof_1470_ = lean_ctor_get(v_a_1465_, 1);
lean_inc_ref(v_proof_1470_);
v_done_1471_ = lean_ctor_get_uint8(v_a_1465_, sizeof(void*)*2);
v_contextDependent_1472_ = lean_ctor_get_uint8(v_a_1465_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1465_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1426_, v_e_x27_1460_, v_proof_1461_, v_e_x27_1469_, v_proof_1470_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
if (v___y_1474_ == 0)
{
if (v_contextDependent_1463_ == 0)
{
v___y_1445_ = v_done_1471_;
v___y_1446_ = v_e_x27_1469_;
v___y_1447_ = v___y_1473_;
v___y_1448_ = v_contextDependent_1472_;
goto v___jp_1444_;
}
else
{
v___y_1445_ = v_done_1471_;
v___y_1446_ = v_e_x27_1469_;
v___y_1447_ = v___y_1473_;
v___y_1448_ = v_contextDependent_1463_;
goto v___jp_1444_;
}
}
else
{
uint8_t v_tag_1475_; 
lean_dec_ref(v_e_x27_1469_);
v_tag_1475_ = 1;
struct lean_results_1 _res = {v___y_1473_, v_tag_1475_};
return _res;
}
}
}
else
{
lean_dec_ref(v_proof_1461_);
lean_dec_ref(v_e_x27_1460_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec_ref(v___y_1426_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1464_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1464_);
lean_dec_ref(v___x_1464_);
return _res;
}
}
else
{
lean_dec_ref(v_proof_1461_);
lean_dec_ref(v_e_x27_1460_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1459_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1459_);
lean_dec_ref(v___y_1459_);
return _res;
}
}
v___jp_1476_:
{
if (lean_ptr_tag(v_a_1478_) == 0)
{
uint8_t v_done_1479_; 
v_done_1479_ = lean_ctor_get_uint8(v_a_1478_, 0);
if (v_done_1479_ == 0)
{
uint8_t v_contextDependent_1480_; lean_object* v___x_1481_; 
lean_dec_ref(v___y_1477_);
v_contextDependent_1480_ = lean_ctor_get_uint8(v_a_1478_, 1);
lean_dec_ref_known(v_a_1478_, 0);
v___x_1481_ = lean_apply_12(v___f_1422_, v___x_1457_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, lean_box(0));
if (lean_ptr_tag(v___x_1481_) == 0)
{
if (v_contextDependent_1480_ == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1481_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1481_);
lean_dec_ref(v___x_1481_);
return _res;
}
else
{
lean_object* v_a_1482_; 
v_a_1482_ = lean_ctor_get(v___x_1481_, 0);
lean_inc(v_a_1482_);
if (lean_obj_tag(v_a_1482_) == 0)
{
uint8_t v_contextDependent_1483_; 
v_contextDependent_1483_ = lean_ctor_get_uint8(v_a_1482_, 1);
v___y_1452_ = v___x_1481_;
v___y_1453_ = v_a_1482_;
v___y_1454_ = v_contextDependent_1483_;
goto v___jp_1451_;
}
else
{
uint8_t v_contextDependent_1484_; 
v_contextDependent_1484_ = lean_ctor_get_uint8(v_a_1482_, sizeof(void*)*2 + 1);
v___y_1452_ = v___x_1481_;
v___y_1453_ = v_a_1482_;
v___y_1454_ = v_contextDependent_1484_;
goto v___jp_1451_;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1481_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1481_);
lean_dec_ref(v___x_1481_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1478_, 0);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___f_1422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1477_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1477_);
lean_dec_ref(v___y_1477_);
return _res;
}
}
else
{
lean_object* v_e_x27_1485_; lean_object* v_proof_1486_; uint8_t v_done_1487_; uint8_t v_contextDependent_1488_; 
v_e_x27_1485_ = lean_ctor_get(v_a_1478_, 0);
lean_inc_ref(v_e_x27_1485_);
v_proof_1486_ = lean_ctor_get(v_a_1478_, 1);
lean_inc_ref(v_proof_1486_);
v_done_1487_ = lean_ctor_get_uint8(v_a_1478_, sizeof(void*)*2);
v_contextDependent_1488_ = lean_ctor_get_uint8(v_a_1478_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1478_, 2);
v___y_1459_ = v___y_1477_;
v_e_x27_1460_ = v_e_x27_1485_;
v_proof_1461_ = v_proof_1486_;
v_done_1462_ = v_done_1487_;
v_contextDependent_1463_ = v_contextDependent_1488_;
goto v___jp_1458_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__19___boxed(lean_object* v___f_1551_, lean_object* v_post_1552_, lean_object* v___x_1553_, lean_object* v___f_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__19(v___f_1551_, v_post_1552_, v___x_1553_, v___f_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec_ref(v_post_1552_);
return v_res_1566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__20(lean_object* v_maxChar_1567_, lean_object* v___x_1568_, uint8_t v___x_1569_, uint8_t v_distrib_1570_, lean_object* v_x_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
lean_object* v___x_1583_; lean_object* v___y_1584_; uint8_t v___y_1585_; 
v___x_1583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1583_, 0, v_maxChar_1567_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpArith(v___x_1568_, v___x_1569_, v_distrib_1570_, v___x_1583_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
v___y_1584_ = _res.v0;
v___y_1585_ = _res.v1;
}
lean_dec_ref_known(v___x_1583_, 1);
struct lean_results_1 _res = {v___y_1584_, v___y_1585_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__20___boxed(lean_object* v_maxChar_1586_, lean_object* v___x_1587_, lean_object* v___x_1588_, lean_object* v_distrib_1589_, lean_object* v_x_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
uint8_t v___x_10952__boxed_1602_; uint8_t v_distrib_boxed_1603_; lean_object* v_res_1604_; 
v___x_10952__boxed_1602_ = lean_unbox(v___x_1588_);
v_distrib_boxed_1603_ = lean_unbox(v_distrib_1589_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__20(v_maxChar_1586_, v___x_1587_, v___x_10952__boxed_1602_, v_distrib_boxed_1603_, v_x_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_);
v_res_1604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1604_, 0, _res.v0);
}
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec(v___y_1598_);
lean_dec_ref(v___y_1597_);
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
return v_res_1604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__21(lean_object* v_pre_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
lean_object* v___x_1617_; 
lean_inc(v___y_1615_);
lean_inc_ref(v___y_1614_);
lean_inc(v___y_1613_);
lean_inc_ref(v___y_1612_);
lean_inc(v___y_1611_);
lean_inc_ref(v___y_1610_);
lean_inc(v___y_1609_);
lean_inc_ref(v___y_1608_);
lean_inc(v___y_1607_);
lean_inc_ref(v___y_1606_);
v___x_1617_ = lean_apply_11(v_pre_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, lean_box(0));
if (lean_ptr_tag(v___x_1617_) == 0)
{
lean_object* v_a_1618_; 
v_a_1618_ = lean_ctor_get(v___x_1617_, 0);
lean_inc(v_a_1618_);
if (lean_obj_tag(v_a_1618_) == 0)
{
uint8_t v_done_1619_; 
v_done_1619_ = lean_ctor_get_uint8(v_a_1618_, 0);
if (v_done_1619_ == 0)
{
uint8_t v_contextDependent_1620_; lean_object* v___y_1621_; uint8_t v___y_1622_; 
lean_dec_ref_known(v___x_1617_, 1);
v_contextDependent_1620_ = lean_ctor_get_uint8(v_a_1618_, 1);
lean_dec_ref_known(v_a_1618_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_pushNot(v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
v___y_1621_ = _res.v0;
v___y_1622_ = _res.v1;
}
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
if (v___y_1622_ == 0)
{
uint8_t v___y_1624_; 
if (v_contextDependent_1620_ == 0)
{
struct lean_results_1 _res = {v___y_1621_, v___y_1622_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1621_) == 0)
{
uint8_t v_contextDependent_1627_; 
v_contextDependent_1627_ = lean_ctor_get_uint8(v___y_1621_, 1);
v___y_1624_ = v_contextDependent_1627_;
goto v___jp_1623_;
}
else
{
uint8_t v_contextDependent_1628_; 
v_contextDependent_1628_ = lean_ctor_get_uint8(v___y_1621_, sizeof(void*)*2 + 1);
v___y_1624_ = v_contextDependent_1628_;
goto v___jp_1623_;
}
}
v___jp_1623_:
{
if (v___y_1624_ == 0)
{
lean_object* v___x_1625_; uint8_t v_tag_1626_; 
v___x_1625_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1621_);
v_tag_1626_ = 0;
struct lean_results_1 _res = {v___x_1625_, v_tag_1626_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1621_, v___y_1622_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1621_, v___y_1622_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1618_, 0);
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1617_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1617_);
lean_dec_ref(v___x_1617_);
return _res;
}
}
else
{
uint8_t v_done_1629_; 
v_done_1629_ = lean_ctor_get_uint8(v_a_1618_, sizeof(void*)*2);
if (v_done_1629_ == 0)
{
lean_object* v_e_x27_1630_; lean_object* v_proof_1631_; uint8_t v_contextDependent_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1663_; 
lean_dec_ref_known(v___x_1617_, 1);
v_e_x27_1630_ = lean_ctor_get(v_a_1618_, 0);
v_proof_1631_ = lean_ctor_get(v_a_1618_, 1);
v_contextDependent_1632_ = lean_ctor_get_uint8(v_a_1618_, sizeof(void*)*2 + 1);
v_isSharedCheck_1663_ = !lean_is_exclusive(v_a_1618_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1634_ = v_a_1618_;
v_isShared_1635_ = v_isSharedCheck_1663_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_proof_1631_);
lean_inc(v_e_x27_1630_);
lean_dec(v_a_1618_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1663_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___y_1636_; uint8_t v___y_1637_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_pushNot(v_e_x27_1630_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
v___y_1636_ = _res.v0;
v___y_1637_ = _res.v1;
}
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
if (v___y_1637_ == 0)
{
if (lean_obj_tag(v___y_1636_) == 0)
{
uint8_t v_done_1638_; uint8_t v_contextDependent_1639_; uint8_t v___y_1641_; 
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec_ref(v___y_1606_);
v_done_1638_ = lean_ctor_get_uint8(v___y_1636_, 0);
v_contextDependent_1639_ = lean_ctor_get_uint8(v___y_1636_, 1);
lean_dec_ref_known(v___y_1636_, 0);
if (v_contextDependent_1632_ == 0)
{
v___y_1641_ = v_contextDependent_1639_;
goto v___jp_1640_;
}
else
{
v___y_1641_ = v_contextDependent_1632_;
goto v___jp_1640_;
}
v___jp_1640_:
{
lean_object* v___x_1643_; 
if (v_isShared_1635_ == 0)
{
v___x_1643_ = v___x_1634_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v_e_x27_1630_);
lean_ctor_set(v_reuseFailAlloc_1645_, 1, v_proof_1631_);
v___x_1643_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
uint8_t v_tag_1644_; 
lean_ctor_set_uint8(v___x_1643_, sizeof(void*)*2, v_done_1638_);
lean_ctor_set_uint8(v___x_1643_, sizeof(void*)*2 + 1, v___y_1641_);
v_tag_1644_ = 0;
struct lean_results_1 _res = {v___x_1643_, v_tag_1644_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1646_; lean_object* v_proof_1647_; uint8_t v_done_1648_; uint8_t v_contextDependent_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1662_; 
lean_del_object(v___x_1634_);
v_e_x27_1646_ = lean_ctor_get(v___y_1636_, 0);
v_proof_1647_ = lean_ctor_get(v___y_1636_, 1);
v_done_1648_ = lean_ctor_get_uint8(v___y_1636_, sizeof(void*)*2);
v_contextDependent_1649_ = lean_ctor_get_uint8(v___y_1636_, sizeof(void*)*2 + 1);
v_isSharedCheck_1662_ = !lean_is_exclusive(v___y_1636_);
if (v_isSharedCheck_1662_ == 0)
{
v___x_1651_ = v___y_1636_;
v_isShared_1652_ = v_isSharedCheck_1662_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_proof_1647_);
lean_inc(v_e_x27_1646_);
lean_dec(v___y_1636_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1662_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___y_1653_; uint8_t v___y_1654_; 
lean_inc_ref(v_e_x27_1646_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1606_, v_e_x27_1630_, v_proof_1631_, v_e_x27_1646_, v_proof_1647_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
if (v___y_1654_ == 0)
{
uint8_t v___y_1656_; 
if (v_contextDependent_1632_ == 0)
{
v___y_1656_ = v_contextDependent_1649_;
goto v___jp_1655_;
}
else
{
v___y_1656_ = v_contextDependent_1632_;
goto v___jp_1655_;
}
v___jp_1655_:
{
lean_object* v___x_1658_; 
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 1, v___y_1653_);
v___x_1658_ = v___x_1651_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_e_x27_1646_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v___y_1653_);
lean_ctor_set_uint8(v_reuseFailAlloc_1660_, sizeof(void*)*2, v_done_1648_);
v___x_1658_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
uint8_t v_tag_1659_; 
lean_ctor_set_uint8(v___x_1658_, sizeof(void*)*2 + 1, v___y_1656_);
v_tag_1659_ = 0;
struct lean_results_1 _res = {v___x_1658_, v_tag_1659_};
return _res;
}
}
}
else
{
uint8_t v_tag_1661_; 
lean_del_object(v___x_1651_);
lean_dec_ref(v_e_x27_1646_);
v_tag_1661_ = 1;
struct lean_results_1 _res = {v___y_1653_, v_tag_1661_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1634_);
lean_dec_ref(v_proof_1631_);
lean_dec_ref(v_e_x27_1630_);
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec_ref(v___y_1606_);
struct lean_results_1 _res = {v___y_1636_, v___y_1637_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_1618_, 2);
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1617_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1617_);
lean_dec_ref(v___x_1617_);
return _res;
}
}
}
else
{
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1617_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1617_);
lean_dec_ref(v___x_1617_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__21___boxed(lean_object* v_pre_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_){
_start:
{
lean_object* v_res_1676_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__21(v_pre_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
v_res_1676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1676_, 0, _res.v0);
}
return v_res_1676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__22(lean_object* v___f_1677_, lean_object* v_pre_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v___y_1691_; uint8_t v___y_1692_; lean_object* v___y_1693_; uint8_t v___y_1694_; lean_object* v___y_1698_; lean_object* v___y_1699_; uint8_t v___y_1700_; uint8_t v___y_1701_; lean_object* v___y_1705_; lean_object* v___y_1706_; uint8_t v___y_1707_; lean_object* v___x_1710_; lean_object* v___y_1712_; lean_object* v_e_x27_1713_; lean_object* v_proof_1714_; uint8_t v_done_1715_; uint8_t v_contextDependent_1716_; lean_object* v___y_1730_; lean_object* v_a_1731_; lean_object* v___x_1742_; 
v___x_1710_ = lean_box(0);
lean_inc(v___y_1688_);
lean_inc_ref(v___y_1687_);
lean_inc(v___y_1686_);
lean_inc_ref(v___y_1685_);
lean_inc(v___y_1684_);
lean_inc_ref(v___y_1683_);
lean_inc(v___y_1682_);
lean_inc_ref(v___y_1681_);
lean_inc(v___y_1680_);
lean_inc_ref(v___y_1679_);
v___x_1742_ = lean_apply_11(v_pre_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, lean_box(0));
if (lean_ptr_tag(v___x_1742_) == 0)
{
lean_object* v_a_1743_; 
v_a_1743_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_a_1743_);
if (lean_obj_tag(v_a_1743_) == 0)
{
uint8_t v_done_1744_; 
v_done_1744_ = lean_ctor_get_uint8(v_a_1743_, 0);
if (v_done_1744_ == 0)
{
uint8_t v_contextDependent_1745_; lean_object* v___x_1746_; 
lean_dec_ref_known(v___x_1742_, 1);
v_contextDependent_1745_ = lean_ctor_get_uint8(v_a_1743_, 1);
lean_dec_ref_known(v_a_1743_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_pushNot(v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_);
v___x_1746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1746_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_1746_) == 0)
{
lean_object* v_a_1747_; uint8_t v___y_1749_; 
v_a_1747_ = lean_ctor_get(v___x_1746_, 0);
lean_inc(v_a_1747_);
if (v_contextDependent_1745_ == 0)
{
v___y_1730_ = v___x_1746_;
v_a_1731_ = v_a_1747_;
goto v___jp_1729_;
}
else
{
if (lean_obj_tag(v_a_1747_) == 0)
{
uint8_t v_contextDependent_1759_; 
v_contextDependent_1759_ = lean_ctor_get_uint8(v_a_1747_, 1);
v___y_1749_ = v_contextDependent_1759_;
goto v___jp_1748_;
}
else
{
uint8_t v_contextDependent_1760_; 
v_contextDependent_1760_ = lean_ctor_get_uint8(v_a_1747_, sizeof(void*)*2 + 1);
v___y_1749_ = v_contextDependent_1760_;
goto v___jp_1748_;
}
}
v___jp_1748_:
{
if (v___y_1749_ == 0)
{
lean_object* v___x_1751_; uint8_t v_isShared_1752_; uint8_t v_isSharedCheck_1757_; 
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1746_);
if (v_isSharedCheck_1757_ == 0)
{
lean_object* v_unused_1758_; 
v_unused_1758_ = lean_ctor_get(v___x_1746_, 0);
lean_dec(v_unused_1758_);
v___x_1751_ = v___x_1746_;
v_isShared_1752_ = v_isSharedCheck_1757_;
goto v_resetjp_1750_;
}
else
{
lean_dec(v___x_1746_);
v___x_1751_ = lean_box(0);
v_isShared_1752_ = v_isSharedCheck_1757_;
goto v_resetjp_1750_;
}
v_resetjp_1750_:
{
lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1753_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1747_);
lean_inc_ref(v___x_1753_);
if (v_isShared_1752_ == 0)
{
lean_ctor_set(v___x_1751_, 0, v___x_1753_);
v___x_1755_ = v___x_1751_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1753_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
v___y_1730_ = v___x_1755_;
v_a_1731_ = v___x_1753_;
goto v___jp_1729_;
}
}
}
else
{
v___y_1730_ = v___x_1746_;
v_a_1731_ = v_a_1747_;
goto v___jp_1729_;
}
}
}
else
{
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1746_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1746_);
lean_dec_ref(v___x_1746_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1743_, 0);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1742_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1742_);
lean_dec_ref(v___x_1742_);
return _res;
}
}
else
{
uint8_t v_done_1761_; 
v_done_1761_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*2);
if (v_done_1761_ == 0)
{
lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1803_; 
v_isSharedCheck_1803_ = !lean_is_exclusive(v___x_1742_);
if (v_isSharedCheck_1803_ == 0)
{
lean_object* v_unused_1804_; 
v_unused_1804_ = lean_ctor_get(v___x_1742_, 0);
lean_dec(v_unused_1804_);
v___x_1763_ = v___x_1742_;
v_isShared_1764_ = v_isSharedCheck_1803_;
goto v_resetjp_1762_;
}
else
{
lean_dec(v___x_1742_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1803_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v_e_x27_1765_; lean_object* v_proof_1766_; uint8_t v_contextDependent_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1802_; 
v_e_x27_1765_ = lean_ctor_get(v_a_1743_, 0);
v_proof_1766_ = lean_ctor_get(v_a_1743_, 1);
v_contextDependent_1767_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*2 + 1);
v_isSharedCheck_1802_ = !lean_is_exclusive(v_a_1743_);
if (v_isSharedCheck_1802_ == 0)
{
v___x_1769_ = v_a_1743_;
v_isShared_1770_ = v_isSharedCheck_1802_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_proof_1766_);
lean_inc(v_e_x27_1765_);
lean_dec(v_a_1743_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1802_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___y_1771_; uint8_t v___y_1772_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_NormSym_pushNot(v_e_x27_1765_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_);
v___y_1771_ = _res.v0;
v___y_1772_ = _res.v1;
}
if (v___y_1772_ == 0)
{
if (lean_obj_tag(v___y_1771_) == 0)
{
uint8_t v_done_1773_; uint8_t v_contextDependent_1774_; uint8_t v___y_1776_; 
v_done_1773_ = lean_ctor_get_uint8(v___y_1771_, 0);
v_contextDependent_1774_ = lean_ctor_get_uint8(v___y_1771_, 1);
lean_dec_ref_known(v___y_1771_, 0);
if (v_contextDependent_1767_ == 0)
{
v___y_1776_ = v_contextDependent_1774_;
goto v___jp_1775_;
}
else
{
v___y_1776_ = v_contextDependent_1767_;
goto v___jp_1775_;
}
v___jp_1775_:
{
lean_object* v___x_1778_; 
lean_inc_ref(v_proof_1766_);
lean_inc_ref(v_e_x27_1765_);
if (v_isShared_1770_ == 0)
{
v___x_1778_ = v___x_1769_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v_e_x27_1765_);
lean_ctor_set(v_reuseFailAlloc_1782_, 1, v_proof_1766_);
v___x_1778_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1780_; 
lean_ctor_set_uint8(v___x_1778_, sizeof(void*)*2, v_done_1773_);
lean_ctor_set_uint8(v___x_1778_, sizeof(void*)*2 + 1, v___y_1776_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 0, v___x_1778_);
v___x_1780_ = v___x_1763_;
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
v___y_1712_ = v___x_1780_;
v_e_x27_1713_ = v_e_x27_1765_;
v_proof_1714_ = v_proof_1766_;
v_done_1715_ = v_done_1773_;
v_contextDependent_1716_ = v___y_1776_;
goto v___jp_1711_;
}
}
}
}
else
{
lean_object* v_e_x27_1783_; lean_object* v_proof_1784_; uint8_t v_done_1785_; uint8_t v_contextDependent_1786_; lean_object* v___x_1788_; uint8_t v_isShared_1789_; uint8_t v_isSharedCheck_1801_; 
lean_del_object(v___x_1769_);
v_e_x27_1783_ = lean_ctor_get(v___y_1771_, 0);
v_proof_1784_ = lean_ctor_get(v___y_1771_, 1);
v_done_1785_ = lean_ctor_get_uint8(v___y_1771_, sizeof(void*)*2);
v_contextDependent_1786_ = lean_ctor_get_uint8(v___y_1771_, sizeof(void*)*2 + 1);
v_isSharedCheck_1801_ = !lean_is_exclusive(v___y_1771_);
if (v_isSharedCheck_1801_ == 0)
{
v___x_1788_ = v___y_1771_;
v_isShared_1789_ = v_isSharedCheck_1801_;
goto v_resetjp_1787_;
}
else
{
lean_inc(v_proof_1784_);
lean_inc(v_e_x27_1783_);
lean_dec(v___y_1771_);
v___x_1788_ = lean_box(0);
v_isShared_1789_ = v_isSharedCheck_1801_;
goto v_resetjp_1787_;
}
v_resetjp_1787_:
{
lean_object* v___y_1790_; uint8_t v___y_1791_; 
lean_inc_ref(v_e_x27_1783_);
lean_inc_ref(v___y_1679_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1679_, v_e_x27_1765_, v_proof_1766_, v_e_x27_1783_, v_proof_1784_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
uint8_t v___y_1793_; 
if (v_contextDependent_1767_ == 0)
{
v___y_1793_ = v_contextDependent_1786_;
goto v___jp_1792_;
}
else
{
v___y_1793_ = v_contextDependent_1767_;
goto v___jp_1792_;
}
v___jp_1792_:
{
lean_object* v___x_1795_; 
lean_inc(v___y_1790_);
lean_inc_ref(v_e_x27_1783_);
if (v_isShared_1789_ == 0)
{
lean_ctor_set(v___x_1788_, 1, v___y_1790_);
v___x_1795_ = v___x_1788_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v_e_x27_1783_);
lean_ctor_set(v_reuseFailAlloc_1799_, 1, v___y_1790_);
lean_ctor_set_uint8(v_reuseFailAlloc_1799_, sizeof(void*)*2, v_done_1785_);
v___x_1795_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
lean_object* v___x_1797_; 
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*2 + 1, v___y_1793_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 0, v___x_1795_);
v___x_1797_ = v___x_1763_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v___x_1795_);
v___x_1797_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
v___y_1712_ = v___x_1797_;
v_e_x27_1713_ = v_e_x27_1783_;
v_proof_1714_ = v___y_1790_;
v_done_1715_ = v_done_1785_;
v_contextDependent_1716_ = v___y_1793_;
goto v___jp_1711_;
}
}
}
}
else
{
uint8_t v_tag_1800_; 
lean_del_object(v___x_1788_);
lean_dec_ref(v_e_x27_1783_);
lean_del_object(v___x_1763_);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___y_1790_, v_tag_1800_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1769_);
lean_dec_ref(v_proof_1766_);
lean_dec_ref(v_e_x27_1765_);
lean_del_object(v___x_1763_);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
struct lean_results_1 _res = {v___y_1771_, v___y_1772_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_a_1743_, 2);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1742_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1742_);
lean_dec_ref(v___x_1742_);
return _res;
}
}
}
else
{
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1742_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1742_);
lean_dec_ref(v___x_1742_);
return _res;
}
v___jp_1690_:
{
lean_object* v___x_1695_; uint8_t v_tag_1696_; 
v___x_1695_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1695_, 0, v___y_1693_);
lean_ctor_set(v___x_1695_, 1, v___y_1691_);
lean_ctor_set_uint8(v___x_1695_, sizeof(void*)*2, v___y_1692_);
lean_ctor_set_uint8(v___x_1695_, sizeof(void*)*2 + 1, v___y_1694_);
v_tag_1696_ = 0;
struct lean_results_1 _res = {v___x_1695_, v_tag_1696_};
return _res;
}
v___jp_1697_:
{
lean_object* v___x_1702_; uint8_t v_tag_1703_; 
v___x_1702_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1702_, 0, v___y_1699_);
lean_ctor_set(v___x_1702_, 1, v___y_1698_);
lean_ctor_set_uint8(v___x_1702_, sizeof(void*)*2, v___y_1700_);
lean_ctor_set_uint8(v___x_1702_, sizeof(void*)*2 + 1, v___y_1701_);
v_tag_1703_ = 0;
struct lean_results_1 _res = {v___x_1702_, v_tag_1703_};
return _res;
}
v___jp_1704_:
{
if (v___y_1707_ == 0)
{
lean_object* v___x_1708_; uint8_t v_tag_1709_; 
lean_dec_ref(v___y_1706_);
v___x_1708_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1705_);
v_tag_1709_ = 0;
struct lean_results_1 _res = {v___x_1708_, v_tag_1709_};
return _res;
}
else
{
lean_dec_ref(v___y_1705_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1706_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1706_);
lean_dec_ref(v___y_1706_);
return _res;
}
}
v___jp_1711_:
{
if (v_done_1715_ == 0)
{
lean_object* v___x_1717_; 
lean_dec_ref(v___y_1712_);
lean_inc(v___y_1688_);
lean_inc_ref(v___y_1687_);
lean_inc(v___y_1686_);
lean_inc_ref(v___y_1685_);
lean_inc(v___y_1684_);
lean_inc_ref(v___y_1683_);
lean_inc_ref(v_e_x27_1713_);
v___x_1717_ = lean_apply_12(v___f_1677_, v___x_1710_, v_e_x27_1713_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, lean_box(0));
if (lean_ptr_tag(v___x_1717_) == 0)
{
lean_object* v_a_1718_; 
v_a_1718_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_a_1718_);
lean_dec_ref_known(v___x_1717_, 1);
if (lean_obj_tag(v_a_1718_) == 0)
{
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec_ref(v___y_1679_);
if (v_contextDependent_1716_ == 0)
{
uint8_t v_done_1719_; uint8_t v_contextDependent_1720_; 
v_done_1719_ = lean_ctor_get_uint8(v_a_1718_, 0);
v_contextDependent_1720_ = lean_ctor_get_uint8(v_a_1718_, 1);
lean_dec_ref_known(v_a_1718_, 0);
v___y_1691_ = v_proof_1714_;
v___y_1692_ = v_done_1719_;
v___y_1693_ = v_e_x27_1713_;
v___y_1694_ = v_contextDependent_1720_;
goto v___jp_1690_;
}
else
{
uint8_t v_done_1721_; 
v_done_1721_ = lean_ctor_get_uint8(v_a_1718_, 0);
lean_dec_ref_known(v_a_1718_, 0);
v___y_1691_ = v_proof_1714_;
v___y_1692_ = v_done_1721_;
v___y_1693_ = v_e_x27_1713_;
v___y_1694_ = v_contextDependent_1716_;
goto v___jp_1690_;
}
}
else
{
lean_object* v_e_x27_1722_; lean_object* v_proof_1723_; uint8_t v_done_1724_; uint8_t v_contextDependent_1725_; lean_object* v___y_1726_; uint8_t v___y_1727_; 
v_e_x27_1722_ = lean_ctor_get(v_a_1718_, 0);
lean_inc_ref_n(v_e_x27_1722_, 2);
v_proof_1723_ = lean_ctor_get(v_a_1718_, 1);
lean_inc_ref(v_proof_1723_);
v_done_1724_ = lean_ctor_get_uint8(v_a_1718_, sizeof(void*)*2);
v_contextDependent_1725_ = lean_ctor_get_uint8(v_a_1718_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1718_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1679_, v_e_x27_1713_, v_proof_1714_, v_e_x27_1722_, v_proof_1723_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_);
v___y_1726_ = _res.v0;
v___y_1727_ = _res.v1;
}
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
if (v___y_1727_ == 0)
{
if (v_contextDependent_1716_ == 0)
{
v___y_1698_ = v___y_1726_;
v___y_1699_ = v_e_x27_1722_;
v___y_1700_ = v_done_1724_;
v___y_1701_ = v_contextDependent_1725_;
goto v___jp_1697_;
}
else
{
v___y_1698_ = v___y_1726_;
v___y_1699_ = v_e_x27_1722_;
v___y_1700_ = v_done_1724_;
v___y_1701_ = v_contextDependent_1716_;
goto v___jp_1697_;
}
}
else
{
uint8_t v_tag_1728_; 
lean_dec_ref(v_e_x27_1722_);
v_tag_1728_ = 1;
struct lean_results_1 _res = {v___y_1726_, v_tag_1728_};
return _res;
}
}
}
else
{
lean_dec_ref(v_proof_1714_);
lean_dec_ref(v_e_x27_1713_);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec_ref(v___y_1679_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1717_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1717_);
lean_dec_ref(v___x_1717_);
return _res;
}
}
else
{
lean_dec_ref(v_proof_1714_);
lean_dec_ref(v_e_x27_1713_);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1712_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1712_);
lean_dec_ref(v___y_1712_);
return _res;
}
}
v___jp_1729_:
{
if (lean_ptr_tag(v_a_1731_) == 0)
{
uint8_t v_done_1732_; 
v_done_1732_ = lean_ctor_get_uint8(v_a_1731_, 0);
if (v_done_1732_ == 0)
{
uint8_t v_contextDependent_1733_; lean_object* v___x_1734_; 
lean_dec_ref(v___y_1730_);
v_contextDependent_1733_ = lean_ctor_get_uint8(v_a_1731_, 1);
lean_dec_ref_known(v_a_1731_, 0);
v___x_1734_ = lean_apply_12(v___f_1677_, v___x_1710_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, lean_box(0));
if (lean_ptr_tag(v___x_1734_) == 0)
{
if (v_contextDependent_1733_ == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1734_);
lean_dec_ref(v___x_1734_);
return _res;
}
else
{
lean_object* v_a_1735_; 
v_a_1735_ = lean_ctor_get(v___x_1734_, 0);
lean_inc(v_a_1735_);
if (lean_obj_tag(v_a_1735_) == 0)
{
uint8_t v_contextDependent_1736_; 
v_contextDependent_1736_ = lean_ctor_get_uint8(v_a_1735_, 1);
v___y_1705_ = v_a_1735_;
v___y_1706_ = v___x_1734_;
v___y_1707_ = v_contextDependent_1736_;
goto v___jp_1704_;
}
else
{
uint8_t v_contextDependent_1737_; 
v_contextDependent_1737_ = lean_ctor_get_uint8(v_a_1735_, sizeof(void*)*2 + 1);
v___y_1705_ = v_a_1735_;
v___y_1706_ = v___x_1734_;
v___y_1707_ = v_contextDependent_1737_;
goto v___jp_1704_;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1734_);
lean_dec_ref(v___x_1734_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1731_, 0);
lean_dec(v___y_1688_);
lean_dec_ref(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec_ref(v___f_1677_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1730_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1730_);
lean_dec_ref(v___y_1730_);
return _res;
}
}
else
{
lean_object* v_e_x27_1738_; lean_object* v_proof_1739_; uint8_t v_done_1740_; uint8_t v_contextDependent_1741_; 
v_e_x27_1738_ = lean_ctor_get(v_a_1731_, 0);
lean_inc_ref(v_e_x27_1738_);
v_proof_1739_ = lean_ctor_get(v_a_1731_, 1);
lean_inc_ref(v_proof_1739_);
v_done_1740_ = lean_ctor_get_uint8(v_a_1731_, sizeof(void*)*2);
v_contextDependent_1741_ = lean_ctor_get_uint8(v_a_1731_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1731_, 2);
v___y_1712_ = v___y_1730_;
v_e_x27_1713_ = v_e_x27_1738_;
v_proof_1714_ = v_proof_1739_;
v_done_1715_ = v_done_1740_;
v_contextDependent_1716_ = v_contextDependent_1741_;
goto v___jp_1711_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__22___boxed(lean_object* v___f_1805_, lean_object* v_pre_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_){
_start:
{
lean_object* v_res_1818_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__22(v___f_1805_, v_pre_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_);
v_res_1818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1818_, 0, _res.v0);
}
return v_res_1818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__23(lean_object* v_pre_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_){
_start:
{
lean_object* v___x_1831_; 
lean_inc(v___y_1829_);
lean_inc_ref(v___y_1828_);
lean_inc(v___y_1827_);
lean_inc_ref(v___y_1826_);
lean_inc(v___y_1825_);
lean_inc_ref(v___y_1824_);
lean_inc_ref(v___y_1820_);
v___x_1831_ = lean_apply_11(v_pre_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_, lean_box(0));
if (lean_ptr_tag(v___x_1831_) == 0)
{
lean_object* v_a_1832_; 
v_a_1832_ = lean_ctor_get(v___x_1831_, 0);
lean_inc(v_a_1832_);
if (lean_obj_tag(v_a_1832_) == 0)
{
uint8_t v_done_1833_; 
v_done_1833_ = lean_ctor_get_uint8(v_a_1832_, 0);
if (v_done_1833_ == 0)
{
uint8_t v_contextDependent_1834_; lean_object* v___y_1835_; uint8_t v___y_1836_; 
lean_dec_ref_known(v___x_1831_, 1);
v_contextDependent_1834_ = lean_ctor_get_uint8(v_a_1832_, 1);
lean_dec_ref_known(v_a_1832_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg(v___y_1820_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
v___y_1835_ = _res.v0;
v___y_1836_ = _res.v1;
}
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec_ref(v___y_1820_);
if (v___y_1836_ == 0)
{
uint8_t v___y_1838_; 
if (v_contextDependent_1834_ == 0)
{
struct lean_results_1 _res = {v___y_1835_, v___y_1836_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1835_) == 0)
{
uint8_t v_contextDependent_1841_; 
v_contextDependent_1841_ = lean_ctor_get_uint8(v___y_1835_, 1);
v___y_1838_ = v_contextDependent_1841_;
goto v___jp_1837_;
}
else
{
uint8_t v_contextDependent_1842_; 
v_contextDependent_1842_ = lean_ctor_get_uint8(v___y_1835_, sizeof(void*)*2 + 1);
v___y_1838_ = v_contextDependent_1842_;
goto v___jp_1837_;
}
}
v___jp_1837_:
{
if (v___y_1838_ == 0)
{
lean_object* v___x_1839_; uint8_t v_tag_1840_; 
v___x_1839_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1835_);
v_tag_1840_ = 0;
struct lean_results_1 _res = {v___x_1839_, v_tag_1840_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1835_, v___y_1836_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1835_, v___y_1836_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_1832_, 0);
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec_ref(v___y_1820_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1831_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1831_);
lean_dec_ref(v___x_1831_);
return _res;
}
}
else
{
uint8_t v_done_1843_; 
v_done_1843_ = lean_ctor_get_uint8(v_a_1832_, sizeof(void*)*2);
if (v_done_1843_ == 0)
{
lean_object* v_e_x27_1844_; lean_object* v_proof_1845_; uint8_t v_contextDependent_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1877_; 
lean_dec_ref_known(v___x_1831_, 1);
v_e_x27_1844_ = lean_ctor_get(v_a_1832_, 0);
v_proof_1845_ = lean_ctor_get(v_a_1832_, 1);
v_contextDependent_1846_ = lean_ctor_get_uint8(v_a_1832_, sizeof(void*)*2 + 1);
v_isSharedCheck_1877_ = !lean_is_exclusive(v_a_1832_);
if (v_isSharedCheck_1877_ == 0)
{
v___x_1848_ = v_a_1832_;
v_isShared_1849_ = v_isSharedCheck_1877_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_proof_1845_);
lean_inc(v_e_x27_1844_);
lean_dec(v_a_1832_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1877_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___y_1850_; uint8_t v___y_1851_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg(v_e_x27_1844_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 0)
{
if (lean_obj_tag(v___y_1850_) == 0)
{
uint8_t v_done_1852_; uint8_t v_contextDependent_1853_; uint8_t v___y_1855_; 
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec_ref(v___y_1820_);
v_done_1852_ = lean_ctor_get_uint8(v___y_1850_, 0);
v_contextDependent_1853_ = lean_ctor_get_uint8(v___y_1850_, 1);
lean_dec_ref_known(v___y_1850_, 0);
if (v_contextDependent_1846_ == 0)
{
v___y_1855_ = v_contextDependent_1853_;
goto v___jp_1854_;
}
else
{
v___y_1855_ = v_contextDependent_1846_;
goto v___jp_1854_;
}
v___jp_1854_:
{
lean_object* v___x_1857_; 
if (v_isShared_1849_ == 0)
{
v___x_1857_ = v___x_1848_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v_e_x27_1844_);
lean_ctor_set(v_reuseFailAlloc_1859_, 1, v_proof_1845_);
v___x_1857_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
uint8_t v_tag_1858_; 
lean_ctor_set_uint8(v___x_1857_, sizeof(void*)*2, v_done_1852_);
lean_ctor_set_uint8(v___x_1857_, sizeof(void*)*2 + 1, v___y_1855_);
v_tag_1858_ = 0;
struct lean_results_1 _res = {v___x_1857_, v_tag_1858_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_1860_; lean_object* v_proof_1861_; uint8_t v_done_1862_; uint8_t v_contextDependent_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1876_; 
lean_del_object(v___x_1848_);
v_e_x27_1860_ = lean_ctor_get(v___y_1850_, 0);
v_proof_1861_ = lean_ctor_get(v___y_1850_, 1);
v_done_1862_ = lean_ctor_get_uint8(v___y_1850_, sizeof(void*)*2);
v_contextDependent_1863_ = lean_ctor_get_uint8(v___y_1850_, sizeof(void*)*2 + 1);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___y_1850_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1865_ = v___y_1850_;
v_isShared_1866_ = v_isSharedCheck_1876_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_proof_1861_);
lean_inc(v_e_x27_1860_);
lean_dec(v___y_1850_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1876_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___y_1867_; uint8_t v___y_1868_; 
lean_inc_ref(v_e_x27_1860_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_1820_, v_e_x27_1844_, v_proof_1845_, v_e_x27_1860_, v_proof_1861_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
v___y_1867_ = _res.v0;
v___y_1868_ = _res.v1;
}
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
if (v___y_1868_ == 0)
{
uint8_t v___y_1870_; 
if (v_contextDependent_1846_ == 0)
{
v___y_1870_ = v_contextDependent_1863_;
goto v___jp_1869_;
}
else
{
v___y_1870_ = v_contextDependent_1846_;
goto v___jp_1869_;
}
v___jp_1869_:
{
lean_object* v___x_1872_; 
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 1, v___y_1867_);
v___x_1872_ = v___x_1865_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_e_x27_1860_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v___y_1867_);
lean_ctor_set_uint8(v_reuseFailAlloc_1874_, sizeof(void*)*2, v_done_1862_);
v___x_1872_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
uint8_t v_tag_1873_; 
lean_ctor_set_uint8(v___x_1872_, sizeof(void*)*2 + 1, v___y_1870_);
v_tag_1873_ = 0;
struct lean_results_1 _res = {v___x_1872_, v_tag_1873_};
return _res;
}
}
}
else
{
uint8_t v_tag_1875_; 
lean_del_object(v___x_1865_);
lean_dec_ref(v_e_x27_1860_);
v_tag_1875_ = 1;
struct lean_results_1 _res = {v___y_1867_, v_tag_1875_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1848_);
lean_dec_ref(v_proof_1845_);
lean_dec_ref(v_e_x27_1844_);
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec_ref(v___y_1820_);
struct lean_results_1 _res = {v___y_1850_, v___y_1851_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_1832_, 2);
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec_ref(v___y_1820_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1831_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1831_);
lean_dec_ref(v___x_1831_);
return _res;
}
}
}
else
{
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec_ref(v___y_1820_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1831_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1831_);
lean_dec_ref(v___x_1831_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__23___boxed(lean_object* v_pre_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_){
_start:
{
lean_object* v_res_1890_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__23(v_pre_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v_res_1890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1890_, 0, _res.v0);
}
return v_res_1890_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods___redArg(lean_object* v_config_1928_, lean_object* v_thms_1929_, lean_object* v_a_1930_){
_start:
{
lean_object* v___f_1932_; lean_object* v___f_1933_; lean_object* v___f_1934_; lean_object* v___f_1935_; lean_object* v___y_1937_; lean_object* v_post_1938_; lean_object* v___f_1942_; lean_object* v___x_1943_; lean_object* v_env_1944_; uint8_t v_zetaDelta_1945_; uint8_t v_zeta_1946_; uint8_t v_distrib_1947_; lean_object* v_maxChar_1948_; lean_object* v___x_1949_; uint8_t v___x_1950_; uint8_t v___x_1951_; lean_object* v___x_1952_; lean_object* v___f_1953_; lean_object* v_pre_1955_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___f_1962_; lean_object* v_pre_1964_; lean_object* v_pre_1968_; 
v___f_1932_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__6));
v___f_1933_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__7));
lean_inc_ref(v_config_1928_);
v___f_1934_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__8___boxed), 13, 1);
lean_closure_set(v___f_1934_, 0, v_config_1928_);
v___f_1935_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__12));
v___f_1942_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__13));
v___x_1943_ = lean_st_ref_get(v_a_1930_);
v_env_1944_ = lean_ctor_get(v___x_1943_, 0);
lean_inc_ref(v_env_1944_);
lean_dec(v___x_1943_);
v_zetaDelta_1945_ = lean_ctor_get_uint8(v_config_1928_, sizeof(void*)*19 + 20);
v_zeta_1946_ = lean_ctor_get_uint8(v_config_1928_, sizeof(void*)*19 + 21);
v_distrib_1947_ = lean_ctor_get_uint8(v_config_1928_, sizeof(void*)*19 + 22);
v_maxChar_1948_ = lean_ctor_get(v_config_1928_, 8);
lean_inc(v_maxChar_1948_);
lean_dec_ref(v_config_1928_);
v___x_1949_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__19));
v___x_1950_ = 1;
v___x_1951_ = l_Lean_Environment_contains(v_env_1944_, v___x_1949_, v___x_1950_);
lean_dec_ref(v_env_1944_);
v___x_1952_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___closed__20));
lean_inc_ref(v_thms_1929_);
v___f_1953_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__16___boxed), 14, 2);
lean_closure_set(v___f_1953_, 0, v_thms_1929_);
lean_closure_set(v___f_1953_, 1, v___x_1952_);
v___x_1960_ = lean_box(v___x_1950_);
v___x_1961_ = lean_box(v_distrib_1947_);
v___f_1962_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__20___boxed), 16, 4);
lean_closure_set(v___f_1962_, 0, v_maxChar_1948_);
lean_closure_set(v___f_1962_, 1, v___x_1952_);
lean_closure_set(v___f_1962_, 2, v___x_1960_);
lean_closure_set(v___f_1962_, 3, v___x_1961_);
if (v_zeta_1946_ == 0)
{
v_pre_1968_ = v___f_1932_;
goto v___jp_1967_;
}
else
{
v_pre_1968_ = v___f_1933_;
goto v___jp_1967_;
}
v___jp_1936_:
{
lean_object* v___f_1939_; lean_object* v___x_1940_; uint8_t v_tag_1941_; 
v___f_1939_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__14___boxed), 13, 2);
lean_closure_set(v___f_1939_, 0, v_post_1938_);
lean_closure_set(v___f_1939_, 1, v___f_1935_);
v___x_1940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1940_, 0, v___y_1937_);
lean_ctor_set(v___x_1940_, 1, v___f_1939_);
v_tag_1941_ = 0;
struct lean_results_1 _res = {v___x_1940_, v_tag_1941_};
return _res;
}
v___jp_1954_:
{
lean_object* v_post_1956_; lean_object* v___f_1957_; 
v_post_1956_ = lean_ctor_get(v_thms_1929_, 1);
lean_inc_ref(v_post_1956_);
lean_dec_ref(v_thms_1929_);
v___f_1957_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__17___boxed), 13, 2);
lean_closure_set(v___f_1957_, 0, v_pre_1955_);
lean_closure_set(v___f_1957_, 1, v___f_1953_);
if (v___x_1951_ == 0)
{
lean_object* v___f_1958_; 
lean_dec_ref(v___f_1934_);
v___f_1958_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__18___boxed), 14, 3);
lean_closure_set(v___f_1958_, 0, v_post_1956_);
lean_closure_set(v___f_1958_, 1, v___x_1952_);
lean_closure_set(v___f_1958_, 2, v___f_1942_);
v___y_1937_ = v___f_1957_;
v_post_1938_ = v___f_1958_;
goto v___jp_1936_;
}
else
{
lean_object* v___f_1959_; 
v___f_1959_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__19___boxed), 15, 4);
lean_closure_set(v___f_1959_, 0, v___f_1934_);
lean_closure_set(v___f_1959_, 1, v_post_1956_);
lean_closure_set(v___f_1959_, 2, v___x_1952_);
lean_closure_set(v___f_1959_, 3, v___f_1942_);
v___y_1937_ = v___f_1957_;
v_post_1938_ = v___f_1959_;
goto v___jp_1936_;
}
}
v___jp_1963_:
{
if (v___x_1951_ == 0)
{
lean_object* v___f_1965_; 
lean_dec_ref(v___f_1962_);
v___f_1965_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__21___boxed), 12, 1);
lean_closure_set(v___f_1965_, 0, v_pre_1964_);
v_pre_1955_ = v___f_1965_;
goto v___jp_1954_;
}
else
{
lean_object* v___f_1966_; 
v___f_1966_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__22___boxed), 13, 2);
lean_closure_set(v___f_1966_, 0, v___f_1962_);
lean_closure_set(v___f_1966_, 1, v_pre_1964_);
v_pre_1955_ = v___f_1966_;
goto v___jp_1954_;
}
}
v___jp_1967_:
{
if (v_zetaDelta_1945_ == 0)
{
lean_inc_ref(v_pre_1968_);
v_pre_1964_ = v_pre_1968_;
goto v___jp_1963_;
}
else
{
lean_object* v___f_1969_; 
lean_inc_ref(v_pre_1968_);
v___f_1969_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymMethods___redArg___lam__23___boxed), 12, 1);
lean_closure_set(v___f_1969_, 0, v_pre_1968_);
v_pre_1964_ = v___f_1969_;
goto v___jp_1963_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___redArg___boxed(lean_object* v_config_1970_, lean_object* v_thms_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_){
_start:
{
lean_object* v_res_1974_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg(v_config_1970_, v_thms_1971_, v_a_1972_);
v_res_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1974_, 0, _res.v0);
}
lean_dec(v_a_1972_);
return v_res_1974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymMethods(lean_object* v_config_1975_, lean_object* v_thms_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_){
_start:
{
return l_Lean_Meta_Grind_mkNormSymMethods___redArg(v_config_1975_, v_thms_1976_, v_a_1978_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymMethods___boxed(lean_object* v_config_1982_, lean_object* v_thms_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_){
_start:
{
lean_object* v_res_1987_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods(v_config_1982_, v_thms_1983_, v_a_1984_, v_a_1985_);
v_res_1987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1987_, 0, _res.v0);
}
lean_dec(v_a_1985_);
lean_dec_ref(v_a_1984_);
return v_res_1987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__0(lean_object* v_x_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v___y_2000_; uint8_t v___y_2001_; 
lean_inc_ref(v___y_1989_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpProj___redArg(v___y_1989_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
v___y_2000_ = _res.v0;
v___y_2001_ = _res.v1;
}
if (v___y_2001_ == 0)
{
if (lean_obj_tag(v___y_2000_) == 0)
{
uint8_t v_done_2002_; 
v_done_2002_ = lean_ctor_get_uint8(v___y_2000_, 0);
if (v_done_2002_ == 0)
{
lean_object* v___y_2003_; uint8_t v___y_2004_; 
lean_dec_ref_known(v___y_2000_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg(v___y_1989_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
v___y_2003_ = _res.v0;
v___y_2004_ = _res.v1;
}
lean_dec_ref(v___y_1989_);
struct lean_results_1 _res = {v___y_2003_, v___y_2004_};
return _res;
}
else
{
lean_dec_ref(v___y_1989_);
struct lean_results_1 _res = {v___y_2000_, v___y_2001_};
return _res;
}
}
else
{
uint8_t v_done_2005_; 
lean_dec_ref(v___y_1989_);
v_done_2005_ = lean_ctor_get_uint8(v___y_2000_, sizeof(void*)*1);
if (v_done_2005_ == 0)
{
lean_object* v_e_x27_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2017_; 
v_e_x27_2006_ = lean_ctor_get(v___y_2000_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v___y_2000_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_2008_ = v___y_2000_;
v_isShared_2009_ = v_isSharedCheck_2017_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_e_x27_2006_);
lean_dec(v___y_2000_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2017_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___y_2010_; uint8_t v___y_2011_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg(v_e_x27_2006_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
v___y_2010_ = _res.v0;
v___y_2011_ = _res.v1;
}
if (v___y_2011_ == 0)
{
if (lean_obj_tag(v___y_2010_) == 0)
{
uint8_t v_done_2012_; lean_object* v___x_2014_; 
v_done_2012_ = lean_ctor_get_uint8(v___y_2010_, 0);
lean_dec_ref_known(v___y_2010_, 0);
if (v_isShared_2009_ == 0)
{
v___x_2014_ = v___x_2008_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v_e_x27_2006_);
v___x_2014_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
uint8_t v_tag_2015_; 
lean_ctor_set_uint8(v___x_2014_, sizeof(void*)*1, v_done_2012_);
v_tag_2015_ = 0;
struct lean_results_1 _res = {v___x_2014_, v_tag_2015_};
return _res;
}
}
else
{
lean_del_object(v___x_2008_);
lean_dec_ref(v_e_x27_2006_);
struct lean_results_1 _res = {v___y_2010_, v___y_2011_};
return _res;
}
}
else
{
lean_del_object(v___x_2008_);
lean_dec_ref(v_e_x27_2006_);
struct lean_results_1 _res = {v___y_2010_, v___y_2011_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2000_, v___y_2001_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_1989_);
struct lean_results_1 _res = {v___y_2000_, v___y_2001_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__0___boxed(lean_object* v_x_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_){
_start:
{
lean_object* v_res_2030_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__0(v_x_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_);
v_res_2030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2030_, 0, _res.v0);
}
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec_ref(v___y_2021_);
lean_dec(v___y_2020_);
return v_res_2030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1(lean_object* v_x_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v___x_2046_; 
v___x_2046_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1___closed__0));
return l_Lean_Meta_Sym_DSimp_evalGround___redArg(v___x_2046_, v___y_2035_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1___boxed(lean_object* v_x_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_){
_start:
{
lean_object* v_res_2061_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__1(v_x_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v_res_2061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2061_, 0, _res.v0);
}
lean_dec(v___y_2059_);
lean_dec_ref(v___y_2058_);
lean_dec(v___y_2057_);
lean_dec_ref(v___y_2056_);
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
return v_res_2061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__2(lean_object* v_dsimp_2062_, lean_object* v___f_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
lean_object* v___x_2075_; lean_object* v___y_2076_; uint8_t v___y_2077_; 
v___x_2075_ = lean_box(0);
lean_inc_ref(v___y_2064_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_Decls_toDSimproc(v_dsimp_2062_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_);
v___y_2076_ = _res.v0;
v___y_2077_ = _res.v1;
}
if (v___y_2077_ == 0)
{
if (lean_obj_tag(v___y_2076_) == 0)
{
uint8_t v_done_2078_; 
v_done_2078_ = lean_ctor_get_uint8(v___y_2076_, 0);
if (v_done_2078_ == 0)
{
lean_object* v___x_2079_; 
lean_dec_ref_known(v___y_2076_, 0);
v___x_2079_ = lean_apply_12(v___f_2063_, v___x_2075_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2079_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2079_);
lean_dec_ref(v___x_2079_);
return _res;
}
else
{
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
lean_dec_ref(v___f_2063_);
struct lean_results_1 _res = {v___y_2076_, v___y_2077_};
return _res;
}
}
else
{
uint8_t v_done_2080_; 
lean_dec_ref(v___y_2064_);
v_done_2080_ = lean_ctor_get_uint8(v___y_2076_, sizeof(void*)*1);
if (v_done_2080_ == 0)
{
lean_object* v_e_x27_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2092_; 
v_e_x27_2081_ = lean_ctor_get(v___y_2076_, 0);
v_isSharedCheck_2092_ = !lean_is_exclusive(v___y_2076_);
if (v_isSharedCheck_2092_ == 0)
{
v___x_2083_ = v___y_2076_;
v_isShared_2084_ = v_isSharedCheck_2092_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_e_x27_2081_);
lean_dec(v___y_2076_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2092_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v___x_2085_; 
lean_inc_ref(v_e_x27_2081_);
v___x_2085_ = lean_apply_12(v___f_2063_, v___x_2075_, v_e_x27_2081_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, lean_box(0));
if (lean_ptr_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_a_2086_);
if (lean_obj_tag(v_a_2086_) == 0)
{
uint8_t v_done_2087_; lean_object* v___x_2089_; 
lean_dec_ref_known(v___x_2085_, 1);
v_done_2087_ = lean_ctor_get_uint8(v_a_2086_, 0);
lean_dec_ref_known(v_a_2086_, 0);
if (v_isShared_2084_ == 0)
{
v___x_2089_ = v___x_2083_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v_e_x27_2081_);
v___x_2089_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
uint8_t v_tag_2090_; 
lean_ctor_set_uint8(v___x_2089_, sizeof(void*)*1, v_done_2087_);
v_tag_2090_ = 0;
struct lean_results_1 _res = {v___x_2089_, v_tag_2090_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_2086_, 1);
lean_del_object(v___x_2083_);
lean_dec_ref(v_e_x27_2081_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2085_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2085_);
lean_dec_ref(v___x_2085_);
return _res;
}
}
else
{
lean_del_object(v___x_2083_);
lean_dec_ref(v_e_x27_2081_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2085_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2085_);
lean_dec_ref(v___x_2085_);
return _res;
}
}
}
else
{
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec(v___y_2065_);
lean_dec_ref(v___f_2063_);
struct lean_results_1 _res = {v___y_2076_, v___y_2077_};
return _res;
}
}
}
else
{
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
lean_dec_ref(v___f_2063_);
struct lean_results_1 _res = {v___y_2076_, v___y_2077_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__2___boxed(lean_object* v_dsimp_2093_, lean_object* v___f_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
lean_object* v_res_2106_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__2(v_dsimp_2093_, v___f_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_);
v_res_2106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2106_, 0, _res.v0);
}
lean_dec_ref(v_dsimp_2093_);
return v_res_2106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__3(lean_object* v_pre_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_){
_start:
{
lean_object* v___x_2119_; 
lean_inc(v___y_2117_);
lean_inc_ref(v___y_2116_);
lean_inc(v___y_2115_);
lean_inc_ref(v___y_2114_);
lean_inc(v___y_2113_);
lean_inc_ref(v___y_2112_);
lean_inc_ref(v___y_2108_);
v___x_2119_ = lean_apply_11(v_pre_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, lean_box(0));
if (lean_ptr_tag(v___x_2119_) == 0)
{
lean_object* v_a_2120_; 
v_a_2120_ = lean_ctor_get(v___x_2119_, 0);
lean_inc(v_a_2120_);
if (lean_obj_tag(v_a_2120_) == 0)
{
uint8_t v_done_2121_; 
v_done_2121_ = lean_ctor_get_uint8(v_a_2120_, 0);
lean_dec_ref_known(v_a_2120_, 0);
if (v_done_2121_ == 0)
{
lean_object* v___y_2122_; uint8_t v___y_2123_; 
lean_dec_ref_known(v___x_2119_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(v___y_2108_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_);
v___y_2122_ = _res.v0;
v___y_2123_ = _res.v1;
}
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec_ref(v___y_2108_);
struct lean_results_1 _res = {v___y_2122_, v___y_2123_};
return _res;
}
else
{
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec_ref(v___y_2108_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2119_);
lean_dec_ref(v___x_2119_);
return _res;
}
}
else
{
uint8_t v_done_2124_; 
lean_dec_ref(v___y_2108_);
v_done_2124_ = lean_ctor_get_uint8(v_a_2120_, sizeof(void*)*1);
if (v_done_2124_ == 0)
{
lean_object* v_e_x27_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2136_; 
lean_dec_ref_known(v___x_2119_, 1);
v_e_x27_2125_ = lean_ctor_get(v_a_2120_, 0);
v_isSharedCheck_2136_ = !lean_is_exclusive(v_a_2120_);
if (v_isSharedCheck_2136_ == 0)
{
v___x_2127_ = v_a_2120_;
v_isShared_2128_ = v_isSharedCheck_2136_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_e_x27_2125_);
lean_dec(v_a_2120_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2136_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___y_2129_; uint8_t v___y_2130_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(v_e_x27_2125_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_);
v___y_2129_ = _res.v0;
v___y_2130_ = _res.v1;
}
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
if (v___y_2130_ == 0)
{
if (lean_obj_tag(v___y_2129_) == 0)
{
uint8_t v_done_2131_; lean_object* v___x_2133_; 
v_done_2131_ = lean_ctor_get_uint8(v___y_2129_, 0);
lean_dec_ref_known(v___y_2129_, 0);
if (v_isShared_2128_ == 0)
{
v___x_2133_ = v___x_2127_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v_e_x27_2125_);
v___x_2133_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
uint8_t v_tag_2134_; 
lean_ctor_set_uint8(v___x_2133_, sizeof(void*)*1, v_done_2131_);
v_tag_2134_ = 0;
struct lean_results_1 _res = {v___x_2133_, v_tag_2134_};
return _res;
}
}
else
{
lean_del_object(v___x_2127_);
lean_dec_ref(v_e_x27_2125_);
struct lean_results_1 _res = {v___y_2129_, v___y_2130_};
return _res;
}
}
else
{
lean_del_object(v___x_2127_);
lean_dec_ref(v_e_x27_2125_);
struct lean_results_1 _res = {v___y_2129_, v___y_2130_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_2120_, 1);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2119_);
lean_dec_ref(v___x_2119_);
return _res;
}
}
}
else
{
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec_ref(v___y_2108_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2119_);
lean_dec_ref(v___x_2119_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__3___boxed(lean_object* v_pre_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
lean_object* v_res_2149_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__3(v_pre_2137_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v_res_2149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2149_, 0, _res.v0);
}
return v_res_2149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__4(lean_object* v___f_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v___x_2162_; lean_object* v___y_2163_; uint8_t v___y_2164_; 
v___x_2162_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_beta___redArg(v___y_2151_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
v___y_2163_ = _res.v0;
v___y_2164_ = _res.v1;
}
if (v___y_2164_ == 0)
{
if (lean_obj_tag(v___y_2163_) == 0)
{
uint8_t v_done_2165_; 
v_done_2165_ = lean_ctor_get_uint8(v___y_2163_, 0);
if (v_done_2165_ == 0)
{
lean_object* v___x_2166_; 
lean_dec_ref_known(v___y_2163_, 0);
v___x_2166_ = lean_apply_12(v___f_2150_, v___x_2162_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2166_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2166_);
lean_dec_ref(v___x_2166_);
return _res;
}
else
{
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec_ref(v___f_2150_);
struct lean_results_1 _res = {v___y_2163_, v___y_2164_};
return _res;
}
}
else
{
uint8_t v_done_2167_; 
lean_dec_ref(v___y_2151_);
v_done_2167_ = lean_ctor_get_uint8(v___y_2163_, sizeof(void*)*1);
if (v_done_2167_ == 0)
{
lean_object* v_e_x27_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2179_; 
v_e_x27_2168_ = lean_ctor_get(v___y_2163_, 0);
v_isSharedCheck_2179_ = !lean_is_exclusive(v___y_2163_);
if (v_isSharedCheck_2179_ == 0)
{
v___x_2170_ = v___y_2163_;
v_isShared_2171_ = v_isSharedCheck_2179_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_e_x27_2168_);
lean_dec(v___y_2163_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2179_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2172_; 
lean_inc_ref(v_e_x27_2168_);
v___x_2172_ = lean_apply_12(v___f_2150_, v___x_2162_, v_e_x27_2168_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, lean_box(0));
if (lean_ptr_tag(v___x_2172_) == 0)
{
lean_object* v_a_2173_; 
v_a_2173_ = lean_ctor_get(v___x_2172_, 0);
lean_inc(v_a_2173_);
if (lean_obj_tag(v_a_2173_) == 0)
{
uint8_t v_done_2174_; lean_object* v___x_2176_; 
lean_dec_ref_known(v___x_2172_, 1);
v_done_2174_ = lean_ctor_get_uint8(v_a_2173_, 0);
lean_dec_ref_known(v_a_2173_, 0);
if (v_isShared_2171_ == 0)
{
v___x_2176_ = v___x_2170_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_e_x27_2168_);
v___x_2176_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
uint8_t v_tag_2177_; 
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*1, v_done_2174_);
v_tag_2177_ = 0;
struct lean_results_1 _res = {v___x_2176_, v_tag_2177_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_2173_, 1);
lean_del_object(v___x_2170_);
lean_dec_ref(v_e_x27_2168_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2172_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2172_);
lean_dec_ref(v___x_2172_);
return _res;
}
}
else
{
lean_del_object(v___x_2170_);
lean_dec_ref(v_e_x27_2168_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2172_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2172_);
lean_dec_ref(v___x_2172_);
return _res;
}
}
}
else
{
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec(v___y_2152_);
lean_dec_ref(v___f_2150_);
struct lean_results_1 _res = {v___y_2163_, v___y_2164_};
return _res;
}
}
}
else
{
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec_ref(v___f_2150_);
struct lean_results_1 _res = {v___y_2163_, v___y_2164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__4___boxed(lean_object* v___f_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v_res_2192_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__4(v___f_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_);
v_res_2192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2192_, 0, _res.v0);
}
return v_res_2192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__5(lean_object* v___f_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
lean_object* v___y_2206_; lean_object* v_e_x27_2207_; uint8_t v_done_2208_; lean_object* v___x_2214_; lean_object* v___y_2215_; uint8_t v___y_2216_; 
v___x_2214_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_beta___redArg(v___y_2194_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
v___y_2215_ = _res.v0;
v___y_2216_ = _res.v1;
}
if (v___y_2216_ == 0)
{
if (lean_obj_tag(v___y_2215_) == 0)
{
uint8_t v_done_2217_; 
v_done_2217_ = lean_ctor_get_uint8(v___y_2215_, 0);
if (v_done_2217_ == 0)
{
lean_object* v___x_2218_; 
lean_dec_ref_known(v___y_2215_, 0);
lean_inc(v___y_2203_);
lean_inc_ref(v___y_2202_);
lean_inc(v___y_2201_);
lean_inc_ref(v___y_2200_);
lean_inc(v___y_2199_);
lean_inc_ref(v___y_2198_);
lean_inc_ref(v___y_2194_);
v___x_2218_ = lean_apply_12(v___f_2193_, v___x_2214_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, lean_box(0));
if (lean_ptr_tag(v___x_2218_) == 0)
{
lean_object* v_a_2219_; 
v_a_2219_ = lean_ctor_get(v___x_2218_, 0);
lean_inc(v_a_2219_);
if (lean_obj_tag(v_a_2219_) == 0)
{
uint8_t v_done_2220_; 
v_done_2220_ = lean_ctor_get_uint8(v_a_2219_, 0);
lean_dec_ref_known(v_a_2219_, 0);
if (v_done_2220_ == 0)
{
lean_object* v___y_2221_; uint8_t v___y_2222_; 
lean_dec_ref_known(v___x_2218_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zeta___redArg(v___y_2194_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
v___y_2221_ = _res.v0;
v___y_2222_ = _res.v1;
}
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec_ref(v___y_2194_);
struct lean_results_1 _res = {v___y_2221_, v___y_2222_};
return _res;
}
else
{
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec_ref(v___y_2194_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2218_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2218_);
lean_dec_ref(v___x_2218_);
return _res;
}
}
else
{
lean_object* v_e_x27_2223_; uint8_t v_done_2224_; 
lean_dec_ref(v___y_2194_);
v_e_x27_2223_ = lean_ctor_get(v_a_2219_, 0);
lean_inc_ref(v_e_x27_2223_);
v_done_2224_ = lean_ctor_get_uint8(v_a_2219_, sizeof(void*)*1);
lean_dec_ref_known(v_a_2219_, 1);
v___y_2206_ = v___x_2218_;
v_e_x27_2207_ = v_e_x27_2223_;
v_done_2208_ = v_done_2224_;
goto v___jp_2205_;
}
}
else
{
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec_ref(v___y_2194_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2218_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2218_);
lean_dec_ref(v___x_2218_);
return _res;
}
}
else
{
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec(v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v___y_2195_);
lean_dec_ref(v___y_2194_);
lean_dec_ref(v___f_2193_);
struct lean_results_1 _res = {v___y_2215_, v___y_2216_};
return _res;
}
}
else
{
uint8_t v_done_2225_; 
lean_dec_ref(v___y_2194_);
v_done_2225_ = lean_ctor_get_uint8(v___y_2215_, sizeof(void*)*1);
if (v_done_2225_ == 0)
{
lean_object* v_e_x27_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2246_; 
v_e_x27_2226_ = lean_ctor_get(v___y_2215_, 0);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___y_2215_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2228_ = v___y_2215_;
v_isShared_2229_ = v_isSharedCheck_2246_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_e_x27_2226_);
lean_dec(v___y_2215_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2246_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v___x_2230_; 
lean_inc(v___y_2203_);
lean_inc_ref(v___y_2202_);
lean_inc(v___y_2201_);
lean_inc_ref(v___y_2200_);
lean_inc(v___y_2199_);
lean_inc_ref(v___y_2198_);
lean_inc_ref(v_e_x27_2226_);
v___x_2230_ = lean_apply_12(v___f_2193_, v___x_2214_, v_e_x27_2226_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, lean_box(0));
if (lean_ptr_tag(v___x_2230_) == 0)
{
lean_object* v_a_2231_; 
v_a_2231_ = lean_ctor_get(v___x_2230_, 0);
lean_inc(v_a_2231_);
if (lean_obj_tag(v_a_2231_) == 0)
{
lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2242_; 
v_isSharedCheck_2242_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2242_ == 0)
{
lean_object* v_unused_2243_; 
v_unused_2243_ = lean_ctor_get(v___x_2230_, 0);
lean_dec(v_unused_2243_);
v___x_2233_ = v___x_2230_;
v_isShared_2234_ = v_isSharedCheck_2242_;
goto v_resetjp_2232_;
}
else
{
lean_dec(v___x_2230_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2242_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
uint8_t v_done_2235_; lean_object* v___x_2237_; 
v_done_2235_ = lean_ctor_get_uint8(v_a_2231_, 0);
lean_dec_ref_known(v_a_2231_, 0);
lean_inc_ref(v_e_x27_2226_);
if (v_isShared_2229_ == 0)
{
v___x_2237_ = v___x_2228_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v_e_x27_2226_);
v___x_2237_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
lean_object* v___x_2239_; 
lean_ctor_set_uint8(v___x_2237_, sizeof(void*)*1, v_done_2235_);
if (v_isShared_2234_ == 0)
{
lean_ctor_set(v___x_2233_, 0, v___x_2237_);
v___x_2239_ = v___x_2233_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v___x_2237_);
v___x_2239_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
v___y_2206_ = v___x_2239_;
v_e_x27_2207_ = v_e_x27_2226_;
v_done_2208_ = v_done_2235_;
goto v___jp_2205_;
}
}
}
}
else
{
lean_object* v_e_x27_2244_; uint8_t v_done_2245_; 
lean_del_object(v___x_2228_);
lean_dec_ref(v_e_x27_2226_);
v_e_x27_2244_ = lean_ctor_get(v_a_2231_, 0);
lean_inc_ref(v_e_x27_2244_);
v_done_2245_ = lean_ctor_get_uint8(v_a_2231_, sizeof(void*)*1);
lean_dec_ref_known(v_a_2231_, 1);
v___y_2206_ = v___x_2230_;
v_e_x27_2207_ = v_e_x27_2244_;
v_done_2208_ = v_done_2245_;
goto v___jp_2205_;
}
}
else
{
lean_del_object(v___x_2228_);
lean_dec_ref(v_e_x27_2226_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2230_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2230_);
lean_dec_ref(v___x_2230_);
return _res;
}
}
}
else
{
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec(v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v___y_2195_);
lean_dec_ref(v___f_2193_);
struct lean_results_1 _res = {v___y_2215_, v___y_2216_};
return _res;
}
}
}
else
{
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec(v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v___y_2195_);
lean_dec_ref(v___y_2194_);
lean_dec_ref(v___f_2193_);
struct lean_results_1 _res = {v___y_2215_, v___y_2216_};
return _res;
}
v___jp_2205_:
{
if (v_done_2208_ == 0)
{
lean_object* v___y_2209_; uint8_t v___y_2210_; 
lean_dec_ref(v___y_2206_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zeta___redArg(v_e_x27_2207_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
if (v___y_2210_ == 0)
{
if (lean_obj_tag(v___y_2209_) == 0)
{
uint8_t v_done_2211_; lean_object* v___x_2212_; uint8_t v_tag_2213_; 
v_done_2211_ = lean_ctor_get_uint8(v___y_2209_, 0);
lean_dec_ref_known(v___y_2209_, 0);
v___x_2212_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2212_, 0, v_e_x27_2207_);
lean_ctor_set_uint8(v___x_2212_, sizeof(void*)*1, v_done_2211_);
v_tag_2213_ = 0;
struct lean_results_1 _res = {v___x_2212_, v_tag_2213_};
return _res;
}
else
{
lean_dec_ref(v_e_x27_2207_);
struct lean_results_1 _res = {v___y_2209_, v___y_2210_};
return _res;
}
}
else
{
lean_dec_ref(v_e_x27_2207_);
struct lean_results_1 _res = {v___y_2209_, v___y_2210_};
return _res;
}
}
else
{
lean_dec_ref(v_e_x27_2207_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2206_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2206_);
lean_dec_ref(v___y_2206_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__5___boxed(lean_object* v___f_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_){
_start:
{
lean_object* v_res_2259_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__5(v___f_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_);
v_res_2259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2259_, 0, _res.v0);
}
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods(lean_object* v_config_2266_, lean_object* v_thms_2267_){
_start:
{
uint8_t v_zetaDelta_2268_; uint8_t v_zeta_2269_; lean_object* v___f_2270_; lean_object* v_pre_2272_; lean_object* v_pre_2277_; 
v_zetaDelta_2268_ = lean_ctor_get_uint8(v_config_2266_, sizeof(void*)*19 + 20);
v_zeta_2269_ = lean_ctor_get_uint8(v_config_2266_, sizeof(void*)*19 + 21);
v___f_2270_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__1));
if (v_zeta_2269_ == 0)
{
lean_object* v_pre_2279_; 
v_pre_2279_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__2));
v_pre_2277_ = v_pre_2279_;
goto v___jp_2276_;
}
else
{
lean_object* v_pre_2280_; 
v_pre_2280_ = ((lean_object*)(l_Lean_Meta_Grind_mkNormSymDSimpMethods___closed__3));
v_pre_2277_ = v_pre_2280_;
goto v___jp_2276_;
}
v___jp_2271_:
{
lean_object* v_dsimp_2273_; lean_object* v_post_2274_; lean_object* v___x_2275_; 
v_dsimp_2273_ = lean_ctor_get(v_thms_2267_, 2);
lean_inc_ref(v_dsimp_2273_);
lean_dec_ref(v_thms_2267_);
v_post_2274_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__2___boxed), 13, 2);
lean_closure_set(v_post_2274_, 0, v_dsimp_2273_);
lean_closure_set(v_post_2274_, 1, v___f_2270_);
v___x_2275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2275_, 0, v_pre_2272_);
lean_ctor_set(v___x_2275_, 1, v_post_2274_);
return v___x_2275_;
}
v___jp_2276_:
{
if (v_zetaDelta_2268_ == 0)
{
lean_inc_ref(v_pre_2277_);
v_pre_2272_ = v_pre_2277_;
goto v___jp_2271_;
}
else
{
lean_object* v_pre_2278_; 
lean_inc_ref(v_pre_2277_);
v_pre_2278_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkNormSymDSimpMethods___lam__3___boxed), 12, 1);
lean_closure_set(v_pre_2278_, 0, v_pre_2277_);
v_pre_2272_ = v_pre_2278_;
goto v___jp_2271_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkNormSymDSimpMethods___boxed(lean_object* v_config_2281_, lean_object* v_thms_2282_){
_start:
{
lean_object* v_res_2283_; 
v_res_2283_ = l_Lean_Meta_Grind_mkNormSymDSimpMethods(v_config_2281_, v_thms_2282_);
lean_dec_ref(v_config_2281_);
return v_res_2283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___redArg(lean_object* v_e_2284_, lean_object* v___y_2285_){
_start:
{
uint8_t v___x_2287_; 
v___x_2287_ = l_Lean_Expr_hasMVar(v_e_2284_);
if (v___x_2287_ == 0)
{
uint8_t v_tag_2288_; 
v_tag_2288_ = 0;
struct lean_results_1 _res = {v_e_2284_, v_tag_2288_};
return _res;
}
else
{
lean_object* v___x_2289_; lean_object* v_mctx_2290_; lean_object* v___x_2291_; lean_object* v_fst_2292_; lean_object* v_snd_2293_; lean_object* v___x_2294_; lean_object* v_cache_2295_; lean_object* v_zetaDeltaFVarIds_2296_; lean_object* v_postponed_2297_; lean_object* v_diag_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2307_; 
v___x_2289_ = lean_st_ref_get(v___y_2285_);
v_mctx_2290_ = lean_ctor_get(v___x_2289_, 0);
lean_inc_ref(v_mctx_2290_);
lean_dec(v___x_2289_);
v___x_2291_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2284_, v_mctx_2290_);
v_fst_2292_ = lean_ctor_get(v___x_2291_, 0);
lean_inc(v_fst_2292_);
v_snd_2293_ = lean_ctor_get(v___x_2291_, 1);
lean_inc(v_snd_2293_);
lean_dec_ref(v___x_2291_);
v___x_2294_ = lean_st_ref_take(v___y_2285_);
v_cache_2295_ = lean_ctor_get(v___x_2294_, 1);
v_zetaDeltaFVarIds_2296_ = lean_ctor_get(v___x_2294_, 2);
v_postponed_2297_ = lean_ctor_get(v___x_2294_, 3);
v_diag_2298_ = lean_ctor_get(v___x_2294_, 4);
v_isSharedCheck_2307_ = !lean_is_exclusive(v___x_2294_);
if (v_isSharedCheck_2307_ == 0)
{
lean_object* v_unused_2308_; 
v_unused_2308_ = lean_ctor_get(v___x_2294_, 0);
lean_dec(v_unused_2308_);
v___x_2300_ = v___x_2294_;
v_isShared_2301_ = v_isSharedCheck_2307_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_diag_2298_);
lean_inc(v_postponed_2297_);
lean_inc(v_zetaDeltaFVarIds_2296_);
lean_inc(v_cache_2295_);
lean_dec(v___x_2294_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2307_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2303_; 
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 0, v_snd_2293_);
v___x_2303_ = v___x_2300_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_snd_2293_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v_cache_2295_);
lean_ctor_set(v_reuseFailAlloc_2306_, 2, v_zetaDeltaFVarIds_2296_);
lean_ctor_set(v_reuseFailAlloc_2306_, 3, v_postponed_2297_);
lean_ctor_set(v_reuseFailAlloc_2306_, 4, v_diag_2298_);
v___x_2303_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
lean_object* v___x_2304_; uint8_t v_tag_2305_; 
v___x_2304_ = lean_st_ref_put(v___y_2285_, v___x_2303_);
v_tag_2305_ = 0;
struct lean_results_1 _res = {v_fst_2292_, v_tag_2305_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___redArg___boxed(lean_object* v_e_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_){
_start:
{
lean_object* v_res_2312_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___redArg(v_e_2309_, v___y_2310_);
v_res_2312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2312_, 0, _res.v0);
}
lean_dec(v___y_2310_);
return v_res_2312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0(lean_object* v_e_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___redArg(v_e_2313_, v___y_2320_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___boxed(lean_object* v_e_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_){
_start:
{
lean_object* v_res_2337_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0(v_e_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_);
v_res_2337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2337_, 0, _res.v0);
}
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec_ref(v___y_2330_);
lean_dec(v___y_2329_);
lean_dec_ref(v___y_2328_);
lean_dec(v___y_2327_);
return v_res_2337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_normLegacy(lean_object* v_e_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_){
_start:
{
lean_object* v___y_2349_; uint8_t v___y_2350_; lean_object* v___y_2351_; uint8_t v___y_2352_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_normLegacy_spec__0___redArg(v_e_2338_, v_a_2345_);
v___y_2349_ = _res.v0;
v___y_2350_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpCore(v___y_2349_, v_a_2339_, v_a_2340_, v_a_2341_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_);
v___y_2351_ = _res.v0;
v___y_2352_ = _res.v1;
}
if (v___y_2352_ == 0)
{
lean_object* v_expr_2353_; lean_object* v_proof_x3f_2354_; uint8_t v_cache_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2366_; 
v_expr_2353_ = lean_ctor_get(v___y_2351_, 0);
v_proof_x3f_2354_ = lean_ctor_get(v___y_2351_, 1);
v_cache_2355_ = lean_ctor_get_uint8(v___y_2351_, sizeof(void*)*2);
v_isSharedCheck_2366_ = !lean_is_exclusive(v___y_2351_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2357_ = v___y_2351_;
v_isShared_2358_ = v_isSharedCheck_2366_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_proof_x3f_2354_);
lean_inc(v_expr_2353_);
lean_dec(v___y_2351_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2366_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
lean_object* v___y_2359_; uint8_t v___y_2360_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eraseIrrelevantMData(v_expr_2353_, v_a_2346_, v_a_2347_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
lean_object* v___x_2362_; 
if (v_isShared_2358_ == 0)
{
lean_ctor_set(v___x_2357_, 0, v___y_2359_);
v___x_2362_ = v___x_2357_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v___y_2359_);
lean_ctor_set(v_reuseFailAlloc_2364_, 1, v_proof_x3f_2354_);
lean_ctor_set_uint8(v_reuseFailAlloc_2364_, sizeof(void*)*2, v_cache_2355_);
v___x_2362_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
uint8_t v_tag_2363_; 
v_tag_2363_ = 0;
struct lean_results_1 _res = {v___x_2362_, v_tag_2363_};
return _res;
}
}
else
{
uint8_t v_tag_2365_; 
lean_del_object(v___x_2357_);
lean_dec(v_proof_x3f_2354_);
v_tag_2365_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2365_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2351_, v___y_2352_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normLegacy___boxed(lean_object* v_e_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_){
_start:
{
lean_object* v_res_2378_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_normLegacy(v_e_2367_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
v_res_2378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2378_, 0, _res.v0);
}
lean_dec(v_a_2376_);
lean_dec_ref(v_a_2375_);
lean_dec(v_a_2374_);
lean_dec_ref(v_a_2373_);
lean_dec(v_a_2372_);
lean_dec_ref(v_a_2371_);
lean_dec(v_a_2370_);
lean_dec_ref(v_a_2369_);
lean_dec(v_a_2368_);
return v_res_2378_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_normSym___redArg___closed__0(void){
_start:
{
lean_object* v___x_2379_; 
v___x_2379_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2379_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_normSym___redArg___closed__1(void){
_start:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2380_ = lean_obj_once(&l_Lean_Meta_Grind_normSym___redArg___closed__0, &l_Lean_Meta_Grind_normSym___redArg___closed__0_once, _init_l_Lean_Meta_Grind_normSym___redArg___closed__0);
v___x_2381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
return v___x_2381_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_normSym___redArg___closed__2(void){
_start:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2382_ = lean_obj_once(&l_Lean_Meta_Grind_normSym___redArg___closed__1, &l_Lean_Meta_Grind_normSym___redArg___closed__1_once, _init_l_Lean_Meta_Grind_normSym___redArg___closed__1);
v___x_2383_ = lean_unsigned_to_nat(0u);
v___x_2384_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2383_);
lean_ctor_set(v___x_2384_, 1, v___x_2382_);
lean_ctor_set(v___x_2384_, 2, v___x_2382_);
lean_ctor_set(v___x_2384_, 3, v___x_2382_);
return v___x_2384_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_normSym___redArg___closed__3(void){
_start:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; 
v___x_2385_ = lean_obj_once(&l_Lean_Meta_Grind_normSym___redArg___closed__1, &l_Lean_Meta_Grind_normSym___redArg___closed__1_once, _init_l_Lean_Meta_Grind_normSym___redArg___closed__1);
v___x_2386_ = lean_unsigned_to_nat(0u);
v___x_2387_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2386_);
lean_ctor_set(v___x_2387_, 1, v___x_2385_);
lean_ctor_set(v___x_2387_, 2, v___x_2385_);
return v___x_2387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_normSym___redArg(lean_object* v_e_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v___y_2397_; uint8_t v___y_2398_; lean_object* v___y_2399_; uint8_t v___y_2400_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getNormSymTheorems___redArg(v_a_2395_);
v___y_2397_ = _res.v0;
v___y_2398_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_2389_);
v___y_2399_ = _res.v0;
v___y_2400_ = _res.v1;
}
if (v___y_2400_ == 0)
{
lean_object* v___y_2401_; uint8_t v___y_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___y_2406_; uint8_t v___y_2407_; 
lean_inc(v___y_2397_);
lean_inc(v___y_2399_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkNormSymMethods___redArg(v___y_2399_, v___y_2397_, v_a_2395_);
v___y_2401_ = _res.v0;
v___y_2402_ = _res.v1;
}
v___x_2403_ = l_Lean_Meta_Grind_mkNormSymDSimpMethods(v___y_2399_, v___y_2397_);
lean_dec(v___y_2399_);
v___x_2404_ = lean_obj_once(&l_Lean_Meta_Grind_normSym___redArg___closed__2, &l_Lean_Meta_Grind_normSym___redArg___closed__2_once, _init_l_Lean_Meta_Grind_normSym___redArg___closed__2);
v___x_2405_ = lean_obj_once(&l_Lean_Meta_Grind_normSym___redArg___closed__3, &l_Lean_Meta_Grind_normSym___redArg___closed__3_once, _init_l_Lean_Meta_Grind_normSym___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_symNorm(v_e_2388_, v___y_2401_, v___x_2403_, v___x_2404_, v___x_2405_, v_a_2390_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_, v_a_2395_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
if (v___y_2407_ == 0)
{
lean_object* v_fst_2408_; uint8_t v_tag_2409_; 
v_fst_2408_ = lean_ctor_get(v___y_2406_, 0);
lean_inc(v_fst_2408_);
lean_dec(v___y_2406_);
v_tag_2409_ = 0;
struct lean_results_1 _res = {v_fst_2408_, v_tag_2409_};
return _res;
}
else
{
uint8_t v_tag_2410_; 
v_tag_2410_ = 1;
struct lean_results_1 _res = {v___y_2406_, v_tag_2410_};
return _res;
}
}
else
{
uint8_t v_tag_2411_; 
lean_dec(v___y_2397_);
lean_dec_ref(v_e_2388_);
v_tag_2411_ = 1;
struct lean_results_1 _res = {v___y_2399_, v_tag_2411_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normSym___redArg___boxed(lean_object* v_e_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_){
_start:
{
lean_object* v_res_2421_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_normSym___redArg(v_e_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_);
v_res_2421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2421_, 0, _res.v0);
}
lean_dec(v_a_2419_);
lean_dec_ref(v_a_2418_);
lean_dec(v_a_2417_);
lean_dec_ref(v_a_2416_);
lean_dec(v_a_2415_);
lean_dec_ref(v_a_2414_);
lean_dec_ref(v_a_2413_);
return v_res_2421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_normSym(lean_object* v_e_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_){
_start:
{
return l_Lean_Meta_Grind_normSym___redArg(v_e_2422_, v_a_2424_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normSym___boxed(lean_object* v_e_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_){
_start:
{
lean_object* v_res_2446_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_normSym(v_e_2435_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_);
v_res_2446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2446_, 0, _res.v0);
}
lean_dec(v_a_2444_);
lean_dec_ref(v_a_2443_);
lean_dec(v_a_2442_);
lean_dec_ref(v_a_2441_);
lean_dec(v_a_2440_);
lean_dec_ref(v_a_2439_);
lean_dec(v_a_2438_);
lean_dec_ref(v_a_2437_);
lean_dec(v_a_2436_);
return v_res_2446_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Theorems(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_SimpUtil(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_EvalGround(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Arith(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_NormSymProcs(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Reduce(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DiscrTree(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_NormSym(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Theorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_SimpUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Arith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_NormSymProcs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_NormSym(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Theorems(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_SimpUtil(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_EvalGround(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Arith(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_NormSymProcs(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Reduce(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_DiscrTree(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_NormSym(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Theorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_SimpUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Arith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_NormSymProcs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_NormSym(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_NormSym(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_NormSym(builtin);
}
#ifdef __cplusplus
}
#endif
